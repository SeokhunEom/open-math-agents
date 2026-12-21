"""Regenerate the certificates, compile the sources and check every new module."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from sandpiper import generate as sandpiper
from ibis import generate


def run(args, root, env):
    result = subprocess.run(args, cwd=root, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode:
        print(result.stdout, flush=True)
        result.check_returncode()
    return result.stdout.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--packages", type=Path)
    parser.add_argument("--deps", type=Path, help="Also build orbit results with cached dependencies through SigmaStarlingPaper")
    opts = parser.parse_args()
    root = Path(__file__).resolve().parent
    lean = opts.lean.resolve()
    math = opts.mathlib.resolve()
    packages = (opts.packages or math / ".lake/packages").resolve()
    env = dict(os.environ, LEAN_SYSROOT=str(lean.parent.parent),
               PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
    print(run([lean, "--version"], root, env), flush=True)
    print("Mathlib", run(["git", "rev-parse", "HEAD"], math, env), flush=True)
    records = {}
    for name in ("dunlin", "curlew", "sandpiper", "ibis"):
        records.update(json.loads((root / (name + ".json")).read_text()))
    with tempfile.TemporaryDirectory(prefix="ibis-") as work:
        tmp = Path(work)
        order = ["SigmaDunlinAll", "SigmaCurlewAll", "SigmaSandpiperCheckAll", "SigmaSandpiperAll"]
        order.extend(n for n in sandpiper(tmp) if n.startswith("SigmaSandpiperP"))
        order.extend(["SigmaIbisFinite", "SigmaIbisTable", "SigmaIbisAll"])
        order.extend(generate(tmp))
        order.append("SigmaIbisBalanced")
        libs = [tmp, math / ".lake/build/lib/lean"]
        libs.extend(p / ".lake/build/lib/lean" for p in sorted(packages.iterdir())
                    if p.is_dir() and p.name != "mathlib")
        if opts.deps:
            cache = tmp / "deps"
            cache.mkdir()
            for path in opts.deps.resolve().iterdir():
                if (path.suffix == ".olean" and not path.stem.startswith(
                        ("SigmaDunlin", "SigmaCurlew", "SigmaSandpiper", "SigmaIbis"))) or path.name == "OAI":
                    (cache / path.name).symlink_to(path)
            if not (cache / "SigmaStarlingPaper.olean").is_file():
                raise ValueError("Missing SigmaStarlingPaper dependency")
            libs.append(cache)
            order.extend(["SigmaDunlinOrbit", "SigmaCurlewOrbit", "SigmaIbisOrbit",
                          "SigmaIbisDirect"])
        env["LEAN_PATH"] = os.pathsep.join(map(str, libs))
        if len(order) != len(set(order)):
            raise ValueError("Repeated module")
        count = 0
        for name in order:
            src = tmp / (name + ".lean")
            if not src.exists():
                shutil.copyfile(root / src.name, src)
            digest = hashlib.sha256(src.read_bytes()).hexdigest()
            if digest != records[name]["sha256"]:
                raise ValueError("Source hash mismatch for " + name)
            print(name, digest, flush=True)
            output = run([lean, "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                          "-DwarningAsError=true", "-o", name + ".olean", src.name], tmp, env)
            if not output or output != records[name]["axioms"].strip():
                raise ValueError("Axiom reports differ for " + name + "\n" + output)
            expected = (" does not depend on any axioms", " depends on axioms: [propext]",
                        " depends on axioms: [propext, Classical.choice, Quot.sound]",
                        " depends on axioms: [propext, Quot.sound]", " depends on axioms: [Quot.sound]")
            if not all(line.endswith(expected) for line in output.splitlines()):
                raise ValueError("Unexpected report for " + name)
            count += len(output.splitlines())
            replay = run([lean.with_name("leanchecker"), "--verbose", name], tmp, env)
            if replay != "replaying " + name:
                raise ValueError("Replay mismatch for " + name + "\n" + replay)
            print("Kernel replay OK", name, len(output.splitlines()), "reports", flush=True)
        print("Completed", len(order), "modules and", count, "axiom reports", flush=True)


if __name__ == "__main__":
    main()
