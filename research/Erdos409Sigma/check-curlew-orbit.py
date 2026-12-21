"""Replay four modules using an existing build through SigmaStarlingPaper."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile


def check():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True, type=Path, help="Lean binary in the toolchain")
    parser.add_argument("--mathlib", required=True, type=Path, help="built Mathlib checkout")
    parser.add_argument("--packages", type=Path, help="Lake packages if separate")
    parser.add_argument("--deps", required=True, type=Path, help="object root for the Starling build")
    opts = parser.parse_args()
    lean = opts.lean.resolve()
    math = opts.mathlib.resolve()
    packages = (opts.packages or math / ".lake" / "packages").resolve()
    root = Path(__file__).resolve().parent
    subprocess.run([lean, "--version"], check=True)
    print("Mathlib", subprocess.check_output(["git", "-C", math, "rev-parse", "HEAD"],
                                           text=True).strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="sigma-curlew-") as tmp:
        dirs = [math] + [p for p in sorted(packages.iterdir()) if p.is_dir() and p.name != "mathlib"]
        libs = [tmp] + [str(p / ".lake" / "build" / "lib" / "lean") for p in dirs]
        cache = Path(tmp) / "deps"
        cache.mkdir()
        records = {}
        for file in ("dunlin.json", "curlew.json"):
            records.update(json.loads((root / file).read_text()))
        for path in opts.deps.resolve().iterdir():
            if path.stem not in records and (path.suffix == ".olean" or path.name == "OAI"):
                (cache / path.name).symlink_to(path)
        libs.append(str(cache))
        env = dict(os.environ, LEAN_SYSROOT=str(lean.parent.parent), LEAN_PATH=os.pathsep.join(libs),
                   PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
        for name in ["SigmaDunlinAll", "SigmaCurlewAll", "SigmaDunlinOrbit", "SigmaCurlewOrbit"]:
            expected_hash = records[name]["sha256"]
            count = len(records[name]["axioms"].splitlines())
            src = root / (name + ".lean")
            digest = hashlib.sha256(src.read_bytes()).hexdigest()
            if digest != expected_hash:
                raise ValueError("Source digest mismatch for " + name)
            print(src.name, digest, flush=True)
            cmd = [lean, "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                   "-DwarningAsError=true", "-o", Path(tmp) / src.with_suffix(".olean").name, src.name]
            run = subprocess.run(cmd, text=True, cwd=root, env=env, stdout=subprocess.PIPE)
            check_output = run.stdout
            if run.returncode:
                print(check_output, flush=True)
                run.check_returncode()
            expected = records[name]["axioms"]
            if check_output.strip() != expected.strip() or len(check_output.splitlines()) != count:
                raise ValueError("Unexpected axioms or compiler output\n" + check_output)
            print(f"{count} axiom checks matched", flush=True)
            replay = subprocess.run([lean.with_name("leanchecker"), "--verbose", src.stem],
                                    env=env, cwd=tmp, check=True, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            if replay.stdout.strip() != "replaying " + name:
                raise ValueError("Unexpected replay output " + replay.stdout)
            print(replay.stdout.strip(), flush=True)
        print("kernel replay succeeded", flush=True)


if __name__ == "__main__":
    check()
