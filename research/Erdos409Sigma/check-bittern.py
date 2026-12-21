"""Check bounded gaps and disconnected extension graphs in the sigma iteration."""
import argparse
import json
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile


def check():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True, type=Path, help="Lean binary in the toolchain")
    parser.add_argument("--mathlib", required=True, type=Path, help="built Mathlib checkout")
    parser.add_argument("--packages", type=Path, help="Lake packages if separate")
    opts = parser.parse_args()
    lean = opts.lean.resolve()
    math = opts.mathlib.resolve()
    packages = (opts.packages or math / ".lake" / "packages").resolve()
    root = Path(__file__).resolve().parent
    version = subprocess.check_output([lean, "--version"], text=True)
    print(version.strip(), flush=True)
    print("Mathlib", subprocess.check_output(["git", "-C", math, "rev-parse", "HEAD"],
                                           text=True).strip(), flush=True)
    newer = json.loads((root / "puffin.json").read_text())
    with tempfile.TemporaryDirectory(prefix="sigma-bittern-") as tmp:
        dirs = [math] + [p for p in sorted(packages.iterdir()) if p.is_dir() and p.name != "mathlib"]
        libs = [tmp] + [str(p / ".lake" / "build" / "lib" / "lean") for p in dirs]
        env = dict(os.environ, LEAN_SYSROOT=str(lean.parent.parent), LEAN_PATH=os.pathsep.join(libs),
                   PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
        modules = [
            ("words/SigmaExtensionAll", 70, "b78068414f896758dc4256241ad6533eff9f4be176ac842cf849512186294596"),
            ("SigmaPloverPaper", 11, "a08b50bd65e591fe567802a52ce5039d597cd936eeb90afe530f5fa47991fbdb"),
            ("SigmaOuzelPaper", 45, "f4e88489777b5d4f6bdbc99435454072e31c15ac3f804c78393a2078964f9fb2"),
            ("SigmaAukPaper", 11, "1f3fe4b7e26683db6c90ab5650ab531ee51a1ab253377d990ed6d514ec8f42de"),
            ("SigmaPuffinPaper", 25, "1faa479df4aff051697f4f0a3fd75d8fe4b88b08298cb5200157d13980c2c711"),
            ("SigmaBitternAll",       59, "4bea711141b4199251932969338349a9cd344fcea9c586a8f91b7248c59b685e"),
            ("SigmaBitternOrbit",       12, "bc81f7730523eecb9aac862339d0638ba968c3a11ee111f496ed97c120b84e10"),
        ]
        for name, count, sha in modules:
            src = root / (name + ".lean")
            digest = hashlib.sha256(src.read_bytes()).hexdigest()
            if digest != sha:
                raise ValueError("Unexpected source digest for " + name)
            print(src.name, digest, flush=True)
            cmd = [lean, "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                   "-DwarningAsError=true", "-o", Path(tmp) / src.with_suffix(".olean").name, src.name]
            built = subprocess.run(cmd, text=True, cwd=src.parent, env=env,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if built.returncode:
                print(built.stdout, flush=True)
                built.check_returncode()
            check_output = built.stdout
            expected = newer[name]["axioms"] if name in newer else (
                root / "words" / "axioms.txt" if name.startswith("words/") else
                root / "checks" / (name + ".axioms.txt")).read_text()
            if check_output.strip() != expected.strip() or len(check_output.splitlines()) != count:
                raise ValueError("Unexpected axioms or compiler output\n" + check_output)
            print(f"{count} axiom checks matched", flush=True)
            checked = subprocess.check_output([lean.with_name("leanchecker"), "--verbose", src.stem],
                                              env=env, cwd=tmp, text=True, stderr=subprocess.STDOUT)
            replayed = [a[10:] for a in checked.splitlines() if a.startswith("replaying ")]
            if replayed != [src.stem]:
                raise ValueError("Unexpected replay " + checked)
            print("Kernel replay OK", src.stem, flush=True)
        print("Completed", len(modules), "modules and", sum(n for _, n, _ in modules), "axiom reports", flush=True)


if __name__ == "__main__":
    check()
