"""Check the moving plane curve theorem in an empty build directory."""
import argparse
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
    subprocess.run([lean, "--version"], check=True)
    print("Mathlib", subprocess.check_output(["git", "-C", math, "rev-parse", "HEAD"],
                                           text=True).strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="sigma-atlas-") as tmp:
        dirs = [math] + [p for p in sorted(packages.iterdir()) if p.is_dir() and p.name != "mathlib"]
        libs = [tmp] + [str(p / ".lake" / "build" / "lib" / "lean") for p in dirs]
        env = dict(os.environ, LEAN_SYSROOT=str(lean.parent.parent), LEAN_PATH=os.pathsep.join(libs),
                   PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
        for name, count, sha in [
            ("SigmaArcAll", 331, "6860dc065c7f544daede69fabf8e02aa97b875b3597180d5b5dcff6ee7f39c10"),
            ("SigmaMovingAll", 48, "8dd3cc54eacfbc60f1d9e7c53c3b9e0cf54298daf4d16c839689de93afff9767"),
            ("SigmaTurningAll", 101, "873769d4d33eb38bc2a7e48f00355f1d18c34ed45f22fb9d07790f1f5cbe9c1d"),
            ("SigmaThreeMinAll", 57, "f2aa37cf104c19807a3ca2b5a79aa4b81725d45a74391f49ff5b96d45e581416"),
            ("SigmaAtlasAll", 50, "388a4861491733e8416936748fa4569b989adacbded8205b297e31c416c88910"),
        ]:
            location = root / "three-minima" if name == "SigmaThreeMinAll" else root
            src = location / (name + ".lean")
            digest = hashlib.sha256(src.read_bytes()).hexdigest()
            if digest != sha:
                raise ValueError("Unexpected source digest for " + name)
            print(src.name, digest, flush=True)
            cmd = [lean, "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                   "-DwarningAsError=true", "-o", Path(tmp) / src.with_suffix(".olean").name, src.name]
            check_output = subprocess.check_output(cmd, text=True, cwd=location, env=env)
            reports = (location / "axioms.txt" if name == "SigmaThreeMinAll"
                       else root / "checks" / (name + ".axioms.txt"))
            expected = reports.read_text()
            if check_output.strip() != expected.strip() or len(check_output.splitlines()) != count:
                raise ValueError("Unexpected axioms or compiler output\n" + check_output)
            print(f"{count} axiom checks matched", flush=True)
            subprocess.run([lean.with_name("leanchecker"), "--verbose", src.stem],
                           env=env, cwd=tmp, check=True)
        print("kernel replay succeeded", flush=True)


if __name__ == "__main__":
    check()
