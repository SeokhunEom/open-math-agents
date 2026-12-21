"""Check the standalone Erdős 409 bound on successive constant runs of repeated parts in an empty build directory."""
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
    src = root / "SigmaRotorAll.lean"
    digest = hashlib.sha256(src.read_bytes()).hexdigest()
    if digest != "077e3d4325f93b86c7cca5b446d2aa29b67c914e57a97c1dd2b891c6183c710c":
        raise ValueError("Unexpected source digest")
    print(src.name, digest, flush=True)
    subprocess.run([lean, "--version"], check=True)
    print("Mathlib", subprocess.check_output(["git", "-C", math, "rev-parse", "HEAD"],
                                           text=True).strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="sigma-rotor-") as tmp:
        dirs = [math] + [p for p in sorted(packages.iterdir()) if p.is_dir() and p.name != "mathlib"]
        libs = [tmp] + [str(p / ".lake" / "build" / "lib" / "lean") for p in dirs]
        env = dict(os.environ, LEAN_SYSROOT=str(lean.parent.parent), LEAN_PATH=os.pathsep.join(libs),
                   PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
        cmd = [lean, "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
               "-DwarningAsError=true", "-o", Path(tmp) / src.with_suffix(".olean").name, src.name]
        run = subprocess.run(cmd, text=True, cwd=root, env=env, stdout=subprocess.PIPE)
        check_output = run.stdout
        if run.returncode:
            print(check_output, flush=True)
            run.check_returncode()
        expected = (root / "checks" / "SigmaRotorAll.axioms.txt").read_text()
        if check_output.strip() != expected.strip() or len(check_output.splitlines()) != 65:
            raise ValueError("Unexpected axioms or compiler output\n" + check_output)
        print("65 axiom checks matched", flush=True)
        subprocess.run([lean.with_name("leanchecker"), "--verbose", src.stem],
                       env=env, cwd=tmp, check=True)
        print("kernel replay succeeded", flush=True)


if __name__ == "__main__":
    check()
