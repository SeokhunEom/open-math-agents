"""Choose finitely many charts uniformly at all primes and obtain the ordinary four inequalities."""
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
    version = subprocess.check_output([lean, "--version"], text=True)
    print(version.strip(), flush=True)
    print("Mathlib", subprocess.check_output(["git", "-C", math, "rev-parse", "HEAD"],
                                           text=True).strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="sigma-avocet-") as tmp:
        dirs = [math] + [p for p in sorted(packages.iterdir()) if p.is_dir() and p.name != "mathlib"]
        libs = [tmp] + [str(p / ".lake" / "build" / "lib" / "lean") for p in dirs]
        env = dict(os.environ, LEAN_SYSROOT=str(lean.parent.parent), LEAN_PATH=os.pathsep.join(libs),
                   PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
        for name, count, sha in [
            ("SigmaParulaAll", 122, "c43f4ada14610c9ff45722f1a3a9817e6386efd22b60c52f9eb1e24bebeb15b9"),
            ("SigmaQuarticLocal", 216, "dcdadb2f6bcfc8862be6afcf68aaab9e4dcff39098621ef5b0048024128bbf6a"),
            ("SigmaQuarticSpecializationAll", 16, "f294e09d3d665f61b93dc51e706252665c7e543e2b8c6316b5d8c6754ed65f1f"),
            ("SigmaQuarticPlaceAll", 66, "528328b5185f84622e5baa13c819cd20be084767d529c0fb68c47fb45bba23f9"),
            ("SigmaQuarticUniformAll", 44, "b4319086b633eb9958e18a215caa1c8ae55648273ec0f16e9959e2bac0b100f2"),
        ]:
            src = root / (name + ".lean")
            digest = hashlib.sha256(src.read_bytes()).hexdigest()
            if digest != sha:
                raise ValueError("Unexpected source digest for " + name)
            print(src.name, digest, flush=True)
            cmd = [lean, "-j2", "-M12288", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                   "-DwarningAsError=true", "-o", Path(tmp) / src.with_suffix(".olean").name, src.name]
            built = subprocess.run(cmd, text=True, cwd=src.parent, env=env,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if built.returncode:
                print(built.stdout, flush=True)
                built.check_returncode()
            check_output = built.stdout
            expected = (root / "checks" / (name + ".axioms.txt")).read_text()
            if check_output.strip() != expected.strip() or len(check_output.splitlines()) != count:
                raise ValueError("Unexpected axioms or compiler output\n" + check_output)
            print(f"{count} axiom checks matched", flush=True)
            subprocess.run([lean.with_name("leanchecker"), "--verbose", src.stem],
                           env=env, cwd=tmp, check=True)
        print("kernel replay succeeded", flush=True)


if __name__ == "__main__":
    check()
