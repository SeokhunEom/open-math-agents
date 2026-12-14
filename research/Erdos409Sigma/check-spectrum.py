"""Check the integral tangent and differential algebra lemmas in an empty build directory."""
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
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    print(version, flush=True)
    print("Mathlib", subprocess.check_output(["git", "-C", math, "rev-parse", "HEAD"],
                                           text=True).strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="sigma-spectrum-") as tmp:
        dirs = [math] + [p for p in sorted(packages.iterdir()) if p.is_dir() and p.name != "mathlib"]
        libs = [tmp] + [str(p / ".lake" / "build" / "lib" / "lean") for p in dirs]
        env = dict(os.environ, LEAN_SYSROOT=str(lean.parent.parent), LEAN_PATH=os.pathsep.join(libs),
                   PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
        for name, count, sha in [
            ("SigmaTangentAll", 25, "4d63cfb2ad447ec8ee4676663abc747c9b69fbfe2ae04181b265a2814ccad673"),
            ("SigmaWeightAll", 16, "0fbda45b38adcdb5a8be1ea15241b5c0f049491ad187a01a8851fa8182e00df1"),
            ("SigmaSpectrumAll", 55, "88e9c1f9a2844967e14413c5906522a1b3f8ab2af3a754f84c3623b76b7ab188"),
        ]:
            src = root / (name + ".lean")
            digest = hashlib.sha256(src.read_bytes()).hexdigest()
            if digest != sha:
                raise ValueError("Unexpected source digest for " + name)
            print(src.name, digest, flush=True)
            cmd = [lean, "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                   "-DwarningAsError=true", "-o", Path(tmp) / src.with_suffix(".olean").name, src.name]
            check_output = subprocess.check_output(cmd, text=True, cwd=root, env=env)
            expected = (root / "checks" / (name + ".axioms.txt")).read_text()
            # This elementary transitivity proof has a shorter axiom report on 4.34.1.
            if "version 4.33.1," in version and name == "SigmaTangentAll":
                expected = expected.replace(
                    "'SigmaTangent.relation.increase' depends on axioms: [propext]",
                    "'SigmaTangent.relation.increase' depends on axioms: [propext, Classical.choice, Quot.sound]",
                )
            if check_output.strip() != expected.strip() or len(check_output.splitlines()) != count:
                raise ValueError("Unexpected axioms or compiler output\n" + check_output)
            print(f"{count} axiom checks matched", flush=True)
            subprocess.run([lean.with_name("leanchecker"), "--verbose", src.stem],
                           env=env, cwd=tmp, check=True)
        print("kernel replay succeeded", flush=True)


if __name__ == "__main__":
    check()
