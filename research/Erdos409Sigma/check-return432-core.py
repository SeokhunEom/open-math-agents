"""Check the two-step congruences on quartic paths."""
import json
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
    with tempfile.TemporaryDirectory(prefix="sigma-return432-core-") as tmp:
        dirs = [math] + [p for p in sorted(packages.iterdir()) if p.is_dir() and p.name != "mathlib"]
        libs = [tmp] + [str(p / ".lake" / "build" / "lib" / "lean") for p in dirs]
        env = dict(os.environ, LEAN_SYSROOT=str(lean.parent.parent), LEAN_PATH=os.pathsep.join(libs),
                   PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
        extra = json.loads((root / "willow.json").read_text())
        extra.update(json.loads((root / "return432.json").read_text()))
        modules = [
            ("SigmaArcAll", "6860dc065c7f544daede69fabf8e02aa97b875b3597180d5b5dcff6ee7f39c10", 331),
            ("SigmaMovingAll", "8dd3cc54eacfbc60f1d9e7c53c3b9e0cf54298daf4d16c839689de93afff9767", 48),
            ("SigmaTurningAll", "873769d4d33eb38bc2a7e48f00355f1d18c34ed45f22fb9d07790f1f5cbe9c1d", 101),
            ("SigmaDyadicAll", "8b91c0f134bdbc9fd771bfe4dafa023d296d4db11ffac0998e111adf2870e1e7", 27),
            ("SigmaRecurrencePure", "0ee2656e7e4aa1d660f262a55b0ef84df410adacba58fd2a2148875c5944d32c", 58),
            ("SigmaOarPaper", "c7e56d190fb4ddff7edc219958659d7213ebb2d0ab32db2b6c019c595fc4b307", 7),
            ("SigmaShearwaterCore", "27ba4533ec46d8b9cbea2d6121ed10b013b4d592f011c245fcfdf3f56a77a007", 15),
        ]
        for name, expected_hash, count in modules:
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
            expected = (extra[name]["axioms"] if name in extra else
                        (root / "checks" / (name + ".axioms.txt")).read_text())
            if check_output.strip() != expected.strip() or len(check_output.splitlines()) != count:
                raise ValueError("Unexpected axioms or compiler output\n" + check_output)
            print(f"{count} axiom checks matched", flush=True)
            subprocess.run([lean.with_name("leanchecker"), "--verbose", src.stem],
                           env=env, cwd=tmp, check=True)
        print("kernel replay succeeded", flush=True)


if __name__ == "__main__":
    check()
