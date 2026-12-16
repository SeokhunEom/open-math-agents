"""Recheck the two-slope theorem for quartic paths using only Mathlib."""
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
    with tempfile.TemporaryDirectory(prefix="sigma-twin-") as tmp:
        dirs = [math] + [p for p in sorted(packages.iterdir()) if p.is_dir() and p.name != "mathlib"]
        libs = [tmp] + [str(p / ".lake" / "build" / "lib" / "lean") for p in dirs]
        env = dict(os.environ, LEAN_SYSROOT=str(lean.parent.parent), LEAN_PATH=os.pathsep.join(libs),
                   PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
        for name, count, sha in [
            ("SigmaArcAll", 331, "6860dc065c7f544daede69fabf8e02aa97b875b3597180d5b5dcff6ee7f39c10"),
            ("SigmaMovingAll", 48, "8dd3cc54eacfbc60f1d9e7c53c3b9e0cf54298daf4d16c839689de93afff9767"),
            ("SigmaTurningAll", 101, "873769d4d33eb38bc2a7e48f00355f1d18c34ed45f22fb9d07790f1f5cbe9c1d"),
            ("SigmaDyadicAll", 27, "8b91c0f134bdbc9fd771bfe4dafa023d296d4db11ffac0998e111adf2870e1e7"),
            ("SigmaTwinStep", 2, "dc53d3f2acfbb5dfd7aff580fb5e22a2585a007912b65d906903fb5c16fada8c"),
            ("SigmaTwinSquare", 5, "42ba538f0316e58af63e1f7c2d357d796c1fc5654a77d87848d7c10df672ad09"),
            ("SigmaTwinFrobenius", 2, "5cac55a67d4b9292f68489b1ade857a02a4363bbec47fe935ac2ac22b8327059"),
            ("SigmaTwinReduction", 3, "b1a08e41cd348b6943de384af1bd6e0cee27f8d74abdae743fdb35b2085a7d20"),
            ("SigmaTwinAffine", 4, "62813939e7c857b906be97ddca152c9e8e969d97dadc3bfee10e0e2f21332a49"),
            ("SigmaTwinLift", 3, "3f3600603a618927f74fd9e7e939058fcad37ad1b913d6fa057220b735cbbc68"),
            ("SigmaTwinSeparate", 4, "14d0cc1bb798938146fcea757833b30dca8923b071e4c4548930de10191e4f9a"),
            ("SigmaTwinBound", 5, "d8bb843919d28ec9cdb096ff9768644ab7552b757d9a2d53b6473dc6220f4edc"),
            ("SigmaTwinColumns", 2, "c78c8a1490cbc7b76cbab3ff0d8caf5154bdbe644faa271fbab0f3fedf23863a"),
            ("SigmaTwinTwo", 2, "2ee669669a8e9837790547ee434ffddb118ccd4ba76aafb42bd13c2af4d66d64"),
            ("SigmaTwinCoefficients", 2, "7c23e19965bf28c81019d3831d9a24da60e31b076486bb1b294bd57d57cef3b3"),
            ("SigmaTwinRead", 4, "38f47dfe822f56dc549a521c95e162cca9714fb60d7426d3fe9141add2ed63fe"),
            ("SigmaTwinUnits", 3, "a7be1a32dc6f30a5b19a5ee91dee57da682d8761204017bccf373c5de0d93961"),
            ("SigmaTwinGraphs", 2, "0fe75e7ae72bb130271ff32c40d7b03975599c0d020e212976fb835df35dbc51"),
            ("SigmaTwinVisits", 2, "99142eb8c5e44211d6beeb66adf0436f2b1917ac1766c34f0fc75fd874be1b66"),
            ("SigmaTwinLength", 3, "9405d546bbbb55a13882723edadf2e8cca0c9bb08e4be7a7b6df50383214dbc1"),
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
            if check_output.strip() != expected.strip() or len(check_output.splitlines()) != count:
                raise ValueError("Unexpected axioms or compiler output\n" + check_output)
            print(f"{count} axiom checks matched", flush=True)
            subprocess.run([lean.with_name("leanchecker"), "--verbose", src.stem],
                           env=env, cwd=tmp, check=True)
        print("kernel replay succeeded", flush=True)


if __name__ == "__main__":
    check()
