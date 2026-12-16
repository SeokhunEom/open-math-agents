"""Recheck the two-height bracket obstruction using only Mathlib."""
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
    with tempfile.TemporaryDirectory(prefix="sigma-orbit-") as tmp:
        dirs = [math] + [p for p in sorted(packages.iterdir()) if p.is_dir() and p.name != "mathlib"]
        libs = [tmp] + [str(p / ".lake" / "build" / "lib" / "lean") for p in dirs]
        env = dict(os.environ, LEAN_SYSROOT=str(lean.parent.parent), LEAN_PATH=os.pathsep.join(libs),
                   PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
        for name, count, sha in [
            ("SigmaWeightAll", 16, "0fbda45b38adcdb5a8be1ea15241b5c0f049491ad187a01a8851fa8182e00df1"),
            ("SigmaSpectrumAll", 55, "88e9c1f9a2844967e14413c5906522a1b3f8ab2af3a754f84c3623b76b7ab188"),
            ("SigmaJacobianPlaneAll", 14, "e1e34e9d6dff429458417463165ddf060a28e0b8dd009a9cf3b027053a4779ff"),
            ("SigmaOrbitSpace", 6, "7723fc580774f82f669c11edfd1370ebd9e53b9c86941478b79e1ae533a09a87"),
            ("SigmaOrbitPacket", 2, "cee7d8ddac43cff48da640092108cd1d3905168ebe1c2d065db8302db999cfa5"),
            ("SigmaOrbitUnits", 3, "c1990c456969d417925c5d3017dfb55928199047d8ca65cbf861e6a8d9916c01"),
            ("SigmaOrbitPlace", 1, "8c874c4e9a4bde9786d9eff585e7d60b8faf2d80d2bba5888ee523336c165c9e"),
            ("SigmaOrbitSubspace", 6, "b0eadacf240b4ba9cb81fb77c9e5674ee67c68ae348a64513ae9eb3f73619681"),
            ("SigmaOrbitFirst", 5, "4a8db0f265cef97674b7b68005f59a00140ee30f5171fe2e858f6a394c191516"),
            ("SigmaOrbitLeibniz", 4, "c8737dc74d2a906062d23e9466d42ad2b7c42102d2d0ca1ab26360b5d669feb2"),
            ("SigmaOrbitOrder", 5, "89b610a29d2da3f9a2d88f4a04fbc2cbc610c7dee51debf1fb6b202a1a1dd4cb"),
            ("SigmaOrbitNonsquare", 2, "8d72bf0f198460d11a24405505e648dfe1402818807078c1c20b11e9bb6fa34b"),
            ("SigmaOrbitRectangle", 1, "11cddfef278862e888b5afc13e4579c308cfdeebfd5a825e18aa3431b28ec1da"),
            ("SigmaOrbitTaylor", 8, "7ebea18e20386dac46d24000bdb68729c2b1aa95e52f192dd20d95431288c9d7"),
            ("SigmaOrbitProduct", 4, "c44f8c2b84ff7d5de4b33dc8b5b5c58428456ce07c7628e5796c80133fab1b6f"),
            ("SigmaOrbitSample", 8, "b36ad363e3de5597b1e423a13ab52dd79a0b319f1741578627e268384dab5ab9"),
            ("SigmaOrbitInvariance", 3, "0b8cb875cae5e596987a7051200f558d3f2317952e06621a6b5e095d426a100e"),
            ("SigmaOrbitObstruction", 2, "992ab1e920e7012ee5e0b46e70500f72d99bdcf77538b54e8ec43838c1df0b56"),
            ("SigmaOrbitLeading", 1, "54ce3397f25cdc123ead3066a56e0c91b8652056e2332b7bf9cc1a5b63194114"),
            ("SigmaOrbitCoefficient", 1, "0985cd7f916ea59505e030656d6007b1aa4c408c51e5b1fe514c08fb5e914ec5"),
            ("SigmaOrbitLowest", 3, "065be652a3d65ee27ed153ba7b928ad9d6bc1f3a95a697ddb85f11122b49d13c"),
            ("SigmaOrbitDescent", 4, "70566f1f666ea7811c3f9012c0a4433a124971c7e37394bad876234bac98ad65"),
            ("SigmaOrbitAction", 7, "d16c968adfa7353b2d31c286bb1f91d50ee690769c486556acaf174d7de30a45"),
            ("SigmaOrbitDirection", 1, "8c745dfd169c6b2c74b3bdcafba68aed80540c4f58e4cd8c78eadb077886442e"),
            ("SigmaOrbitPositive", 2, "709df4cac64ce659bc3305009efbc133e15ea451a3b95468912af537308825b6"),
            ("SigmaOrbitNil", 4, "8adeb78ee392f455fae86bafa1db8201e913d1e8b7c275b1f8bd8c76c1f52d33"),
            ("SigmaOrbitCurvature", 3, "4234eb0e250bf662f680064b94f39d2024e515d6c403df371b4b2fa9467b1420"),
            ("SigmaOrbitEvaluate", 5, "9c46da8b4bfcae3f8a0bbd5c77d3bef7188691868b5495ddada030d0ea937162"),
            ("SigmaOrbitParity", 2, "c606fa495fb4b3b3ac6aea71da2b46cc97d3818f9e5161c1ecb6b632b604ce3a"),
            ("SigmaOrbitSimple", 3, "6b4ea6ebf9be99311b2656e60a9ca4fb1c48f096655cd70bff4e31d0870af31d"),
            ("SigmaOrbitLevel", 2, "91ff0255b979f1341c29651952528b046a6478ea0d0b9846b4d6cae9ab3e8503"),
            ("SigmaOrbitVertex", 1, "5806797762f0b41bf584de6d8e41b51a0e085d1dadc7de2d9aa928ea70a649be"),
            ("SigmaOrbitAxis", 4, "b386c690df6a8146d23f6e06045d66a15e06b21e383c0f2dd51998be1bb84251"),
            ("SigmaOrbitAffine", 1, "8459551340131c21598a6e36e76e9b8cb00b94a2c3800cca616be5eb128820bb"),
            ("SigmaOrbitInverse", 2, "a5c1902480d363dc3ddc064583e04977f699118f94fe074e50a3531a77434e25"),
            ("SigmaOrbitAlgebra", 1, "e2afb16e4ea100837a32db07be9384ab79f5f612f96f76e653d1cbddf8452841"),
            ("SigmaOrbitRow", 1, "9f62c0b7b5b294669d98f55c0fb66926e44cc15cf6dc4269953440fe55e3461f"),
            ("SigmaOrbitSpans", 2, "55b8efad958ffc59bc25abf305d7e8776be3ae5598095e12f06a9a13a84439f1"),
            ("SigmaOrbitExtension", 1, "8422b643651eaa5b63153dae88436f0ccfbc2873e6a76222a5178b4ea5c303da"),
            ("SigmaOrbitTransition", 1, "ce05f02dbe5696583c5ddddbabd50592cb4ce0b1ae03658cbeb77fbfddc3e18e"),
        ]:
            src = root / (name + ".lean")
            digest = hashlib.sha256(src.read_bytes()).hexdigest()
            if digest != sha:
                raise ValueError("Unexpected source digest for " + name)
            print(src.name, digest, flush=True)
            cwd = root
            cmd = [lean, "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                   "-DwarningAsError=true", "-o", Path(tmp) / src.with_suffix(".olean").name, src.name]
            proc = subprocess.run(cmd, text=True, cwd=cwd, env=env, stdout=subprocess.PIPE)
            check_output = proc.stdout
            if proc.returncode:
                print(check_output, flush=True)
                proc.check_returncode()
            expected = (root / "checks" / (name + ".axioms.txt")).read_text()
            if check_output.strip() != expected.strip() or len(check_output.splitlines()) != count:
                raise ValueError("Unexpected axioms or compiler output\n" + check_output)
            print(f"{count} axiom checks matched", flush=True)
            subprocess.run([lean.with_name("leanchecker"), "--verbose", src.stem],
                           env=env, cwd=tmp, check=True)
        print("kernel replay succeeded", flush=True)


if __name__ == "__main__":
    check()
