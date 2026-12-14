"""Check the integral path estimates, the conditional hitting theorem, and the ordered grid argument in an empty build directory."""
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
    with tempfile.TemporaryDirectory(prefix="sigma-returns-") as tmp:
        dirs = [math] + [p for p in sorted(packages.iterdir()) if p.is_dir() and p.name != "mathlib"]
        libs = [tmp] + [str(p / ".lake" / "build" / "lib" / "lean") for p in dirs]
        env = dict(os.environ, LEAN_SYSROOT=str(lean.parent.parent), LEAN_PATH=os.pathsep.join(libs),
                   PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
        for name, count, sha in [
            ("SigmaArcAll", 331, "6860dc065c7f544daede69fabf8e02aa97b875b3597180d5b5dcff6ee7f39c10"),
            ("SigmaMovingAll", 48, "8dd3cc54eacfbc60f1d9e7c53c3b9e0cf54298daf4d16c839689de93afff9767"),
            ("SigmaTurningAll", 101, "873769d4d33eb38bc2a7e48f00355f1d18c34ed45f22fb9d07790f1f5cbe9c1d"),
            ("SigmaLatticeAll", 38, "e2ffaf548884c4844e54bcd0633322ee31abb6a10e9ca814c69e373ec7dfa9a4"),
            ("SigmaIntegralPathsAll", 35, "f12b6b00b71cddbaf7bb7139ebed8a2abc6059573291b38f0e1412c077e1d00a"),
            ("SigmaSmallStepsAll", 23, "df02d08b793acd7ab040395b6d27e6b6a44d90614426e0f933ffb672aa61dcf2"),
            ("SigmaLocalShapeAll", 60, "395f4832ccbdfc4fc90c37e9a94aa96a5c797ed75919bfdd7cfde80f4d9cd220"),
            ("SigmaSafeSamplesAll", 10, "c293cda09ed4c5c93c1ddf485e4f09200416ce30e77bc7da5ee76fd948a6740b"),
            ("SigmaTranslatedAll", 16, "f92bbb7002fe45078885fd017e647a377cedb2ae25b70711e305076b7b789d41"),
            ("SigmaLongPathsAll", 19, "cff30705e55da8b83ad687967fbd0362ce619675027de8e2d96b0084d1dd609b"),
            ("SigmaLastRowsAll", 11, "111f02e6a990ccb484e79044d2e99eda1f0ead41d3c3c24912b3c1a4d80f0123"),
            ("SigmaShiftsAll", 23, "64d0a34d9a39acb6aa75d0ab1bc1b4f020ec2c0abfd0685650da32a08ec5aa2f"),
            ("SigmaLocalLiftAll", 19, "f66025453565bcb21b7af36f91a6011270a47ba7ce3a2648e69d2b5991377ade"),
            ("SigmaShortStartAll", 18, "579e9bc647f770451a79d4eb0af7314734a25c5fe9ac8a0993456c1787715318"),
            ("SigmaQuarticAll", 17, "ae8b3f5080f3f59d43ad40fe1ce1404aa788946eebc7febd6fcd85f693152b3a"),
            ("SigmaQuarticLiftAll", 22, "9bd1af635de9c7d2ce1f50e4866f293450ce6d5c8a284790bf97eda82d1130a8"),
            ("SigmaQuarticWindowsAll", 15, "e95059e68ead6d39035b3733feb90b143db13cabc0489615d89056be96aaa932"),
            ("SigmaQuarticStepAll", 13, "2f73763d9ce43e5189fbf8da9f07b1c06d79eca54606d5a8afa9bf8888527c25"),
            ("SigmaLeadChoicesAll", 16, "bcd288ab93a359dc06509d6452b6a8bbf419f628cdd89049bf1cf74f39aa3549"),
            ("SigmaQuarticBudgetAll", 13, "ca046a77e60944a320f7a626e79b3397087ed3adfe52a4ec947a2704bf9cb5ae"),
            ("SigmaShortProgressionAll", 8, "20fa4e0e70aefbbbb78e1bd58d658d9712c1ef49ccbd663b38100de888363d3f"),
            ("SigmaQuinticOffsetsAll", 29, "4cd2357f1f53cfa5a23973eb07b9450a11c2ab7302dafe8f2d4518d03fd54449"),
            ("SigmaRationalMeshAll", 32, "d98a0905d6fe11a2aee2874e118d767c4442628f068ad072a4cc7cfaadfa3d8b"),
            ("SigmaRationalReturnAll", 20, "cf38c638a80d8b9b3d2ce73c08d010cfae4d78ab67e90bec2156d37ee4748478"),
            ("SigmaGridCurveAll", 18, "f98256b9227bf92d9d23c26d657593327ce058baf3b42c47a66dd14fbf1eff6d"),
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
