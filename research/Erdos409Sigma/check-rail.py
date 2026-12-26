"""Prove the prime estimates for genuine quartic paths with a terminal split."""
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
    newer = json.loads((root / "shearwater.json").read_text())
    with tempfile.TemporaryDirectory(prefix="sigma-rail-") as tmp:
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
            ("SigmaHazelPaper", 50, "2f644125d7b6775ecf0076d9d5d7a439ce324be8344b0d0db2433fa19300f095"),
            ("SigmaInletPaper", 16, "530c5670a07c8b7884e270badc1d5b36d44d43d754340b6536975944abfb8523"),
            ("SigmaHollyPaper", 30, "b40b968b4925038211812725ed37997eaf96a2407d2ff5358bc0d95981d1c7f3"),
            ("SigmaFernPaper", 20, "12245baa68c0426045128603aaf9a26bd4b2835356f17a92d3971104292d1b39"),
            ("SigmaCypressPaper", 26, "fae68fb1ee6a058ef43f27632c5e78d190e9762a0bce47fbfc1d6450f03959f2"),
            ("SigmaIvyPaper", 46, "ddbca853ecce925b828d4cac8e6d008610023517b9e03a7315d648a553463d46"),
            ("SigmaPetrelPaper", 40, "b8423a3088c607b35cf1b6c48499485702bb22c2cffa66fa3469c8c38469ab05"),
            ("SigmaGannetPaper", 41, "2d2efafeb40d0e5a5582d07ffb1ab858e4755175131664b2c781c017a9cd5a4a"),
            ("SigmaFulmarPaper", 35, "550436ff6311ec2a6e289308112e128997a6eb7fe5e04d92b86dcba126611b75"),
            ("SigmaKittiwakePaper", 19, "5b1c42cc422602d16a0b94901a5f6ac01ed216abdf5a0e92af002700c7f26bce"),
            ("SigmaLoftAll", 72, "46fc5ce96f0e5a023a08bc5e4ff428b9a4df967bce532865068b69b1e8277f72"),
            ("SigmaRedpollAll", 65, "2d5d309569e567e9a6142a0bc6cad5a8f700512326c029148b974521755c01ba"),
            ("SigmaAlbatrossAll", 54, "a6a787bc797f5cb6f9d139fdb3040bd782f7414ecdbeb2acb20c22bb1b755ad1"),
            ("SigmaAnhingaAll", 57, "a3d8992bb53e8e31c587c4a6088b35435608a71c606be44c1f19962946b87e3f"),
            ("SigmaParulaAll", 122, "c43f4ada14610c9ff45722f1a3a9817e6386efd22b60c52f9eb1e24bebeb15b9"),
            ("SigmaQuarticLocal", 216, "dcdadb2f6bcfc8862be6afcf68aaab9e4dcff39098621ef5b0048024128bbf6a"),
            ("SigmaQuarticSpecializationAll", 16, "f294e09d3d665f61b93dc51e706252665c7e543e2b8c6316b5d8c6754ed65f1f"),
            ("SigmaQuarticPlaceAll", 66, "528328b5185f84622e5baa13c819cd20be084767d529c0fb68c47fb45bba23f9"),
            ("SigmaQuarticUniformAll", 44, "b4319086b633eb9958e18a215caa1c8ae55648273ec0f16e9959e2bac0b100f2"),
            ("SigmaQuarticSourceAll", 69, "4530e99d51e766744c8189a22a49b62e61f27f598120cf18008daa4dc54ce4b8"),
        ]:
            src = root / (name + ".lean")
            digest = hashlib.sha256(src.read_bytes()).hexdigest()
            if digest != sha:
                raise ValueError("Unexpected source digest for " + name)
            print(src.name, digest, flush=True)
            if name == "SigmaIvyPaper" and "version 4.33.1," in version:
                # Keep the original proof statement. Normalize the exponents explicitly
                # because the earlier convert/ring combination fails on this toolchain.
                proof = src.read_text().replace(
                    "  convert k using 1 <;> ring\n",
                    "  rw [←pow_add,show (82:ℕ)+134=216 by decide]\n"
                    "  rw [mul_pow,←pow_mul,←mul_assoc] at k\n"
                    "  exact k\n",
                )
                src = Path(tmp) / src.name
                src.write_text(proof)
                revised = hashlib.sha256(src.read_bytes()).hexdigest()
                if revised != "7cb8b62139728c19228b259a811ff506ed66a9135ddc8726e7e1c32ce38cc7b7":
                    raise ValueError("Unexpected Lean 4.33.1 compatibility edit")
                print("Lean 4.33.1 proof of SigmaIvy.light", revised, flush=True)
            cmd = [lean, "-j2", "-M12288", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                   "-DwarningAsError=true", "-o", Path(tmp) / src.with_suffix(".olean").name, src.name]
            built = subprocess.run(cmd, text=True, cwd=src.parent, env=env,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if built.returncode:
                print(built.stdout, flush=True)
                built.check_returncode()
            check_output = built.stdout
            expected = newer[name]["axioms"] if name in newer else (root / "checks" / (name + ".axioms.txt")).read_text()
            if check_output.strip() != expected.strip() or len(check_output.splitlines()) != count:
                raise ValueError("Unexpected axioms or compiler output\n" + check_output)
            print(f"{count} axiom checks matched", flush=True)
            subprocess.run([lean.with_name("leanchecker"), "--verbose", src.stem],
                           env=env, cwd=tmp, check=True)
        print("kernel replay succeeded", flush=True)


if __name__ == "__main__":
    check()
