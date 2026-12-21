"""Check the prime-chain theorem through SigmaPhalarope.escape in an empty build directory."""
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
    compat = "version 4.33.1," in version
    edits = {
        "SigmaAffineCubic": ("coeff_X,coeff_C] <;> norm_num", "coeff_X,coeff_C] <;> norm_num <;> rfl",
                             "f8fef6116acf8f59b7095b919f0a0ab98d90a8428a682a8dd0e1c8743e0b6420"),
        "SigmaAffineExact": ("cp.dvd_mul_left_iff.mp", "cp.dvd_of_dvd_mul_left",
                             "ce9cc08879ca67254d62b122e012cfc23e53203f42ded56e34ee8fcb9f82d790"),
    }
    newer = json.loads((root / "shearwater.json").read_text())
    with tempfile.TemporaryDirectory(prefix="sigma-phalarope-") as tmp:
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
            ("SigmaAffineSize", 6, "4eff4488cabcb67d22c14ef45e0d1001176082c8266eb2bf64bcb2b1766331bf"),
            ("SigmaAffineRoot", 3, "89c05c471629c555815eccd292219c3ce82af367669d897d14d4f128d3210d20"),
            ("SigmaAffineCubic", 6, "fd0e2ac3a70fa74fd1145d615145f4fe945681f36ec0549d93a213f2806dc3e7"),
            ("SigmaAffineDigits", 5, "7dc9adb971763d459c9b47807cd35a930a74f6c2a653a803ed5f87ec932e227b"),
            ("SigmaAffineTable", 3, "a6c78075239c4ebc6bcae38c4ad1a338991aa1e295ce84ba8e5fef5ee55210bb"),
            ("SigmaAffinePencil", 2, "d776791989f22e27f33d58851134b430cced187b8ff931bfc9a9a1597c4b0733"),
            ("SigmaAffineChange", 3, "65271354b5952ccccc9eb0c39a5664ecd7c585a22c24ac01a3773e9145fc11c4"),
            ("SigmaAffineChart", 6, "b386e9f2ebbf1261103f0b5ab35ee13d005274abec7e84afa081905cd1b3d204"),
            ("SigmaAffineValues", 4, "25c22a4bdfa81dc98ed9a8541ee8e704b19af790262fe33fe1aa801dedec165b"),
            ("SigmaAffineModulus", 2, "ad5061e514bb7a860ff58868f89c9641fec8da80d8d4316bcadf2b753fbdef4a"),
            ("SigmaAffineEstimate", 4, "520b7d23d233d18904003a000911e57c55090487f5fc5306bba1554429e1f263"),
            ("SigmaAffineExact", 2, "516df4b5acf751c7c4ccd7cb8dc9ad5d59ffc612e2e532f1d359d1b2b1bb1c39"),
            ("SigmaAffineWitness", 2, "e139a48d22f30b764d2db6a52224d86039da92a39e6c9d0b4fe59e48cc16d18e"),
            ("SigmaAffineMargin", 2, "e6a6ebe8f2b46451fea338617499fce55b07cae8f1fb503b2e8f2bcfeed098a6"),
            ("SigmaAffineTransport", 3, "4d5ede2f59d82ce9848fd29b30e9f736f7e3b8ec5e4fe0e672ed3f5e40f8379f"),
            ("SigmaAffineIdentity", 2, "7561f021ff43ecb166f385af7eef5b96d0db4f7a13e4fdc17df889c77d6f2618"),
            ("SigmaAffineRational", 4, "f9cb245951cae1355096d4bcfb2c34183c60e950dd0d3bd2249661cee3e3bf8e"),
            ("SigmaAffineMatching", 2, "d114fe37c753aeed7eee1f1f62e4e515e78639c94a724873dac2df3cdcfcbd6f"),
            ("SigmaAffinePositive", 2, "b0ad2147ed02985832c4d28f1894e8e78323df28b583f686f9722e8cda0a5ab1"),
            ("SigmaAffineDegrees", 2, "9b032c6d5cd34717a1a772a0a64bedb1069d445c26bc219454664a2ca360c791"),
            ("SigmaAffineLinear", 2, "29d6e35a896232a3ee4e67515e446e892bd8548295fac6da0aee82f81bc2e4c5"),
            ("SigmaAffineExclude", 1, "21da116c115a16e2b9cbd6af13b23a07da59a31ee61ef6540f46258c37f31717"),
            ("SigmaAffineSamples", 4, "8d6849c3424fa27ea211e6bd810c7581f7b07923462721963afc177c2072d7dd"),
            ("SigmaAffinePath", 2, "647ab12a90ac20e623d7a525c92a66bf41fbedd522f5725774a1d2e9f363141f"),
            ("SigmaAffineConstant", 5, "595c4d18f4c12746c06f64a42be355f6737206eb4e009c3277dcbf14f60daedd"),
            ("SigmaAffineDouble", 3, "dc4c941701902265121ed9ad990158bf859ede43b6fcbe2a0643fb0570f0fb1b"),
            ("SigmaAffineLength", 2, "e9277633f98af43a97879b56e900680b2f51c68cf4315b89367cc9ef5c331b5e"),
            ("SigmaAffinePrime", 2, "d5c1b1ac1f7202681413830b568ada6aeb6f54929b7a3fdf51ef6745b7c2b4fc"),
            ("SigmaRazorbillAll", 46, "e41adcb525dd8ca473944b6b69ad7dd3fe6f9f8049a24ce9d4644e53c47776f4"),
            ("SigmaRedpollAll", 65, "2d5d309569e567e9a6142a0bc6cad5a8f700512326c029148b974521755c01ba"),
            ("SigmaPhalaropeAll", 20, "649e1cbb8fa1d336c5a84b7c4a57818b42559f0cd6c87da9c6d36c891d99712b"),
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
            if compat and name in edits:
                before, after, expected_sha = edits[name]
                adjusted = src.read_text().replace(before, after, 1)
                cwd = Path(tmp)
                (cwd / src.name).write_text(adjusted)
                digest = hashlib.sha256((cwd / src.name).read_bytes()).hexdigest()
                if digest != expected_sha:
                    raise ValueError("Unexpected compatibility edit for " + name)
                src = cwd / src.name
                print("4.33.1 compatibility", digest, flush=True)
            cmd = [lean, "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                   "-DwarningAsError=true", "-o", Path(tmp) / src.with_suffix(".olean").name, src.name]
            built = subprocess.run(cmd, text=True, cwd=src.parent, env=env,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if built.returncode:
                print(built.stdout, flush=True)
                built.check_returncode()
            check_output = built.stdout
            expected = newer[name]["axioms"] if name in newer else (root / "checks" / (name + ".axioms.txt")).read_text()
            if compat and name == "SigmaAffineDigits":
                expected = expected.replace("digit_size' depends on axioms: [propext, Quot.sound]",
                                            "digit_size' depends on axioms: [propext, Classical.choice, Quot.sound]")
            if check_output.strip() != expected.strip() or len(check_output.splitlines()) != count:
                raise ValueError("Unexpected axioms or compiler output\n" + check_output)
            print(f"{count} axiom checks matched", flush=True)
            subprocess.run([lean.with_name("leanchecker"), "--verbose", src.stem],
                           env=env, cwd=tmp, check=True)
        print("kernel replay succeeded", flush=True)


if __name__ == "__main__":
    check()
