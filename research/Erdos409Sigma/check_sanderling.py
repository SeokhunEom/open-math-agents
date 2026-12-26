"""Check the fifth-power scale on prime chains with small affine changes."""

import json
from pathlib import Path
import shutil
import tempfile

import replay


DIGESTS = {
    "SigmaLatticeAll": "e2ffaf548884c4844e54bcd0633322ee31abb6a10e9ca814c69e373ec7dfa9a4",
    "SigmaArcAll": "6860dc065c7f544daede69fabf8e02aa97b875b3597180d5b5dcff6ee7f39c10",
    "SigmaMovingAll": "8dd3cc54eacfbc60f1d9e7c53c3b9e0cf54298daf4d16c839689de93afff9767",
    "SigmaTurningAll": "873769d4d33eb38bc2a7e48f00355f1d18c34ed45f22fb9d07790f1f5cbe9c1d",
    "SigmaIntegralPathsAll": "f12b6b00b71cddbaf7bb7139ebed8a2abc6059573291b38f0e1412c077e1d00a",
    "SigmaSmallStepsAll": "df02d08b793acd7ab040395b6d27e6b6a44d90614426e0f933ffb672aa61dcf2",
    "SigmaLocalShapeAll": "395f4832ccbdfc4fc90c37e9a94aa96a5c797ed75919bfdd7cfde80f4d9cd220",
    "SigmaSafeSamplesAll": "c293cda09ed4c5c93c1ddf485e4f09200416ce30e77bc7da5ee76fd948a6740b",
    "SigmaTranslatedAll": "f92bbb7002fe45078885fd017e647a377cedb2ae25b70711e305076b7b789d41",
    "SigmaLongPathsAll": "cff30705e55da8b83ad687967fbd0362ce619675027de8e2d96b0084d1dd609b",
    "SigmaLastRowsAll": "111f02e6a990ccb484e79044d2e99eda1f0ead41d3c3c24912b3c1a4d80f0123",
    "SigmaShiftsAll": "64d0a34d9a39acb6aa75d0ab1bc1b4f020ec2c0abfd0685650da32a08ec5aa2f",
    "SigmaLocalLiftAll": "f66025453565bcb21b7af36f91a6011270a47ba7ce3a2648e69d2b5991377ade",
    "SigmaShortStartAll": "579e9bc647f770451a79d4eb0af7314734a25c5fe9ac8a0993456c1787715318",
    "SigmaQuarticAll": "ae8b3f5080f3f59d43ad40fe1ce1404aa788946eebc7febd6fcd85f693152b3a",
    "SigmaHazelPaper": "2f644125d7b6775ecf0076d9d5d7a439ce324be8344b0d0db2433fa19300f095",
    "SigmaInletPaper": "530c5670a07c8b7884e270badc1d5b36d44d43d754340b6536975944abfb8523",
    "SigmaHollyPaper": "b40b968b4925038211812725ed37997eaf96a2407d2ff5358bc0d95981d1c7f3",
    "SigmaFernPaper": "12245baa68c0426045128603aaf9a26bd4b2835356f17a92d3971104292d1b39",
    "SigmaCypressPaper": "fae68fb1ee6a058ef43f27632c5e78d190e9762a0bce47fbfc1d6450f03959f2",
    "SigmaIvyPaper": "ddbca853ecce925b828d4cac8e6d008610023517b9e03a7315d648a553463d46",
    "SigmaPetrelPaper": "b8423a3088c607b35cf1b6c48499485702bb22c2cffa66fa3469c8c38469ab05",
    "SigmaGannetPaper": "2d2efafeb40d0e5a5582d07ffb1ab858e4755175131664b2c781c017a9cd5a4a",
    "SigmaFulmarPaper": "550436ff6311ec2a6e289308112e128997a6eb7fe5e04d92b86dcba126611b75",
    "SigmaKittiwakePaper": "5b1c42cc422602d16a0b94901a5f6ac01ed216abdf5a0e92af002700c7f26bce",
    "SigmaLoftAll": "46fc5ce96f0e5a023a08bc5e4ff428b9a4df967bce532865068b69b1e8277f72",
    "SigmaRedpollAll": "2d5d309569e567e9a6142a0bc6cad5a8f700512326c029148b974521755c01ba",
    "SigmaAlbatrossAll": "a6a787bc797f5cb6f9d139fdb3040bd782f7414ecdbeb2acb20c22bb1b755ad1",
    "SigmaAnhingaAll": "a3d8992bb53e8e31c587c4a6088b35435608a71c606be44c1f19962946b87e3f",
    "SigmaParulaAll": "c43f4ada14610c9ff45722f1a3a9817e6386efd22b60c52f9eb1e24bebeb15b9",
    "SigmaQuarticLocal": "dcdadb2f6bcfc8862be6afcf68aaab9e4dcff39098621ef5b0048024128bbf6a",
    "SigmaQuarticSpecializationAll": "f294e09d3d665f61b93dc51e706252665c7e543e2b8c6316b5d8c6754ed65f1f",
    "SigmaQuarticPlaceAll": "528328b5185f84622e5baa13c819cd20be084767d529c0fb68c47fb45bba23f9",
    "SigmaQuarticUniformAll": "b4319086b633eb9958e18a215caa1c8ae55648273ec0f16e9959e2bac0b100f2",
    "SigmaQuarticSourceAll": "4530e99d51e766744c8189a22a49b62e61f27f598120cf18008daa4dc54ce4b8",
    "SigmaLinnetAll": "a78ee7bd1ddaf9bafc5d8301f1ee655121b455947a19881af14da492496e7b8f",
    "SigmaVojtaAll": "a8745d229069ccb0286fcd8a350aa55af8dcdda2331901986571cb20a8e0079c",
    "SigmaQuarticSumAll": "40d2f4ad9b623ed1f5a52e4e42aef0e7472d14856a9fd8d065d7da6639ee9e1a",
    "SigmaQuarticGrowthAll": "129184aa6aaf2e87ba56fe05ada1ef47e17c59e17b052ed9f284d9f607912ee8",
    "SigmaQuarticHeightAll": "b8338341ba273fa20471f730309e486b17147d130e6c6541f00b8b783c071c1d",
    "SigmaQuarticTheorem": "57790d26196652fc7df4fc98920ef197e87fbf63f5a0e638e0e8641dfc57c786",
    "SigmaAffineSize": "4eff4488cabcb67d22c14ef45e0d1001176082c8266eb2bf64bcb2b1766331bf",
    "SigmaAffineDigits": "7dc9adb971763d459c9b47807cd35a930a74f6c2a653a803ed5f87ec932e227b",
    "SigmaAffineCubic": "fd0e2ac3a70fa74fd1145d615145f4fe945681f36ec0549d93a213f2806dc3e7",
    "SigmaAffineRoot": "89c05c471629c555815eccd292219c3ce82af367669d897d14d4f128d3210d20",
    "SigmaAffineTable": "a6c78075239c4ebc6bcae38c4ad1a338991aa1e295ce84ba8e5fef5ee55210bb",
    "SigmaAffineEstimate": "520b7d23d233d18904003a000911e57c55090487f5fc5306bba1554429e1f263",
    "SigmaAffinePencil": "d776791989f22e27f33d58851134b430cced187b8ff931bfc9a9a1597c4b0733",
    "SigmaAffineChange": "65271354b5952ccccc9eb0c39a5664ecd7c585a22c24ac01a3773e9145fc11c4",
    "SigmaAffineChart": "b386e9f2ebbf1261103f0b5ab35ee13d005274abec7e84afa081905cd1b3d204",
    "SigmaAffineValues": "25c22a4bdfa81dc98ed9a8541ee8e704b19af790262fe33fe1aa801dedec165b",
    "SigmaAffineModulus": "ad5061e514bb7a860ff58868f89c9641fec8da80d8d4316bcadf2b753fbdef4a",
    "SigmaAffineExact": "516df4b5acf751c7c4ccd7cb8dc9ad5d59ffc612e2e532f1d359d1b2b1bb1c39",
    "SigmaAffineWitness": "e139a48d22f30b764d2db6a52224d86039da92a39e6c9d0b4fe59e48cc16d18e",
    "SigmaAffineMargin": "e6a6ebe8f2b46451fea338617499fce55b07cae8f1fb503b2e8f2bcfeed098a6",
    "SigmaAffineTransport": "4d5ede2f59d82ce9848fd29b30e9f736f7e3b8ec5e4fe0e672ed3f5e40f8379f",
    "SigmaAffineIdentity": "7561f021ff43ecb166f385af7eef5b96d0db4f7a13e4fdc17df889c77d6f2618",
    "SigmaAffineRational": "f9cb245951cae1355096d4bcfb2c34183c60e950dd0d3bd2249661cee3e3bf8e",
    "SigmaAffineMatching": "d114fe37c753aeed7eee1f1f62e4e515e78639c94a724873dac2df3cdcfcbd6f",
    "SigmaAffinePositive": "b0ad2147ed02985832c4d28f1894e8e78323df28b583f686f9722e8cda0a5ab1",
    "SigmaAffineDegrees": "9b032c6d5cd34717a1a772a0a64bedb1069d445c26bc219454664a2ca360c791",
    "SigmaDyadicAll": "8b91c0f134bdbc9fd771bfe4dafa023d296d4db11ffac0998e111adf2870e1e7",
    "SigmaTwinStep": "dc53d3f2acfbb5dfd7aff580fb5e22a2585a007912b65d906903fb5c16fada8c",
    "SigmaTwinSquare": "42ba538f0316e58af63e1f7c2d357d796c1fc5654a77d87848d7c10df672ad09",
    "SigmaTwinFrobenius": "5cac55a67d4b9292f68489b1ade857a02a4363bbec47fe935ac2ac22b8327059",
    "SigmaTwinReduction": "b1a08e41cd348b6943de384af1bd6e0cee27f8d74abdae743fdb35b2085a7d20",
    "SigmaTwinAffine": "62813939e7c857b906be97ddca152c9e8e969d97dadc3bfee10e0e2f21332a49",
    "SigmaTwinLift": "3f3600603a618927f74fd9e7e939058fcad37ad1b913d6fa057220b735cbbc68",
    "SigmaTwinSeparate": "14d0cc1bb798938146fcea757833b30dca8923b071e4c4548930de10191e4f9a",
    "SigmaTwinBound": "d8bb843919d28ec9cdb096ff9768644ab7552b757d9a2d53b6473dc6220f4edc",
    "SigmaTwinColumns": "c78c8a1490cbc7b76cbab3ff0d8caf5154bdbe644faa271fbab0f3fedf23863a",
    "SigmaTwinTwo": "2ee669669a8e9837790547ee434ffddb118ccd4ba76aafb42bd13c2af4d66d64",
    "SigmaTwinCoefficients": "7c23e19965bf28c81019d3831d9a24da60e31b076486bb1b294bd57d57cef3b3",
    "SigmaTwinRead": "38f47dfe822f56dc549a521c95e162cca9714fb60d7426d3fe9141add2ed63fe",
    "SigmaTwinUnits": "a7be1a32dc6f30a5b19a5ee91dee57da682d8761204017bccf373c5de0d93961",
    "SigmaTwinGraphs": "0fe75e7ae72bb130271ff32c40d7b03975599c0d020e212976fb835df35dbc51",
    "SigmaTwinVisits": "99142eb8c5e44211d6beeb66adf0436f2b1917ac1766c34f0fc75fd874be1b66",
    "SigmaTwinLength": "9405d546bbbb55a13882723edadf2e8cca0c9bb08e4be7a7b6df50383214dbc1",
    "SigmaAffineLinear": "29d6e35a896232a3ee4e67515e446e892bd8548295fac6da0aee82f81bc2e4c5",
    "SigmaAffineExclude": "21da116c115a16e2b9cbd6af13b23a07da59a31ee61ef6540f46258c37f31717",
    "SigmaAffineSamples": "8d6849c3424fa27ea211e6bd810c7581f7b07923462721963afc177c2072d7dd",
    "SigmaAffinePath": "647ab12a90ac20e623d7a525c92a66bf41fbedd522f5725774a1d2e9f363141f",
    "SigmaAffineConstant": "595c4d18f4c12746c06f64a42be355f6737206eb4e009c3277dcbf14f60daedd",
    "SigmaAffineDouble": "dc4c941701902265121ed9ad990158bf859ede43b6fcbe2a0643fb0570f0fb1b",
    "SigmaAffineLength": "e9277633f98af43a97879b56e900680b2f51c68cf4315b89367cc9ef5c331b5e",
    "SigmaAffinePrime": "d5c1b1ac1f7202681413830b568ada6aeb6f54929b7a3fdf51ef6745b7c2b4fc",
    "SigmaRazorbillAll": "e41adcb525dd8ca473944b6b69ad7dd3fe6f9f8049a24ce9d4644e53c47776f4",
    "SigmaPhalaropeAll": "649e1cbb8fa1d336c5a84b7c4a57818b42559f0cd6c87da9c6d36c891d99712b",
    "SigmaQuarticBandAll": "85b0e7a6f8e17d745568f2984d204f1cf9d14e31964260c5c75f7d7a09ac0d59"
}


def main():
    here = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="sigma-sanderling-") as tmp:
        root = Path(tmp)
        (root / "checks").mkdir()
        for name in ["graph.json", "sources.json"]:
            shutil.copyfile(here / name, root / name)
        archived = json.loads((here / "shearwater.json").read_text())
        hashes = {}
        for name, digest in DIGESTS.items():
            path = replay.application_path(name)
            report = Path("checks") / (name + ".axioms.txt")
            replay.check(here / path, digest)
            shutil.copyfile(here / path, root / path)
            if name in archived:
                (root / report).write_text(archived[name]["axioms"])
            else:
                shutil.copyfile(here / report, root / report)
            hashes[path] = digest
        (root / "applications.json").write_text(json.dumps(hashes))
        replay.BASE = root
        replay.APPLICATIONS = list(DIGESTS)
        replay.main()


if __name__ == "__main__":
    main()
