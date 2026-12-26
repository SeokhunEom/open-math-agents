"""Check the absolute length bound for all quartic contact paths."""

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
    "SigmaQuarticTheorem": "57790d26196652fc7df4fc98920ef197e87fbf63f5a0e638e0e8641dfc57c786"
}


def main():
    here = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="sigma-tern-") as tmp:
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
