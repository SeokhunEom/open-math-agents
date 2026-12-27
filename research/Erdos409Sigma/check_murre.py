"""Verify the three recurring prime patterns and neighborhood projection at the ninth-power scale."""
import json
from pathlib import Path
import re
import shutil
import tempfile

import replay


def main():
    here = Path(__file__).resolve().parent
    expected = json.loads((here / "condor.json").read_text())
    for name, digest in [
        ("SigmaEstuaryAll", "920bcaa7a7085e6c96f285e87697154b3424b6b341da534b8ad4e89eea628523"),
        ("SigmaLagoonAll", "2b9d274a180e54b90460fe8264f13da49797dcea145adda136b33706195707f7"),
        ("SigmaMarshAll", "003e5c669165e4d5b1358057566c40186ae88f2b88a48a3b609b41e8e836e618"),
        ("SigmaSoundingAll", "8751f5823e75b2c32bd127826690a26352f4dbbe581a8eb2413bddcd37ef605c"),
        ("SigmaFrithAll", "a1a3ae4d06c217954d0c4e693c7335a4b5ed306633d38f35e8bdde1db657e0cc"),
        ("SigmaShoalAll", "d3abf041471856f1611c16a4db132fcf62af33de64d06449581380d828a16cda"),
        ("SigmaCoveAll", "494a190c3438b4826397a177bf6743bd98433af8ebf9f61554420d4df85f5260"),
        ("SigmaBarAll", "e947bc95910fed8be71d0ffc155a4347adc5ac44a1d85b9439eddfcde25bd5cf"),
        ("SigmaHavenAll", "55f0849d2bee6d42036b9d181842921b23e1c985af3d87002c074fcd65380a7c"),
        ("SigmaInletAll", "00beb0d18a0b73a1958e6b6e3d31ffd86530d3dd1cadec5e2c3db9ad022d0d5c"),
        ("SigmaBreakerAll", "2ba7e20fabb2d93e8012dd272bd1165dc93d297f925d8fc406809abddb5d8e0d"),
        ("SigmaCreekAll", "323754477288027baf72a56d1e79e70404ed9b85f5317caac92bfc394207da46"),
        ("SigmaShingleAll", "c8f9e0f966003fe1466e20580b5335707422d724826e498817d038c6148634e5"),
        ("SigmaBankAll", "f06132e1cb9b783ce2a839b061f0be8e0b8565918231b10678b3b08d41e506b5"),
        ("SigmaStrandAll", "001dbfcf9458de77ab6467bc15270434c9fcceb3ac7eff6e8fbc158353ebe5df"),
        ("SigmaSurfAll", "a10e17f3cc35844a1e65b7eeaaa693de3d9339a5551889d2adacf10a4925e641"),
        ("SigmaHeadlandAll", "5507e9d6bca435c3e44997a332c37c681c70fac84eb47c6b7176f953dd7bb2e5"),
        ("SigmaCapeAll", "f74889e066e0e1b905082ba44b28cfaf834e203803b971b90ae31c7178fcae22"),
        ("SigmaCoastAll", "4ca3e29ea62cee5ed9667f8c75868c55e11fc16324ec336bbdd3b4777e883b94"),
        ("SigmaCliffAll", "a973a865ace77b62d8f122be40e35c2db2efe2eb99b692577473cae82ce6b657"),
        ("SigmaSwellAll", "4fb913c55b2177729d13d35635264832b8db99c094c8fc0c866ac8eacada289c"),
        ("SigmaShoalFlowAll", "97e96bc3475f983cd116190a17f6fb532fb867ca8858abe7c07a8e37747cf04e"),
        ("SigmaTarnAll", "64ac1d1246f48d277af2ba02d539229595aaa4a178b0588e3918a7e203772fc4"),
        ("SigmaBasinAll", "3585eac0440364ba89fb821134217c56f6fe2b55051a32086f9fa5648d5777f3"),
        ("SigmaInletWideAll", "e0b75fab578dc98ffeb7fb2a72c734568e986e7ee55e2b7a5bf8b181c847b59f"),
        ("SigmaRoadsteadAll", "9332de5d7b5e773eb6668f4a2a14be0ef1fad5f61390a39fe48ebbda4d691c8c"),
        ("SigmaRoadsteadData", "65225f23003e05feea219892dc091388de1d64db793cf60729c69185889f9a6b"),
        ("SigmaRoadsteadClean", "472b7b7848ac6ab1743607e3fe020560f7e64118854ba07260fa596e17dbea66"),
        ("SigmaBreakwaterAll", "348b3b1bcce35daee6a9ef053c275a4f3e1809ef8b602d6a60626986218f23eb"),
        ("SigmaBreakwaterRows", "811cb24473030d02682721d6a4b5da8140c1d77a6ef054a86818cc9672ee5c02"),
        ("SigmaRoadsteadEnd", "90e1806af003fc24e262dd2da2aa3e899d52935c7e767c7aa4a839449e9a39e2"),
        ("SigmaCragAll", "3d9c4facec8b9462b5919822418ba5b4c14219e93da0d96718eeca2ada2ba699"),
        ("SigmaScreeAll", "b6e5f3577e367f1f2185b86f4da61324d3f4e9a442aabcfedec42272b1ead67f"),
        ("SigmaRidgeAll", "2baa995ffff14e677c5ee15b1fedef62b93e676e5a8e7786c01891dcddf717b3"),
        ("SigmaCairnPath", "d7e9130a3ec2d50566c56eb52d59be94d477e6140285ec6197032228a6c8729b"),
        ("SigmaForeshoreAll", "52d0e86f61301496d97125e491b3543c406b96e76423afe2b86ba39408015283"),
        ("SigmaCairnAll", "cdbe4031f3c40f466cf13b26bc9d5375378d30796dd205cc2d639220c935b26a"),
        ("SigmaOutcropAll", "5a331e553ab05a098119d8537d21b5152b8e9ec1f1475ec311337bdac65c2249"),
        ("SigmaShaleHawk", "fda343d9055df788fb039c17ccb35fde228a2be1c23d7aee973433c465c71332"),
        ("SigmaShaleData", "6ff1b359d8c314ead5ee691008464989e1274626d5369170779e7ed8bf865796"),
        ("SigmaShaleTrial", "6542926baeb0075d41553c5d241820481a58804d72a4e3e289086f64e94dd3aa"),
        ("SigmaShaleSelect", "090ed76906e6f931c46b63ddfb436965c6b801be677cd610e29610e2be043546"),
        ("SigmaShaleTriple", "c915ed2444da1d2976d00ba1b7ab63c8fca1c60a38521b928ee92deaa8db8e97"),
        ("SigmaHarbourSample", "14243bb5e9a258f4d2097e22a866d95393cfe5f9af4c9acf520137f280669144"),
        ("SigmaShaleWindow", "7650b670af25c344694fa6e8c70e71190d3a5d3349ee9b164a26507723fe3948"),
        ("SigmaShaleAlign", "0c3a1f1716f3ef74bc1bab2b7c3d602cb327dd5f6036d0319bb3fb5792328c0d"),
        ("SigmaHarbourPacket", "28e2180958d5104c146d8f2fbfb48da6bc6c0dd9b6d98ef83f146dffe4799d69"),
        ("SigmaHarbourExtend", "eae252ec8ff0939a3835d9450b2084232b51c57029033d82e463c975406c1a58"),
        ("SigmaShaleEngine", "45ea865726ef3ba39c09baee72485f32be43e4ce21feaf34a74124f4fec924d8"),
        ("SigmaShaleRun", "5c1bc4f6c8469b345d70f902f0a7a83fffd60e45a3ca53dae15ddb4d7e54f26b"),
        ("SigmaHarbourPredict", "461adfc1486fd368dc6ba420d234617e3894e4b158c217fa3de525451b6f780a"),
        ("SigmaShalePrediction", "37950ea07cb758f70773b95947123259aaf839360c9fdf7d2354a2400e3129eb"),
        ("SigmaHarbourIbis", "bafcde4b05b1d87bd0c86f121ed507ad9fa9a102f96d40d50e9a71453e70f018"),
        ("SigmaHarbourEgret", "5896a74adbb689c4ee99918c5ffc3bf055a270fac9aa3c4dcf893bb7d9b53438"),
        ("SigmaShaleAll", "d047c02da295475245dda9d588bdccd97ccfd7243dcd88a53910c82e73d87c91"),
        ("SigmaCairnExcluded", "d6505aa18c30d24cb6337a229246adac50020eb56717b7fbdf13c88c280e97bc"),
        ("SigmaHarbourBundle", "1ab068bb8b739fd0d3638406a92d32f5eb0f1d05eb5e2758f6db2481ad9cd9b5"),
        ("SigmaHarbourAll", "c43ddf82c28d0e1ab8ce05b954e044393cd312734947c1dfc680c14218aa9b08"),
        ("SigmaFlintAll", "e1c42d33c8377a9fdf03e2a55c794a0e4b40b64a56c685a55bf88858c607d43a"),
        ("SigmaFlintData", "f4f06ee078407a4f1fdf8027dbbe6d01b73fe2d35e605bc31bd3fa55f27e76f4"),
        ("SigmaFlintFull", "b068269c4e1c81d5da7658b7e71c809b04076a7a62e78ff5bfa056ef5fcd62e5"),
        ("SigmaOutcropSix", "9f123b2a06833257bd1603f89950c2a7de8a14e0e922c2dc8fa893428fff0542"),
        ("SigmaFlintReady", "0aa4da030d8e7f9bd8db0c772282007fb8c4ff605a2f4c07cb6444787149fb3b"),
        ("SigmaFlintMixed", "4690c1f8e821c93dac63ae9294789861fd081adbd10b4c1bd3b372d7242b30bf"),
        ("SigmaBasaltAll", "0c5a42bdd53d66656d18b4bf3ff0397515b8f57c17d67d538b839e656b28544e"),
        ("SigmaMooringAll", "eb7a83a026854b1efd77045c836f4eb4a102dd44174b05eeef1fa4bf7d30f386"),
        ("SigmaMooringFree", "794497d07c7d379b980abc0ac27e052c5a5d6b3b442ccf0899a33803db70c9cc"),
        ("SigmaMooringFour", "0115ec488e74ee1405e128f1dc844ee978b3e5256b07a32ce9d58a3532a1e569"),
        ("SigmaMooringRank", "7e795c1ddd0e609369ab7189f0d5afc2cce78f658d9df981537008273f153311"),
        ("SigmaMooringSpace", "26ed02071c8df10d071665520cb3188f21e2f9648475b4c681a4351b06e7bda5"),
        ("SigmaGroinRow", "3db993c0d5bc420380b4bbc209255f8ac67215dcea3782e9d707fa53df7ced82"),
        ("SigmaGroinRecover", "31d7a0e33d2c811b90dbb930a113f20414a1c8a866f3023502cd671e7bc05fba"),
        ("SigmaGroinBranch", "0ae0744f8f91c3e29bdecf4f702f7e4a3d9578a974ee36b2fdf753878a7d3066"),
        ("SigmaGroinScarce", "c9b810c83daf37139dbb50ba62fcb153e60f30e462cea9f28f301fc82d7feda6"),
        ("SigmaGroinNeighbors", "9adbfebdbc90f0dbdd3b2739c8fd93747641246c01f0c1356b3b40050419d4c2"),
        ("SigmaGroinProjected", "965a695b1c53f7c2f7420481c13877ae6693bbee4816c88cdaedf919160868f8"),
        ("SigmaGroinAll", "3235c2530094f3d4df02a2f187224ea4ee1b1c16b3e64da33df3be63bb56d589"),
    ]:
        expected[name] = {"sha256": digest, "axioms": (here / "checks" / (name + ".axioms.txt")).read_text()}
    hashes = json.loads((here / "applications.json").read_text())
    for module, record in expected.items():
        hashes[replay.application_path(module)] = record["sha256"]
    def source(path):
        return here / path

    order = list(replay.APPLICATIONS)
    order.extend(expected)
    required = set()
    todo = ["SigmaGroinAll"]
    while todo:
        name = todo.pop()
        if name in required:
            continue
        path = replay.application_path(name)
        replay.check(source(path), hashes[path])
        required.add(name)
        todo.extend(re.findall(r"^(?:meta |public )?import +(Sigma[\w.]+)",
                               source(path).read_text(), re.M))
    with tempfile.TemporaryDirectory(prefix="sigma-murre-") as temp:
        dest = Path(temp)
        replay.BASE = dest
        replay.APPLICATIONS = [m for m in order if m in required]
        replay.require(set(replay.APPLICATIONS) == required, "unknown dependency")
        print("Checking", len(required), "applications including 202 new axiom reports", flush=True)
        for common in ["graph.json", "sources.json"]:
            shutil.copyfile(here / common, dest / common)
        selected = {}
        for name in replay.APPLICATIONS:
            path = replay.application_path(name)
            selected[path] = hashes[path]
            (dest / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source(path), dest / path)
            report = (Path(path).parent / "axioms.txt" if "/" in path else
                      Path("checks") / (name + ".axioms.txt"))
            (dest / report).parent.mkdir(parents=True, exist_ok=True)
            if name in expected:
                (dest / report).write_text(expected[name]["axioms"])
            else:
                shutil.copyfile(here / report, dest / report)
        (dest / "applications.json").write_text(json.dumps(selected))
        replay.main()


if __name__ == "__main__":
    main()
