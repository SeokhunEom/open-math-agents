"""Check the sub-sixth-power obstruction for allowed nonterminating orbits."""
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
    todo = ["SigmaCliffAll"]
    while todo:
        name = todo.pop()
        if name in required:
            continue
        path = replay.application_path(name)
        replay.check(source(path), hashes[path])
        required.add(name)
        todo.extend(re.findall(r"^(?:meta |public )?import +(Sigma[\w.]+)",
                               source(path).read_text(), re.M))
    with tempfile.TemporaryDirectory(prefix="sigma-guillemot-") as temp:
        dest = Path(temp)
        replay.BASE = dest
        replay.APPLICATIONS = [m for m in order if m in required]
        replay.require(set(replay.APPLICATIONS) == required, "unknown dependency")
        print("Checking", len(required), "applications including 174 new axiom reports", flush=True)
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
