"""Recheck the obstruction to growth below the seventh power on the unitary branch."""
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
    todo = ["SigmaFrithAll"]
    while todo:
        name = todo.pop()
        if name in required:
            continue
        path = replay.application_path(name)
        replay.check(source(path), hashes[path])
        required.add(name)
        todo.extend(re.findall(r"^(?:meta |public )?import +(Sigma[\w.]+)",
                               source(path).read_text(), re.M))
    with tempfile.TemporaryDirectory(prefix="sigma-whimbrel-") as temp:
        dest = Path(temp)
        replay.BASE = dest
        replay.APPLICATIONS = [m for m in order if m in required]
        replay.require(set(replay.APPLICATIONS) == required, "unknown dependency")
        print("Checking", len(required), "applications including 76 new axiom reports", flush=True)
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
