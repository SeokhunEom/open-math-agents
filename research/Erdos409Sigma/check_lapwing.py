"""Recheck two primes distinguishing followers of blocks on low-complexity tails."""
import json
from pathlib import Path
import re
import shutil
import tempfile

import replay


def main():
    here = Path(__file__).resolve().parent
    expected = json.loads((here / "skua.json").read_text())
    for name, digest in [
        ("SigmaLapwingAll", "1f79e53e1d6ecf25815d21c6827b1cd00f81a99f2341da2a4118d33d6e877569"),
        ("SigmaLapwingOrbitLow", "4ff00825a90102799b5280f1402a7469dc8a5ecf84ddcc8748eec08efe5804e6"),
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
    todo = ["SigmaLapwingOrbitLow"]
    while todo:
        name = todo.pop()
        if name in required:
            continue
        path = replay.application_path(name)
        replay.check(source(path), hashes[path])
        required.add(name)
        todo.extend(re.findall(r"^(?:meta |public )?import +(Sigma[\w.]+)",
                               source(path).read_text(), re.M))
    with tempfile.TemporaryDirectory(prefix="sigma-lapwing-") as temp:
        dest = Path(temp)
        replay.BASE = dest
        replay.APPLICATIONS = [m for m in order if m in required]
        replay.require(set(replay.APPLICATIONS) == required, "unknown dependency")
        print("Checking", len(required), "applications including 28 new axiom reports", flush=True)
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
