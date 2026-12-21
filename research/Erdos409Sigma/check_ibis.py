"""Check the exponent restriction and its generated proofs."""
import json
from pathlib import Path
import re
import shutil
import tempfile

import replay
from sandpiper import generate as sandpiper
from ibis import generate


def main():
    here = Path(__file__).resolve().parent
    expected = json.loads((here / "starling.json").read_text())
    expected.update(json.loads((here / "dunlin.json").read_text()))
    expected.update(json.loads((here / "curlew.json").read_text()))
    core = json.loads((here / "sandpiper.json").read_text())
    tree = json.loads((here / "ibis.json").read_text())
    with tempfile.TemporaryDirectory(prefix="ibis-proofs-") as scratch:
        prime = [n for n in sandpiper(Path(scratch)) if n.startswith("SigmaSandpiperP")]
        for name in ["SigmaSandpiperCheckAll", "SigmaSandpiperAll", *prime]:
            expected[name] = core[name]
        compiled = generate(Path(scratch))
        order = ["SigmaIbisFinite", "SigmaIbisTable", "SigmaIbisAll", *compiled,
                 "SigmaIbisBalanced", "SigmaIbisOrbit", "SigmaIbisDirect"]
        replay.require(set(order) == set(tree), "incomplete certificate manifest")
        expected.update((name, tree[name]) for name in order)
        run(here, Path(scratch), expected, {name + ".lean" for name in [*prime, *compiled]})


def run(here, base, expected, generated):
    hashes = json.loads((here / "applications.json").read_text())
    for module, record in expected.items():
        hashes[replay.application_path(module)] = record["sha256"]

    def source(path):
        return (base if path in generated else here) / path

    order = list(replay.APPLICATIONS)
    order.extend(expected)
    required = set()
    todo = ["SigmaIbisDirect", "SigmaIbisBalanced"]
    while todo:
        name = todo.pop()
        if name in required:
            continue
        path = replay.application_path(name)
        replay.check(source(path), hashes[path])
        required.add(name)
        todo.extend(re.findall(r"^(?:meta |public )?import +(Sigma[\w.]+)",
                               source(path).read_text(), re.M))
    with tempfile.TemporaryDirectory(prefix="sigma-ibis-") as temp:
        dest = Path(temp)
        replay.BASE = dest
        replay.APPLICATIONS = [m for m in order if m in required]
        replay.require(set(replay.APPLICATIONS) == required, "unknown dependency")
        print("Checking", len(required), "applications with",
              sum(len(expected[n]["axioms"].splitlines()) for n in required if n.startswith("SigmaIbis")),
              "axiom reports on the Ibis files", flush=True)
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
