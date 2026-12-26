"""Rebuild the OAI dependency graph and check the uniform time bound for chains."""

import json
from pathlib import Path
import shutil
import tempfile

import replay


DIGESTS = {
    "SigmaParulaAll": "c43f4ada14610c9ff45722f1a3a9817e6386efd22b60c52f9eb1e24bebeb15b9",
    "SigmaLinnetAll": "a78ee7bd1ddaf9bafc5d8301f1ee655121b455947a19881af14da492496e7b8f",
}


def main():
    here = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="sigma-linnet-") as tmp:
        root = Path(tmp)
        (root / "checks").mkdir()
        for name in ["graph.json", "sources.json"]:
            shutil.copyfile(here / name, root / name)
        hashes = {}
        for name, digest in DIGESTS.items():
            path = replay.application_path(name)
            report = Path("checks") / (name + ".axioms.txt")
            replay.check(here / path, digest)
            shutil.copyfile(here / path, root / path)
            shutil.copyfile(here / report, root / report)
            hashes[path] = digest
        (root / "applications.json").write_text(json.dumps(hashes))
        replay.BASE = root
        replay.APPLICATIONS = list(DIGESTS)
        replay.main()


if __name__ == "__main__":
    main()
