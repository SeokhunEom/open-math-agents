"""Rebuild and independently replay the three-minimum theorem with a prebuilt Mathlib."""
from pathlib import Path
import argparse
import hashlib
import os
import shutil
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
MODULE = "SigmaThreeMinAll"
PINS = {
    "4.33.1": "0df444a360eaa60ab8c11dca51a86af692955474",
    "4.34.1": "d13f23b723b8a846827a245b89c10fc7d3f11612",
}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def call(args, cwd, env):
    proc = sp.run(args, cwd=cwd, env=env, stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    require(proc.returncode == 0, proc.stdout)
    return proc.stdout


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bin", type=Path, required=True, help="Lean toolchain bin directory")
    p.add_argument("--mathlib", type=Path, required=True, help="prebuilt Mathlib checkout")
    p.add_argument("--export", type=Path, help="also write the exact OMA step source to a new file")
    p.add_argument("--packages", type=Path, help="dependencies if Mathlib is a Lake package")
    a = p.parse_args()
    tools = a.bin.resolve()
    root = a.mathlib.resolve()
    packages = a.packages.resolve() if a.packages else root / ".lake/packages"
    libs = [root / ".lake/build/lib/lean"]
    libs += [d / ".lake/build/lib/lean" for d in packages.iterdir() if d.is_dir() and d != root]
    env = dict(os.environ, PATH=str(tools)+os.pathsep+os.environ["PATH"],
               LEAN_NUM_THREADS="3", LEAN_SYSROOT=str(tools.parent))
    version = call([tools/"lean", "--version"], root, env).strip()
    key = next((v for v in PINS if "version "+v+"," in version), None)
    require(key is not None, version)
    commit = call(["git", "rev-parse", "HEAD"], root, env).strip()
    require(commit == PINS[key], commit)
    print("Lean", key, "Mathlib", commit)
    file = MODULE + ".lean"
    data = (HERE/file).read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    require(digest == "f2aa37cf104c19807a3ca2b5a79aa4b81725d45a74391f49ff5b96d45e581416", digest)
    print(file, digest)
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        shutil.copyfile(HERE/file, work/file)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [work]+libs))
        msg = call([tools/"lean", "-j2", "-DwarningAsError=true", "-DautoImplicit=false",
                    "-DrelaxedAutoImplicit=false", "-o", MODULE+".olean", file], work, env)
        require(msg.strip() == (HERE/"axioms.txt").read_text().strip(), msg)
        lines = msg.strip().splitlines()
        require(len(lines) == 57 and all(l.endswith((
            " depends on axioms: [propext, Classical.choice, Quot.sound]",
            " depends on axioms: [propext, Quot.sound]",
            " depends on axioms: [propext]")) for l in lines), msg)
        print("Axiom reports checked:", len(lines))
        replay = call([tools/"leanchecker", "--verbose", MODULE], work, env)
        require(replay.strip() == "replaying "+MODULE, replay)
        print("Kernel replay OK:", MODULE)
    if a.export:
        import re
        src = data.decode().replace("import Mathlib",
            "import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R3\n\n"
            "/-! Subpolynomial ambiguity for three consecutive minima of quintic prime chains. -/")
        src = re.sub(r"^#print axioms .*\n", "", src, flags=re.MULTILINE)
        src = re.sub(r"\n{3,}", "\n\n", src).strip().replace("/-! ", "/- ")
        src = src.replace("/- Subpolynomial ambiguity", "/-! Subpolynomial ambiguity")
        src += ("\n\ntheorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R3.H2 := by\n"
                "  exact SigmaThreeMin.list_bound\n")
        digest = hashlib.sha256(src.encode()).hexdigest()
        require(digest == "b2cc0fe358c6c4f6f7760b9cddf34b18b51aa21bb49a7ab08dfab069ab9c8d16", digest)
        with a.export.open("xb") as out:
            out.write(src.encode())
        print("Catalog source exported:", digest)


if __name__ == "__main__":
    main()
