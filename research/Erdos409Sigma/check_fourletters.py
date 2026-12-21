"""Verify the four-letter theorem for small denominators in a clean build directory."""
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
    newer = json.loads((root / "fourletters.json").read_text())
    with tempfile.TemporaryDirectory(prefix="sigma-fourletters-") as tmp:
        dirs = [math] + [p for p in sorted(packages.iterdir()) if p.is_dir() and p.name != "mathlib"]
        libs = [tmp] + [str(p / ".lake" / "build" / "lib" / "lean") for p in dirs]
        env = dict(os.environ, LEAN_SYSROOT=str(lean.parent.parent), LEAN_PATH=os.pathsep.join(libs),
                   PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
        for name, count, sha in [
            ("words/SigmaExtensionAll", 70, "b78068414f896758dc4256241ad6533eff9f4be176ac842cf849512186294596"),
            ("SigmaPloverPaper", 11, "a08b50bd65e591fe567802a52ce5039d597cd936eeb90afe530f5fa47991fbdb"),
            ("SigmaOuzelPaper", 45, "f4e88489777b5d4f6bdbc99435454072e31c15ac3f804c78393a2078964f9fb2"),
            ("SigmaAukPaper", 11, "1f3fe4b7e26683db6c90ab5650ab531ee51a1ab253377d990ed6d514ec8f42de"),
            ("SigmaPuffinPaper", 25, "1faa479df4aff051697f4f0a3fd75d8fe4b88b08298cb5200157d13980c2c711"),
            ("SigmaTernPaper", 42, "aa59e7a58752768ec4ef22d04434a245da7f4eb7689ae081c29653c93492df30"),
            ("SigmaGullPaper", 34, "aa96016882aec5a00fbb9d39dc0f6361c751866fae69546387d48952c78cf174"),
            ("SigmaAlphabetRulesPaper", 18, "83aaf74352b13abf88e61dc2a67250a33555f74ff60534086a3178cfa550909b"),
            ("SigmaAlphabetCostsPaper", 39, "7ee3b01482af92c431d80d3536bcfde7572c2511ea5016f9513d47857750652d"),
            ("SigmaAlphabetRunsPaper", 18, "4d1e99f2f3b6b647abea98d35d452016d548c31ff56001d66e738824468ef12e"),
            ("SigmaAlphabetExitPaper", 9, "cb0ae4312d24aab2db2c55419607ff70c1db9453262441e65b2630e8a8fc64d8"),
            ("SigmaSingleReaderPaper", 22, "c0d2fe7f556cd74a32272822d762abf89a06b06f84f85e8998f1d8c7bbeab3a6"),
            ("SigmaAlphabetPhasePaper", 17, "2bc715eba168d599fe953fd560c2ce034093ae1b076433333469f22386f871f9"),
        ]:
            src = root / (name + ".lean")
            digest = hashlib.sha256(src.read_bytes()).hexdigest()
            if digest != sha:
                raise ValueError("Unexpected source digest for " + name)
            print(src.name, digest, flush=True)
            cmd = [lean, "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                   "-DwarningAsError=true", "-o", Path(tmp) / src.with_suffix(".olean").name, src.name]
            built = subprocess.run(cmd, text=True, cwd=src.parent, env=env,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if built.returncode:
                print(built.stdout, flush=True)
                built.check_returncode()
            check_output = built.stdout
            expected = newer[name]["axioms"] if name in newer else (root / "words" / "axioms.txt").read_text()
            if check_output.strip() != expected.strip() or len(check_output.splitlines()) != count:
                raise ValueError("Unexpected axioms or compiler output\n" + check_output)
            print(f"{count} axiom checks matched", flush=True)
            subprocess.run([lean.with_name("leanchecker"), "--verbose", src.stem],
                           env=env, cwd=tmp, check=True)
        print("kernel replay succeeded", flush=True)


if __name__ == "__main__":
    check()
