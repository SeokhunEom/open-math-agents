"""Check the parametric support obstruction assuming SigmaSora.Escape, with Mathlib alone."""
import argparse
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
    subprocess.run([lean, "--version"], check=True)
    print("Mathlib", subprocess.check_output(["git", "-C", math, "rev-parse", "HEAD"],
                                           text=True).strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="sigma-dove-core-") as tmp:
        dirs = [math] + [p for p in sorted(packages.iterdir()) if p.is_dir() and p.name != "mathlib"]
        libs = [tmp] + [str(p / ".lake" / "build" / "lib" / "lean") for p in dirs]
        env = dict(os.environ, LEAN_SYSROOT=str(lean.parent.parent), LEAN_PATH=os.pathsep.join(libs),
                   PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
        modules = [
            ("SigmaDipperAll", "d0724905b0b1a05e96aae4d9608806b717e1bbef3e12a502e9eec1fef8aa019f", 36),
            ("SigmaTealAll", "1a48843b8acb346d355ef5789aa5352b95af7d34bce28671db8d9087771217e1", 56),
            ("SigmaSoraAll", "b82a67f676ebe3657843f982b5a1599a7f7c6596ff441e1493d1ae3f32b7003c", 20),
            ("SigmaAvocetAll", "b84b6e2b1241e9635783d75636061f1e3c834e93633a2094c804683ed7c74521", 86),
            ("SigmaGodwitCurve", "fc42e0003e2e008bdc34873e336d6833a3405fb7188a4a51ce64899f81e95386", 154),
            ("SigmaGodwitAll", "1239e8271a3b9fdba21924e5bb87db6fc2839be81b0e737feeae28341fc091ce", 30),
            ("SigmaDoveStructure", "a8d99cd791210badbabd309425035110f86b91d63613a4c2234960c5be5d7e31", 108),
            ("SigmaDoveFinite", "901b62be06eeb836dbdcadfc7775c93bc6c1b36f879e71cf1310a1c4a9bada5f", 61),
            ("SigmaDoveAll", "574d61b11f246651caac996766c867a97a8d167867267082a448e00cb55fcc78", 32),
        ]
        for name, expected_hash, count in modules:
            src = root / (name + ".lean")
            digest = hashlib.sha256(src.read_bytes()).hexdigest()
            if digest != expected_hash:
                raise ValueError("Source digest mismatch for " + name)
            print(src.name, digest, flush=True)
            cmd = [lean, "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                   "-DwarningAsError=true", "-o", Path(tmp) / src.with_suffix(".olean").name, src.name]
            run = subprocess.run(cmd, text=True, cwd=root, env=env, stdout=subprocess.PIPE)
            check_output = run.stdout
            if run.returncode:
                print(check_output, flush=True)
                run.check_returncode()
            expected = (root / "checks" / (name + ".axioms.txt")).read_text()
            if check_output.strip() != expected.strip() or len(check_output.splitlines()) != count:
                raise ValueError("Unexpected axioms or compiler output\n" + check_output)
            print(f"{count} axiom checks matched", flush=True)
            subprocess.run([lean.with_name("leanchecker"), "--verbose", src.stem],
                           env=env, cwd=tmp, check=True)
        print("kernel replay succeeded", flush=True)


if __name__ == "__main__":
    check()
