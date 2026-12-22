"""Check the degree and multiplicity obstruction for two squared primes in the sigma iteration."""
import argparse
import concurrent.futures as cf
import functools
import hashlib
import os
import re
from pathlib import Path
import shutil
import subprocess as sp
import tempfile
import threading

REPORT_LOCK = threading.Lock()

BASE = Path(__file__).resolve().parent


def run(cmd, cwd=BASE, env=None):
    p = sp.run([str(x) for x in cmd], cwd=cwd, env=env,
               stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    if p.returncode:
        raise RuntimeError(f"{cmd} (exit {p.returncode})\n{p.stdout}")
    return p.stdout


def require(b, message):
    if not b:
        raise RuntimeError(message)


def check(f, expected):
    require(hashlib.sha256(f.read_bytes()).hexdigest() == expected,
            f"hash mismatch for {f}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oai-root', type=Path, required=True, help='lean directory in the OpenAI Math checkout, containing OAI/')
    ap.add_argument('--lean', type=Path, help='Path to an actual Lean binary, not a shim')
    ap.add_argument('--mathlib', type=Path, help='path to the Mathlib checkout, required for compilation')
    ap.add_argument('--packages', type=Path,
                    help='defaults to the directory containing mathlib in the project or the packages directory of a standalone mathlib')
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--sources-only', action='store_true')
    a = ap.parse_args()
    require(a.jobs > 0, 'jobs must be positive')
    v = '4.34.1'
    meta = {"lean": {v: "5045d0056413266e57c625dcd7c365b10e377c52"},
            "mathlib": {v: "d13f23b723b8a846827a245b89c10fc7d3f11612"},
            "modules": {}}
    applications = {
        "SigmaSpokeAll.lean": "596d66fce0fc1a079091dee482879901b15739ce103ae88074294a63c6f8147e",
        "SigmaSpokeProof.lean": "db73f5c18cd1aa4751cd8d9b1e13e3e0e03dfebb370e0eeb38e1d344ded890d2",
        "SigmaAxleTools.lean": "c3f0f9213d80609d3263f237b7d0e5205da20841571ac685e96108268178b632",
        "SigmaAxleAll.lean": "1002b2ee649e8dbf5666ac0c5b4f44551b6483ce133c8edd3c6bde49bfa31131",
        "SigmaDipperAll.lean": "d0724905b0b1a05e96aae4d9608806b717e1bbef3e12a502e9eec1fef8aa019f",
        "SigmaTealAll.lean": "1a48843b8acb346d355ef5789aa5352b95af7d34bce28671db8d9087771217e1",
        "SigmaSoraAll.lean": "b82a67f676ebe3657843f982b5a1599a7f7c6596ff441e1493d1ae3f32b7003c",
        "SigmaEiderAll.lean": "d1018c227bae52128967931c1ee47f9b47f43658219c97a8e258bcde15480cb0",
        "SigmaAvocetAll.lean": "b84b6e2b1241e9635783d75636061f1e3c834e93633a2094c804683ed7c74521",
        "SigmaGodwitCurve.lean": "fc42e0003e2e008bdc34873e336d6833a3405fb7188a4a51ce64899f81e95386",
        "SigmaGodwitAll.lean": "1239e8271a3b9fdba21924e5bb87db6fc2839be81b0e737feeae28341fc091ce",
        "SigmaDoveStructure.lean": "a8d99cd791210badbabd309425035110f86b91d63613a4c2234960c5be5d7e31",
        "SigmaDoveFinite.lean": "901b62be06eeb836dbdcadfc7775c93bc6c1b36f879e71cf1310a1c4a9bada5f",
        "SigmaDoveAll.lean": "574d61b11f246651caac996766c867a97a8d167867267082a448e00cb55fcc78",
        "SigmaDoveParam.lean": "65211df1c6a4a8e93cba8952cf5cdf3557377f3e2dfdd413e87515a7fce62e80"
    }
    for f, digest in applications.items():
        check(BASE/f, digest)
    graph = {}
    todo = ["OAI.NumberTheory.ABC.Main", "OAI.NumberTheory.Vojta.Unbounded.RelativeJacobian"]
    paths = {}
    while todo:
        n = todo.pop()
        if n in graph:
            continue
        f = paths[n] = n.replace(".", "/") + ".lean"
        data = (a.oai_root/f).read_bytes()
        meta["modules"][f] = {v: hashlib.sha256(data).hexdigest()}
        graph[n] = re.findall(r"^(?:(?:public|private|meta|all) +)*import\s+(?:all\s+)?(OAI\.[\w.]+)",
                              data.decode("utf-8"), re.M)
        todo.extend(graph[n])
    manifest = "".join(f + " " + h[v] + "\n" for f, h in sorted(meta["modules"].items()))
    require(len(paths) == 916 and hashlib.sha256(manifest.encode()).hexdigest() ==
            "c615eb93376b9e7f5c9358187deb5b39fc5ac6e9b6d5c80c81da77aaca664e4f",
            "different OpenAI Math sources")
    with tempfile.TemporaryDirectory(prefix='sigma-dove-') as name:
        root = Path(name).resolve()
        src = root/'src'
        obj = root/'obj'
        obj.mkdir()
        for f, hashes in meta['modules'].items():
            (src/f).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(a.oai_root/f, src/f)
            check(src/f, hashes[v])
        print(f"Source hashes checked for {len(paths)} modules, Lean {v}", flush=True)
        if a.sources_only:
            return
        require(a.lean and a.mathlib, 'specify --lean and --mathlib for compilation')
        lean = a.lean.resolve()
        version = run([lean, '--version']).strip()
        require(meta['lean'][v] in version, f'unexpected toolchain {version}')
        math = a.mathlib.resolve()
        require(run(['git', 'rev-parse', 'HEAD'], math).strip() == meta['mathlib'][v],
                'wrong Mathlib revision')
        pkg = a.packages or (math.parent if math.parent.name == 'packages' else math/'.lake/packages')
        mlib = math/'.lake/build/lib/lean'
        require((mlib/'Mathlib.olean').exists(), 'build Mathlib or get its cache first')
        libs = [obj, mlib] + [p/'.lake/build/lib/lean' for p in pkg.resolve().iterdir()
                              if p.is_dir() and p.name != 'mathlib']
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)),
                   LEAN_SYSROOT=str(lean.parent.parent), LEAN_NUM_THREADS="3",
                   PATH=str(lean.parent) + os.pathsep + os.environ['PATH'])
        print(version, meta['mathlib'][v], flush=True)
        args = [lean, '-j2', '-DautoImplicit=false', '-DwarningAsError=true']
        deps = {n: {d for d in targets if d in graph} for n, targets in graph.items()}
        users = {n: set() for n in graph}
        for n, targets in deps.items():
            for d in targets:
                users[d].add(n)

        @functools.lru_cache(None)
        def rank(n):
            return 1 + max((rank(u) for u in users[n]), default=0)

        def build(n):
            f = Path(paths[n])
            out = obj/f.with_suffix('.olean')
            out.parent.mkdir(parents=True, exist_ok=True)
            msg = run(args + ['-o', out, f], src, env)
            if msg.strip():
                print(n, msg, flush=True)

        pending, done, active = set(graph), set(), {}
        with cf.ThreadPoolExecutor(max_workers=a.jobs) as pool:
            while pending or active:
                for n in sorted((n for n in pending if deps[n] <= done),
                                key=lambda n: (-rank(n), -len(users[n]), n)):
                    if len(active) == a.jobs:
                        break
                    pending.remove(n)
                    active[pool.submit(build, n)] = n
                require(active, 'cyclic dependency')
                batch, _ = cf.wait(active, return_when=cf.FIRST_COMPLETED)
                for f in batch:
                    f.result()
                    done.add(active.pop(f))
                    if len(done) % 50 == 0 or len(done) == len(graph):
                        print(f"Built {len(done)}/{len(graph)}", flush=True)

        def replay(name, expected):
            lines = run([lean.parent/'leanchecker', '--verbose', name], src, env).splitlines()
            actual = {l[len('replaying '):] for l in lines if l.startswith('replaying ')}
            require(actual == expected, f"replay mismatch for {name}: {actual ^ expected}")
            with REPORT_LOCK:
                print(f"Kernel replay OK: {name}, {len(actual)} module(s)\n", end="", flush=True)

        replay('OAI', set(graph))

        for f, digest in applications.items():
            name = Path(f).stem
            shutil.copyfile(BASE/f, src/f)
            check(src/f, digest)
            output = run(args + ['-DrelaxedAutoImplicit=false', '-o', obj/(name+'.olean'), f], src, env)
            expected = (BASE/'checks'/(name+'.axioms.txt')).read_text()
            require(output.strip() == expected.strip(), f"different axiom report for {name}")
            print(digest, f, len(output.strip().splitlines()), 'axiom reports matched', flush=True)
            replay(name, {name})


if __name__ == "__main__":
    main()
