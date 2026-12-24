"""Compare the selected review proofs to a built baseline using the repo's TCB walker."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, "etc")
import proof_roots

M1 = "Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1."
PAIRS = {"etcd_safe": "probeSafe", "etcd_robust_clientList": "probeClientList",
         "etcd_robust_mixed": "probeMixed"}


def walk(repo, scratch=None):
    cmd = proof_roots.lean_script("etc/tcb-report.lean") + proof_roots.tcb_args()
    if scratch:
        # Count review modules as project code even though they are outside Lake.
        for name in [p.stem for p in scratch.glob("*.lean")] + ["ProbeLink", "ProbeBoot"]:
            cmd.extend(["--local=" + name, "--part=" + name])
        cmd.append("GuardSafe")
        cmd = ["bash", "-c", 'export LEAN_PATH="$1:$PWD/.lake/MemberReview:$LEAN_PATH"; shift; exec "$@"',
               "_", str(scratch), *cmd]
    else:
        cmd.extend([M1 + "Results", M1 + "MaintRobustLinked"])
    data = subprocess.check_output(["lake", "env", *cmd], cwd=repo,
                                   env=dict(os.environ, LEAN_NUM_THREADS="8"))
    rows = [json.loads(line) for line in data.splitlines()]
    axioms = {r["i"]: r for r in rows if r["t"] == "axiom"}
    opaques = {r["i"]: r["name"] for r in rows if r["t"] == "opaque"}
    nodes = {r["i"]: r for r in rows if r["t"] == "dh"}
    graph = {r["name"]: (r["h"], [nodes[i]["name"] for i in r["d"]]) for r in nodes.values()}
    results = {}
    for r in rows:
        if r["t"] == "root":
            if r["sorries"]:
                raise ValueError(r["sorries"])
            results[r["name"]] = ({axioms[i]["name"]: axioms[i] for i in r["axioms"]},
                                  {opaques[i] for i in r["opaques"]})
    return results, graph


def reachable(name, graph):
    seen, todo = set(), [name]
    while todo:
        item = todo.pop()
        if item not in seen:
            seen.add(item)
            todo.extend(graph[item][1])
    return seen


def main(out, base):
    if subprocess.check_output(["git", "write-tree"], cwd=base, text=True).strip() != (
            "005799fd8fb40f4840c1f2e9990ab1b717864ab5"):
        raise ValueError("expected the built 244a2f5791a baseline")
    subprocess.run(["git", "diff", "--quiet"], cwd=base, check=True)
    with ThreadPoolExecutor(2) as pool:
        old = pool.submit(walk, base)
        after, graph = walk(Path.cwd(), out)
        before, original = old.result()
    changes = {n for n in graph.keys() & original.keys() if graph[n][0] != original[n][0]}
    ns = "Perennial.EtcdGrove.etcd_dist."
    for x, y in PAIRS.items():
        a, op = before[ns + x]
        b, oq = after[ns + y]
        print(f"{x} -> {y}: axioms {len(a)} -> {len(b)}, opaques {len(op)} -> {len(oq)}")
        for tag, left, right in [("axiom", set(a), set(b)), ("opaque", op, oq)]:
            print(tag, "removed", sorted(left - right), "added", sorted(right - left))
        shallow = sorted(n for n in a.keys() & b.keys() if a[n]["fp"] != b[n]["fp"])
        deep = sorted(n for n in a.keys() & b.keys() if a[n]["dfp"] != b[n]["dfp"])
        print("statement changes", shallow, "deep changes", len(deep))
        for n in deep:
            print(n, a[n]["dfp"], b[n]["dfp"], *sorted(reachable(n, graph) & changes))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
