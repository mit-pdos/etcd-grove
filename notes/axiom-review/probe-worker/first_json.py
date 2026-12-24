"""Audit the first JSON initializer call using gen-init's translated execution order."""
import runpy
import sys

sys.path.insert(0, "etc")
init = runpy.run_path("etc/gen-init.py")
packages = init["inv"]
target = "encoding.json"
examples = "github_com.mit_pdos.etcd_grove.examples."
api = "go_etcd_io.etcd.server.v3.etcdserver.api."


def first_path(root):
    path = [root]
    while path[-1] != target:
        p = path[-1]
        imports = [q for kind, q in init["exec_order"](p) if kind == "import"]
        # Check coverage before using absence from earlier import closures.
        assert sorted(imports) == sorted(packages[p]["imports"]), p
        child = next(q for q in imports if target in init["closure"](q))
        assert child not in path, path
        print(f"{p} import {imports.index(child) + 1}/{len(imports)} -> {child}")
        path.append(child)
    return path


tail = [examples + "lib.etcdstart", api + "v3rpc", api + "membership", target]
for name, prefix in [
    ("etcd.dist.server", []),
    ("etcd.all", ["etcd.restartN"]),
    ("k8s.all", ["lib.cluster3"]),
]:
    root = examples + name
    actual = first_path(root)
    assert actual == [root] + [examples + p for p in prefix] + tail, actual
