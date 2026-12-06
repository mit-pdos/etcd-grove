#!/usr/bin/env python3
"""Tests of etc/lean_cache.py's key on a synthetic build (no Lean, under a second): the import
closure is read off the `.ilean`s, so a change to a module a root imports only indirectly changes
the key, even when every `.trace` is one Lake restored from its artifact cache (`{"synthetic":
true}`, no imports: the key covered the roots only until 2026-12-06), and nothing changed keeps
it. Run by etc/gates.sh."""
import json
import os
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lean_cache  # noqa: E402

fails = []


def check(cond, what):
    print(("ok   " if cond else "FAIL ") + what)
    if not cond:
        fails.append(what)


with tempfile.TemporaryDirectory() as tmp:
    lib = os.path.join(tmp, "lib")

    def write(mod, ext, data):
        p = os.path.join(lib, *mod.split(".")) + ext
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "wb") as f:
            f.write(data if isinstance(data, bytes) else data.encode())

    def module(mod, imports, body="v1"):
        write(mod, ".olean", f"olean {mod} {body}")
        write(mod, ".olean.private", f"private {mod} {body}")
        # the references come before the key in a real `.ilean`, one named like it included
        write(mod, ".ilean", json.dumps({"decls": {"directImports": [1]}, "directImports":
                                         [[i, True, False, False] for i in imports], "module": mod}))
        write(mod, ".trace", json.dumps({"synthetic": True, "inputs": []}))

    module("Root", ["Mid", "Init.Core"])
    module("Mid", ["Leaf"])
    module("Leaf", [])
    module("Other", [])

    ctx = lean_cache.KeyContext.__new__(lean_cache.KeyContext)  # no `lake env`: the parts key() reads
    ctx.hasher = lean_cache.Hasher(os.path.join(tmp, "hashes.json"))
    ctx.lean_path, ctx.core_lib = [lib], os.path.join(tmp, "core")
    write("Init.Core", ".olean", "core")
    os.makedirs(os.path.join(ctx.core_lib, "Init"))
    os.rename(os.path.join(lib, "Init", "Core.olean"), os.path.join(ctx.core_lib, "Init", "Core.olean"))
    ctx.common, ctx.ilean_memo, ctx.locate_memo = {"version": "test"}, {}, {}

    def key():
        c = lean_cache.KeyContext.__new__(lean_cache.KeyContext)
        c.__dict__.update(ctx.__dict__, ilean_memo={}, locate_memo={})
        # (the files are rewritten within the same second: the memo, by stat, never holds them)
        return c.key(["--x", "Root"], ["Root"])

    k0, n0 = key()
    check(n0 == 3, f"the closure is Root, Mid, Leaf (got {n0})")
    check(key()[0] == k0, "nothing changed: the same key")
    module("Leaf", [], body="v2")
    check(key()[0] != k0, "an indirect import's content changed: a new key")
    module("Leaf", [], body="v1")
    check(key()[0] == k0, "changed back: the first key again")
    write("Leaf", ".olean.private", "private Leaf v3")
    check(key()[0] != k0, "only an indirect import's .olean.private (its proofs) changed: a new key")
    write("Leaf", ".olean.private", "private Leaf v1")
    module("Other", [], body="v2")
    check(key()[0] == k0, "a module outside the closure changed: the same key")
    module("Mid", ["Leaf", "Other"])
    k1, n1 = key()
    check(n1 == 4 and k1 != k0, "a new import: in the closure and the key")
    os.remove(os.path.join(lib, "Leaf.ilean"))
    try:
        key()
        check(False, "a module without .ilean refuses the cache")
    except lean_cache.NoCache:
        check(True, "a module without .ilean refuses the cache")

sys.exit(1 if fails else 0)
