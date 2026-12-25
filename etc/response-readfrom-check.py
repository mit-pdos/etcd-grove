#!/usr/bin/env python3
"""No statement says what `(*http.response).ReadFrom` does, by itself or through a function that calls it; nor what
`EnableFullDuplex`, `Hijack` and the read-deadline methods of `*http.response` do.

The axiom on net/http's `(*Server).Serve` (`ServerServe_implOk`) is claimed of any listener that meets `lisServe`
(`Proof/net/ListenerOk.lean`). Three things a handler could do are outside what that contract covers:

* `(*response).ReadFrom` can send a body without its header (`connOptOk`'s limit; `examples/stdlib/servelis/readfrom_test.go`);
* in full-duplex mode the connection is read on after a failed read of a body's trailer (the contract's header);
* `(*response).SetReadDeadline` sets the connection's read deadline, which the contract leaves to the server alone.

The axiom is sound because no proof can run those methods: they have no table entry, and nothing is claimed of a function that
calls them. This check fails when that may have changed. It walks elaborated constants (`etc/ReadFromCheck.lean`, whose header says
how), in the environments of the root modules (`etc/proof_roots.py`'s groups, as `etc/pin-check.py`), so the spelling of a name does
not matter. A finding is one of:

1. **entry**: a table entry (`MethodUnfold`, `FuncUnfold`), anywhere in an environment (a class field, an instance, a premise), of
   `*http.response`'s `ReadFrom`, `EnableFullDuplex`, `SetReadDeadline`, `SetDeadline`, `Hijack`; of `NewResponseController` and any method
   of `*http.ResponseController`; of `(*bufio.Writer).ReadFrom`, `(*os.File).WriteTo`; of a function of net/http that copies to its response
   writer (`ServeContent`, `ServeFile`, `ServeFileFS`, `FileServer`, `FileServerFS`, `serveContent`, `serveFile`, `(*fileHandler).ServeHTTP`);
   of any method of `httputil.ReverseProxy`; or of a name or type the walk cannot tell;
2. **claim**: an axiom, an `opaque`, a class's field or a declaration containing a `sorry`, whose statement, the definitions, inductive
   types and theorems' statements it reaches unfolded, speaks of one of those, or of `io.Copy`, `io.CopyN`, `io.CopyBuffer`,
   `io.copyBuffer`, `(*bufio.Reader).WriteTo`, `(*io.multiReader).WriteTo`, `(*net.TCPConn).WriteTo`, `os.genericWriteTo`,
   `(*http.Response).Write`, `(*http.Request).Write`; or of a method `*http.response` has, `WriteTo` or an unknown one, on a receiver
   whose type is unknown or an interface; or of a function whose name is unknown. The table entries of `io.Copy` and its like are no
   findings: they are Go's bodies, and end in the entry of `ReadFrom` that is missing.

**Premises.** What a statement only asks of its user is no claim: the connection contract (`connOptOk`, `rdlMethodOk`) speaks of the
`ReadFrom` and `SetReadDeadline` of a connection of any type, and whoever uses `ServerServe_implOk` must prove it. By polarity: the left
side of an odd number of `→`, `-∗`, `⊢`, `¬`; where the walk cannot tell the polarity it says claimed. `-v` lists the premises.

**Class arguments** of an axiom are not walked (they are the table): every class of the environment is judged itself, by 1 and 2.

`ALLOW` lists the findings accepted, each by its declaration, its key and the definition that holds it, with why. One that matches
nothing fails.

**Not covered:**

* a module no root module imports (nothing rests on it), and Lean's, Batteries' and Iris's own modules;
* an axiom on another function whose Go body reaches `ReadFrom` without the statement saying so, for example one that takes any
  `io.Writer` and copies to it: the list above is by hand, from go1.27.3;
* what an `opaque` predicate means: its arguments are walked, its docstring is not;
* a premise of a theorem (`theorem T (h : io.Copy.spec)`): it is in the statement of the result, for its reader; a class premise is caught;
* a negated claim (`¬ …`), which says only that a specification fails;
* a `sorry` that no root depends on (`.lake/tcb.json` names those that count; `etc/tcb-report.py --check` refuses each new one).

If it fails: revisit the contract, then change this check. Reads the build, and `.lake/tcb.json` (after `etc/tcb-report.py`): every
axiom and `sorry` listed there must have been walked. Never builds.

usage: etc/response-readfrom-check.py [--selftest] [-v] [--json TCB.json] [--raw OUT.jsonl] [--reuse-raw OUT.jsonl]

`--selftest`: only the self-tests, `etc/readfrom-tests/ReadFromTests.lean`: each `caught_*` declaration must have the finding `CAUGHT`
names, each `pass_*` and `limit_*` none. Without it, the tree is checked, then the self-tests.
"""
import argparse, collections, json, os, resource, subprocess, sys, tempfile, time

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, "etc"))
import proof_roots  # noqa: E402

PROG = "response-readfrom-check"
SCRIPT = "etc/ReadFromCheck.lean"
TESTS = "etc/readfrom-tests/ReadFromTests.lean"
P, G = "Perennial.", "Perennial.EtcdGrove."

STEP = "the machine's step rules (`go.Semantics`): `FuncResolve`/`MethodResolve` step to the table's entry, whatever it is"
HIJACK = ("the part `Net/`'s net/http, translated with its bodies: `hijackOk` is proved there from `(*response).Hijack`'s, and `ServerServe_implOk` "
          "is not in that environment")
FORWARD = ("the contract `connPromoted`, in the premise: a wrapper's method forwards to the `*net.TCPConn`'s, so whoever proves the contract is given "
           "a run of that method to forward to, and the user of the axiom gets nothing")
# the findings accepted: (`entry` | `claim`, the declaration, the key, the definition that holds it, or for an entry its module): why
ALLOW = {
    ("entry", P + "os.File.TypeAssumptions", "method *os.File.WriteTo", "Code.os"):
        "Go's body: it asserts `syscall.Conn`, which `*http.response` has not, then `genericWriteTo` calls `io.Copy`, which ends in the entry of "
        "`(*response).ReadFrom` that is missing",
    ("entry", P + "net.http.response.TypeAssumptions", "method *net/http.response.Hijack", "Net.Code.net.http.chunk2"): HIJACK,
    ("claim", P + "github_com.despreston.go_craq.RpcHttpServe", "method *net/http.response.Hijack", P + "net.http.hijackOk"): HIJACK,
    ("claim", P + "github_com.imdea_software.swiftpaxos.RpcHttpHyp", "method *net/http.response.Hijack", P + "net.http.hijackOk"): HIJACK,
    ("claim", P + "github_com.imdea_software.swiftpaxos_epaxos.RpcHttpHyp", "method *net/http.response.Hijack", P + "net.http.hijackOk"): HIJACK,
    ("claim", P + "go.CoreSemantics", "func ?", "-"): STEP,
    ("claim", P + "go.CoreSemantics", "method ?.?", "-"): STEP,
    ("claim", P + "go.InterfaceSemantics", "method ?.?", "-"): STEP + " (a method of an interface value is its dynamic type's)",
    ("claim", P + "github_com.imdea_software.swiftpaxos.KitLike", "func ?", P + "net.rpc.kitFn"):
        "`kitFn n` is the function `<the kit's package>.n`, the package a class's field: never one of net/http or io; the field is an equation "
        "between codecs, proved by `rfl`",
    ("claim", G + "http.ServerServe_implOk", "method *net.TCPConn.WriteTo", G + "connPromoted"): FORWARD,
    ("claim", G + "grpc.Server.Serve.wp_proof", "method *net.TCPConn.WriteTo", G + "connPromoted"): FORWARD,
    ("claim", P + "raxos.hyp.GrpcSpecs", "method *net.TCPConn.WriteTo", G + "connPromoted"): FORWARD + " (grpc's `Serve`, as a class's field)",
}

# the self-tests: each declaration and the key of the finding it must have
CAUGHT = {
    "caught_entry_ReadFrom": "method *net/http.response.ReadFrom",
    "caught_entry_EnableFullDuplex": "method *net/http.response.EnableFullDuplex",
    "caught_entry_SetReadDeadline": "method *net/http.response.SetReadDeadline",
    "caught_entry_SetDeadline": "method *net/http.response.SetDeadline",
    "caught_entry_Hijack": "method *net/http.response.Hijack",
    "caught_entry_bufioWriter": "method *bufio.Writer.ReadFrom",
    "caught_entry_controller": "method *net/http.ResponseController.EnableFullDuplex",
    "caught_entry_proxy": "method *net/http/httputil.ReverseProxy.ServeHTTP",
    "caught_entry_ServeContent": "func net/http.ServeContent",
    "caught_entry_ServeFile": "func net/http.ServeFile",
    "caught_entry_ServeFileFS": "func net/http.ServeFileFS",
    "caught_entry_FileServer": "func net/http.FileServer",
    "caught_entry_FileServerFS": "func net/http.FileServerFS",
    "caught_entry_NewResponseController": "func net/http.NewResponseController",
    "caught_entry_axiom_instance": "method *net/http.response.ReadFrom",
    "caught_entry_through_defs": "method *net/http.response.ReadFrom",
    "caught_entry_structure": "method *net/http.response.ReadFrom",
    "caught_entry_every_method": "method *net/http.response.?",
    "caught_entry_every_type": "method ?.ReadFrom",
    "caught_entry_premise": "method *net/http.response.ReadFrom",
    "caught_bufioWriter_ReadFrom": "method *bufio.Writer.ReadFrom",
    "caught_controller": "method *net/http.ResponseController.EnableFullDuplex",
    "caught_response_ReadFrom": "method *net/http.response.ReadFrom",
    "caught_response_SetReadDeadline": "method *net/http.response.SetReadDeadline",
    "caught_response_Hijack": "method *net/http.response.Hijack",
    "caught_open_in": "func io.Copy",
    "caught_open_cmd": "func io.Copy",
    "caught_open_http": "func net/http.ServeContent",
    "caught_type_alias": "method *net/http.response.ReadFrom",
    "caught_name_def": "method *net/http.response.ReadFrom",
    "caught_any_method": "method *net/http.response.?",
    "caught_any_type": "method ?.ReadFrom",
    "caught_class_field": "func io.Copy",
    "caught_opaque": "func io.Copy",
    "caught_sorry_theorem": "func io.Copy",
    "caught_sorry_instance": "func io.Copy",
    "caught_sorry_inside": "func io.Copy",
    "caught_theorem_used": "func io.Copy",
    "caught_french_quotes": "func io.Copy",
    "caught_impl": "body io.Copy",
    "caught_CopyN": "func io.CopyN",
    "caught_CopyBuffer": "func io.CopyBuffer",
    "caught_File_WriteTo": "method *os.File.WriteTo",
    "caught_inductive": "func io.Copy",
    "caught_structure": "func io.Copy",
    "caught_two_defs": "func io.Copy",
    "caught_attribute": "func io.Copy",
    "caught_bufioReader_WriteTo": "method *bufio.Reader.WriteTo",
    "caught_proxy": "method *net/http/httputil.ReverseProxy.ServeHTTP",
    "caught_body_named": "func io.Copy",
    "caught_record_field": "func io.Copy",
    "caught_record_name": "method *net/http.response.ReadFrom",
    "caught_if_name": "method *net/http.response.ReadFrom",
    "caught_listed_name": "method *net/http.response.ReadFrom",
    "caught_equation": "func io.Copy",
    "caught_double_premise": "func io.Copy",
    "caught_function_table": "func ?",
    "caught_data": "func io.Copy",
    "caught_post": "func io.Copy",
    "caught_contract_claimed": "method ?.SetReadDeadline",
    "caught_contract_forwards": "method *net.TCPConn.WriteTo",
}
# the self-tests that are not caught, and why
LIMITS = {
    "limit_opaque_predicate": "an axiom that an `opaque` predicate holds: nothing in Lean says what it means",
    "limit_theorem_premise": "a premise of a theorem, which its reader sees",
    "limit_negation": "a negated claim says only that a specification fails",
    "limit_other_function": "an axiom on a function that is not listed: only its Go body says what it calls",
}


def lean_env():
    return dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + os.pathsep + os.environ.get("PATH", ""))


def big_stack():
    """The walk recurses on terms: all the stack there is."""
    hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
    resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))


def lean(argv):
    r = subprocess.run(proof_roots.lake("env", *proof_roots.lean_script(SCRIPT), *argv), cwd=ROOT, env=lean_env(),
                       capture_output=True, text=True, check=False, preexec_fn=big_stack)
    if r.returncode != 0:
        sys.stderr.write(r.stdout[-3000:] + r.stderr[-3000:])
        sys.exit(f"{PROG}: {SCRIPT} exited {r.returncode}")
    objs = [json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")]
    if not any(o["t"] == "done" for o in objs):
        sys.exit(f"{PROG}: {SCRIPT} did not finish")
    return objs


def findings(objs):
    """The findings (as `ALLOW`'s keys) and the premises, each with its modules."""
    finds, prem = collections.defaultdict(set), collections.defaultdict(set)
    for o in objs:
        if o["t"] == "entry":
            finds["entry", o["decl"], o["key"], o["module"]].add("a table entry")
        elif o["t"] == "claim":
            for f in o["finds"]:
                (finds if f["pol"] == "claim" else prem)["claim", o["name"], f["key"], f["via"]].add(f"{o['kind']}, {o['module']}")
    return finds, prem


def selftest():
    objs = lean([f"--test={TESTS}"])
    got = collections.defaultdict(set)
    for _, decl, key, _ in findings(objs)[0]:
        got[decl.removeprefix(P + "Probe.")].add(key)
    names = {n.removeprefix(P + "Probe.") for o in objs if o["t"] == "done" for n in o["probes"]}
    errs = [f"self-test: not caught: {n}: {k!r} not in {sorted(got[n])}" for n, k in CAUGHT.items() if k not in got[n]]
    errs += [f"self-test: wrongly caught: {n}: {sorted(ks)}" for n, ks in got.items() if ks and n not in CAUGHT]
    errs += [f"self-test: a stated limit is caught now: {n}: move it to CAUGHT" for n in LIMITS if got[n]]
    want = set(CAUGHT) | set(LIMITS) | {n for n in names if n.startswith("pass_")}
    errs += [f"self-test: {n} is in {TESTS} or in this script's tables, not in both" for n in sorted(names ^ want)]
    errs += [f"self-test: the walk of {o['name']} was cut short" for o in objs if o["t"] == "trunc"]
    return errs, len(names)


def tcb_names(path):
    """The axioms and the `sorry`s of `.lake/tcb.json`."""
    out = {"axiom": set(), "sorry": set()}
    with open(path, encoding="utf-8") as f:
        for line in f:
            if line.startswith(('{"t":"axiom"', '{"t":"sorry"')):
                o = json.loads(line)
                out[o["t"]].add(o["name"])
    return out["axiom"], out["sorry"]


def check_tree(a):
    axioms, sorries = tcb_names(a.json)
    if a.reuse_raw:
        with open(a.reuse_raw, encoding="utf-8") as f:
            runs = [[json.loads(l) for l in f if l.strip()]]
    else:
        proof_roots.check_built_once(PROG, lean_env())
        with tempfile.NamedTemporaryFile("w", suffix=".txt", dir=os.environ.get("TMPDIR")) as nf:
            nf.write("".join(n + "\n" for n in sorted(sorries)))
            nf.flush()
            runs = proof_roots.run_groups(lambda mods: lean([f"--names={nf.name}", *mods]), proof_roots.lean_runs(),
                                          default_jobs=proof_roots._tcb_default_jobs())
        if a.raw:
            with open(a.raw, "w", encoding="utf-8") as f:
                f.writelines(json.dumps(o) + "\n" for objs in runs for o in objs)
    objs = [o for r in runs for o in r]
    finds, prem = findings(objs)
    done = [o for o in objs if o["t"] == "done"]
    errs = [f"{k}: {d}: {key} (in {via}; {', '.join(sorted(m))})" for (k, d, key, via), m in sorted(finds.items())
            if (k, d, key, via) not in ALLOW]
    errs += [f"an entry of ALLOW matches nothing: {k}" for k in ALLOW if k not in finds]
    errs += [f"the walk of {o['name']} was cut short" for o in objs if o["t"] == "trunc"]
    errs += [f"the walk knows a constant that is gone: {n}" for n in sorted({n for o in done if len(o["axioms"]) > 100 for n in o["absent"]})]
    walked = {n for o in done for n in o["axioms"]}
    errs += [f"an axiom of {os.path.relpath(a.json)} was not walked: {n}" for n in sorted(axioms - walked - {"sorryAx"} - LEAN_AXIOMS)]
    named = {n for o in done for n in o["named"]}
    errs += [f"a `sorry` of {os.path.relpath(a.json)} was not walked: {n}" for n in sorted(sorries - named)]
    if a.v:
        for k in sorted(finds):
            if k in ALLOW:
                print(f"  allowed: {' | '.join(k)}\n    {ALLOW[k]}")
        for (_, d, key, via), m in sorted(prem.items()):
            print(f"  premise: {d} | {key} | {via}")
    n = collections.Counter()
    for o in done:
        n.update(o["counts"])
        n["entries"] += o["entryTypes"]
    stats = (f"{len(done)} environments, {len(walked)} axioms, {n['class']} classes, {n['opaque']} opaques and {n['entries']} types with a table entry "
             f"walked, with repeats across environments; {len(ALLOW)} allowed, {len(prem)} premises")
    return errs, stats


LEAN_AXIOMS = {"propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool", "Lean.trustCompiler", "Lean.ofReduceNat"}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--json", default=os.path.join(ROOT, ".lake", "tcb.json"))
    ap.add_argument("--raw")
    ap.add_argument("--reuse-raw")
    ap.add_argument("--selftest", "--self-test", action="store_true")
    ap.add_argument("-v", action="store_true")
    a = ap.parse_args()
    t0 = time.monotonic()
    stats = "self-tests only"
    errs = []
    if not a.selftest:
        if not os.path.exists(a.json):
            sys.exit(f"{PROG}: no {os.path.relpath(a.json)}: run etc/tcb-report.py first")
        errs, stats = check_tree(a)
    e, ntests = selftest()
    errs += e
    for e in errs:
        print(f"{PROG}: {e}")
    print(f"{PROG}: {'FAILED (%d)' % len(errs) if errs else 'ok'} ({stats}; {ntests} self-tests, {len(LIMITS)} of them stated limits; "
          f"{time.monotonic() - t0:.0f}s)")
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main())
