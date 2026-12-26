#!/usr/bin/env python3
"""No claim about an HTTP client that follows redirects without a check of its target.

The axiom `grpcCliPI_first` (`Proof/google_golang_org/grpc/InvGrpcDialOk.lean`) says that whatever is written to a gRPC address starts with
gRPC's client preface. `http.reqAt` says that a request has no query. Both are true because no client of the model follows a redirect: a followed
`Location` can name a gRPC address, where the client would write `GET /...`, and it can carry a query. Go's `http.Client` follows ten by default (a nil
`CheckRedirect`). So a specification or a model of it must check the target, and today's do it by having none: `redirLastOk cr`, a `CheckRedirect` that
answers `http.ErrUseLastResponse`. This check fails when one appears without that. (Asked by coordinator-E, #102 8088818225.)

It reads elaborated constants (`etc/RedirectCheck.lean`), in the environments of the root modules (`etc/proof_roots.py`'s groups), as
`etc/stdlog-check.py` does. A constant is a finding if its type, or its value unless it is a theorem, mentions:

* **a sending method of `*http.Client`** (`Do`, `Get`, `Head`, `Post`, `PostForm`, `do`), as the method or as its body (`Client.Do.impl`), **and has not
  the check**: a `clientAt c rt tmo cr`, and with each one it has, `redirLastOk cr` of the same `cr`. A definition that takes the body as an argument
  (`ClientGet_implSpecP Client.Get.impl ..`) is unfolded first;
* **a name of `etc/redirect-names.txt`**: `http.Get`, `http.DefaultClient`, ..., and the functions of etcd that make a client with the default
  `CheckRedirect` or call one that does. They take no client, so no check can be seen: always a finding. Also a body of one (`X.impl`).

No findings: the definition of the name itself, and a call in the body of a translated function (module `*.Code.*`): it is stuck unless something is said
of the callee. `ALLOW` lists the findings accepted, with why; one that matches nothing fails. The texts of `clientAt` and `redirLastOk` are held to
`PINS`, since the check is worth what they say.

**If it fails**, do not add to `ALLOW` a claim that may follow a redirect. Give the specification `redirLastOk cr`; or, for a client that does
follow redirects, `http.httpProtoAt` of every target it follows, and the query's record in `HReq` (`notes/axiom-review/http-reqat-no-query.md`, "The rule for
later changes"): then the entry in `ALLOW` says where the statement has them.

**Not covered:**

* where in the statement the check stands: one in the postcondition counts (a probe `limit_*` shows it);
* an axiom on a function whose Go body follows redirects, if the function is not in `etc/redirect-names.txt`. `--routes` finds them by static
  calls in the modules it is given: not through an interface, a function value or a client kept in a struct's field;
* another client than net/http's; a claim about every function or every method; what an `opaque` predicate means;
* a module that no root module imports.

Reads the build. Never builds.

usage: etc/redirect-check.py [--selftest] [-v] [--raw OUT.jsonl] [--routes DIR...]

`--selftest`: only the self-tests: `etc/redirect-tests/RedirectTests.lean`, to which three controls are added for each name of `redirect-names.txt`,
and each pin with its text changed. Without it, the tree is checked, then the self-tests.
`--routes DIR...`: scans the Go modules DIR (`etc/stdlog-routes -redirect`; needs `go`) and fails if it finds a function that is not in
`redirect-names.txt`. Run it when the pin of Go or of a Go module changes.
"""
import argparse, collections, json, os, re, resource, subprocess, sys, tempfile, time

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, "etc"))
import proof_roots  # noqa: E402

PROG = "redirect-check"
SCRIPT = "etc/RedirectCheck.lean"
TESTS = "etc/redirect-tests/RedirectTests.lean"
NAMES = "etc/redirect-names.txt"
P = "Perennial."
HTTP = P + "net.http."
DO, GET, HEAD, POST = (f"(*http.Client).{m}" for m in ("Do", "Get", "Head", "Post"))
FIX = "the fix is a premise (`redirLastOk cr`, or `httpProtoAt` of every target followed), not an entry of ALLOW: see this script's docstring"

# (key, declaration) -> why it needs no check
ALLOW = {
    (DO, HTTP + "Client.TypeAssumptions"): "the method table's entry: it names the opaque body, of which only the claims with the check say anything",
    (GET, HTTP + "Client.TypeAssumptions"): "the same",
}
# what the check rests on: (file, declaration) -> its text, spaces aside
PINS = {
    ("Proof/net/http/Boundary.lean", "clientAt"):
        "def clientAt (c : Loc) (rt : GoInterface) (tmo : w64) (cr : GoFunc) : IProp GF := iprop(c ↦□ (_root_.Perennial.net.http.Client.mk rt cr "
        "(zero_val _root_.Perennial.net.http.CookieJar) tmo))",
    ("Proof/net/http/Boundary.lean", "redirLastOk"):
        "def redirLastOk (cr : GoFunc) : IProp GF := iprop(□ ∀ (r : Loc) (via : GoSlice) (Φ : val → IProp GF), (∀ e : GoInterface, globalAddr "
        "_root_.Perennial.net.http.ErrUseLastResponse ↦□ e -∗ Φ #e) -∗ WP (App (App (Val #cr) (Val #r)) (Val #via)) {{ Φ }})",
}
CAUGHT = {
    "caught_entry": POST, "caught_model_method": DO, "caught_model_body": DO, "caught_spec_def": DO, "caught_nil": DO, "caught_other_cr": GET,
    "caught_two_clients": GET, "caught_pointsto": HEAD, "caught_no_client": GET, "caught_theorem": DO, "caught_implOk": DO, "caught_beside": DO,
}
LIMITS = {
    "limit_check_in_post": "a check that the postcondition gives",
    "limit_every_method": "a claim about every method",
}


def names():
    """The Go names looked for, and the scan's findings that are not."""
    out, skip = [], set()
    with open(os.path.join(ROOT, NAMES), encoding="utf-8") as f:
        for l in map(str.strip, f):
            if l.startswith("- "):
                skip.add(l[2:].split(": ")[0])
            elif l and not l.startswith("#"):
                out.append(l)
    return out, skip


def lean_env():
    return dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + os.pathsep + os.environ.get("PATH", ""))


def big_stack():
    hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
    resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))


def lean(args):
    """The JSON lines of a run of the Lean side."""
    with tempfile.NamedTemporaryFile("w", suffix=".txt", dir=os.environ.get("TMPDIR")) as nf:
        nf.write("".join(n + "\n" for n in names()[0]))
        nf.flush()
        env = lean_env()
        r = subprocess.run(proof_roots.lake("env", *proof_roots.lean_script(SCRIPT, env), f"--names={nf.name}", *args), cwd=ROOT, env=env,
                           capture_output=True, text=True, check=False, preexec_fn=big_stack)
    objs = [json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")]
    if r.returncode or not any(o["t"] == "done" for o in objs):
        sys.exit(f"{PROG}: {SCRIPT} exited {r.returncode}: {(r.stdout + r.stderr)[-4000:]}")
    return objs


def findings(objs):
    """The mentions without the check, (key, declaration, module) -> how; and the number of declarations with it."""
    out, good = collections.defaultdict(set), set()
    for o in objs:
        if o["t"] != "mention" or o["where"] != "has a body" and (o["body"] or o["name"]):
            continue
        if o["checked"]:
            good.add(o["decl"])
        else:
            out[o["key"], o["decl"], o["module"]].add(f"{o['kind']}, {o['where']}")
    return out, good


def pin_errors(texts):
    return [f"pin: {f} :: {d}: " + ("not found" if texts[f, d] is None else "its text changed: does it still mean that no redirect is followed? Then record it in PINS")
            for (f, d), want in PINS.items() if texts[f, d] != want]


def pin_texts():
    out = {}
    for f, d in PINS:
        with open(os.path.join(ROOT, f), encoding="utf-8") as h:
            m = re.search(rf"^def {re.escape(d)}(?![\w.']).*?(?=\n[ \t]*\n)", h.read(), re.M | re.S)
        out[f, d] = " ".join(m.group(0).split()) if m else None
    return out


NAME_TESTS = """
section
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]
class caught_name{i}_entry : Prop where
  f : FuncUnfold go!"{r}" [] #()
def name{i} : GoString := go!"{r}"
def name{i}.impl : val := #()
end
axiom caught_name{i}_spec [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {{hlc : HasLC}} {{GF : BundledGFunctors}}
  [HeapGS hlc GF] [go.Semantics] : ⊢ WP (App (Val (@! go!"{r}")) (Val #())) {{{{ v, (True : IProp GF) }}}}
"""


def selftest():
    ns = names()[0]
    caught, gen = dict(CAUGHT), ""
    for i, r in enumerate(ns):
        gen += NAME_TESTS.format(i=i, r=r)
        caught.update({f"caught_name{i}_entry": r, f"caught_name{i}_spec": r, f"name{i}.impl": r})
    with open(os.path.join(ROOT, TESTS), encoding="utf-8") as f:
        text = f.read()
    if text.count("-- NAMES\n") != 1:
        return [f"self-test: {TESTS} has no line `-- NAMES`"], 0
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=os.environ.get("TMPDIR"), encoding="utf-8") as tf:
        tf.write(text.replace("-- NAMES\n", gen))
        tf.flush()
        objs = lean([f"--test={tf.name}"])
    got = collections.defaultdict(set)
    finds, good = findings(objs)
    for key, decl, _ in finds:
        got[decl.removeprefix(P + "Probe.")].add(key)
    probes = {n.removeprefix(P + "Probe.") for o in objs if o["t"] == "done" for n in o["probes"]}
    errs = [f"self-test: not caught: {n}: {k!r} not in {sorted(got[n])}" for n, k in caught.items() if k not in got[n]]
    errs += [f"self-test: wrongly caught: {n}: {sorted(ks)}" for n, ks in got.items() if ks and n not in caught]
    errs += [f"self-test: {n} is not seen as a claim with the check" for n in ("pass_spec_def", "pass_implOk") if P + "Probe." + n not in good]
    want = {n for n in caught if not n.endswith(".impl")} | set(LIMITS) | {n for n in probes if n.startswith("pass_")}
    errs += [f"self-test: {n} is in {TESTS} or in this script's tables, not in both" for n in sorted(probes ^ want)]
    errs += [f"self-test: a changed pin is not caught: {k}" for k in PINS for t in (PINS[k] + " x", None) if len(pin_errors({**PINS, k: t})) != 1]
    return errs, len(probes) + len(ns) + 2 * len(PINS)


def check_tree(a):
    proof_roots.check_built_once(PROG, lean_env())
    runs = proof_roots.run_groups(lean, proof_roots.lean_runs(), default_jobs=proof_roots._tcb_default_jobs())
    objs = [o for r in runs for o in r]
    if a.raw:
        with open(a.raw, "w", encoding="utf-8") as f:
            f.writelines(json.dumps(o) + "\n" for o in objs)
    finds, good = findings(objs)
    used, errs = set(), []
    for (key, decl, module), how in sorted(finds.items()):
        if (key, decl) in ALLOW:
            used.add((key, decl))
            if a.v:
                print(f"  allowed: {key} | {decl} | {module}\n    {ALLOW[key, decl]}")
        else:
            errs.append(f"{decl} ({module}) mentions {key} without a check of the redirect's target ({'; '.join(sorted(how))})")
    if a.v:
        print("".join(f"  has the check: {d}\n" for d in sorted(good)), end="")
    # an environment that lacks the vocabulary would make the check pass for nothing
    known = {n for o in objs if o["t"] == "done" for n in o["known"]}
    errs += [f"no environment has {n}: renamed?" for n in (HTTP + "Client.ty", HTTP + "Client.Do.impl", HTTP + "Client.Get.impl", HTTP + "Get",
                                                         P + "EtcdGrove.http.clientAt", P + "EtcdGrove.http.redirLastOk") if n not in known]
    errs += [f"an entry of ALLOW matches nothing: {k}" for k in ALLOW if k not in used]
    if not good:
        errs.append("no claim with the check was seen: `ClientGet_implOk` has it")
    errs += pin_errors(pin_texts())
    done = [o for o in objs if o["t"] == "done"]
    return errs, (f"{len(done)} environments, {sum(o['constants'] for o in done)} constants with repeats, {len(good)} claims with the check, "
                  f"{len(ALLOW)} allowed, {len(names()[0])} names")


def scan_routes(dirs):
    ns, skip = names()
    r = subprocess.run(["go", "run", "-C", os.path.join(ROOT, "etc/stdlog-routes"), ".", "-redirect", *map(os.path.abspath, dirs)],
                       env=dict(os.environ, GOFLAGS="-mod=readonly"), capture_output=True, text=True, check=False)
    sys.stderr.write(r.stderr[-600:])
    if r.returncode:
        sys.exit(f"{PROG}: the scan failed")
    got = {n.replace(".var ", ".") for n in r.stdout.split("\n")} - {""}
    errs = [f"the scan finds {n}, which {NAMES} does not list" for n in sorted(got - set(ns) - skip)]
    return errs, f"{len(got)} functions found in {len(dirs)} modules; listed, not met there: {sorted(set(ns) - got) or 'none'}"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--raw")
    ap.add_argument("--selftest", "--self-test", action="store_true")
    ap.add_argument("--routes", nargs="+", metavar="DIR")
    ap.add_argument("-v", action="store_true")
    a = ap.parse_args()
    t0 = time.monotonic()
    if a.routes:
        errs, stats = scan_routes(a.routes)
    else:
        errs, stats = ([], "self-tests only") if a.selftest else check_tree(a)
        if errs:
            errs.append(FIX)
        e, ntests = selftest()
        errs += e
        stats += f"; {ntests} self-tests, {len(LIMITS)} of them stated limits"
    for e in errs:
        print(f"{PROG}: {e}")
    print(f"{PROG}: {'FAILED' if errs else 'ok'} ({stats}; {time.monotonic() - t0:.0f}s)")
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main())
