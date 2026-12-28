#!/usr/bin/env python3
"""Nothing gives a proof the standard logger's writer or memory.

The axiom on net/http's `(*Server).Serve` (`ServerServe_implOk`, `Proof/net/http/AxiomsCore.lean`) allows a server with a nil `ErrorLog`.
Such a server logs through `log.Printf`: a temporary `Accept` error, a handler's panic. If the program has put a writer that panics
under Go's standard logger (`log.SetOutput(w)`), the server's own goroutine panics and the process ends. The axiom does not say so. It is
sound because no proof can run such a program: the functions that change the writer have no table entry, `log.std` has no memory in the
model, and nothing says anything of either. This check fails when that may have changed.

It reads elaborated constants (`etc/StdLogCheck.lean`), in the environments of the root modules (`etc/proof_roots.py`'s groups), so the
spelling of a name does not matter. It has three parts.

1. **Mentions.** Every constant is a finding whose type, or value unless it is a theorem, mentions one of these:
   * a name of `etc/stdlog-routes/routes.txt` (`log.std`, `log.SetOutput`, `log.Default`, `log.Writer`, `slog.SetDefault`, zap's
     `RedirectStdLog` and `RedirectStdLogAt`, klog's `CopyStandardLogTo`, ..., and `os.Stderr`, whose `File` the logger writes to): so a table
     entry, a class field, an axiom, a spec, a points-to, a package fact, a trusted model, or an abbreviation of the name;
   * the memory of a `log.Logger`: `log.ownLogger`, `log.ownLoggerDiscard`, and any term that takes the struct (a points-to of one, the address of a field; `out` and
     `outMu` by name);
   * the method `(*log.Logger).SetOutput`;
   * `StdLogger`, by which go-craq's axioms say that a pointer is the standard logger (a theorem that mentions it is no finding).
   No findings: the definition of the name itself (a names-only entry: nothing runs without a table entry), and a call in the body of a
   translated function (module `*.Code.*`): it is stuck unless something is said of the callee.
2. **Bodies.** A constant that is the body or the initializer of one of these names (`log.SetOutput.impl`): a translation or a model.
3. **Pins.** What Perennial and this repository have today is harmless, for the reasons in `PINS`, and is held to its full text in
   `etc/stdlog-pins.txt`. A change to it is a finding, to be read against the reason. `--write-pins` records the new text after that.

`ALLOW` lists the findings accepted, each by key and declaration, with why. One that matches nothing fails.

**If it fails**, the fix is a premise, not an entry in `ALLOW`: `ServerServe_implOk` must then ask that a nil `ErrorLog` comes with a
standard logger whose writer does not panic, and whoever hands out the logger's memory must be able to supply it.

**Tracing is off** (2026-12-28). The same check holds the names that put a span of a real tracer in a context (the end of `routes.txt`, and
the methods `TagRPC` and `HandleRPC` of otelgrpc's server handler). The proofs are of a server with distributed tracing off: `v3rpc.grpcCfgOk` says
so, and `trace.isSpan`, which the axioms on grpc's `Serve` and `traceutil.Tracer.Start` use, covers otel's no-op spans only. A claim about one of
these names (such as the axiom `otelgrpc.NewServerHandler.implOk`, removed that day, which `trace.isSpan` makes false) is a finding: tracing comes
back only with a review of `trace.isSpan` and of the axioms that use it.

**Not covered:**

* a module no root module imports (nothing rests on it), and Lean's, Batteries' and Iris's own modules;
* an axiom on another function whose Go body reaches a route without the statement saying so: the list is by static calls, so a call
  through an interface or a function value is not followed; it is of the modules scanned, at their pins, for one build (linux/amd64, no
  tags), without test files; and a package that did not type-check there
  (66 of 5563, 2026-12-25) was read as far as it went, and those of go-src, third_party/ and examples/ also searched for the names as text;
* a claim about every variable or every function (`∀ v, ⊢ globalAddr v ↦ ..`), or a name put together from pieces: `etc/response-readfrom-check.py`
  catches an unknown function's entry and spec, not an unknown variable's points-to;
* what an `opaque` predicate means (`StdLogger` apart);
* a writer of the standard logger that fails or blocks instead of panicking, and another logger's writer.

Reads the build. Never builds.

usage: etc/stdlog-check.py [--selftest] [-v] [--raw OUT.jsonl] [--write-pins] [--routes DIR...]

`--selftest`: only the self-tests: `etc/stdlog-tests/StdLogTests.lean`, to which three controls are added for each name of `routes.txt` (a
table entry, an axiom, a body), and each pin with its text changed. Each `caught_*` must have the finding `CAUGHT` names, each `pass_*` and
`limit_*` none. Without it, the tree is checked, then the self-tests.
`--routes DIR...`: scans the Go modules DIR (`etc/stdlog-routes`; needs `go` and the modules' dependencies; minutes for all of them) and fails
if it finds a function that is not in `routes.txt`. Run it when Go's version or a Go module's pin changes.
"""
import argparse, collections, json, os, re, resource, subprocess, sys, tempfile, time

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, "etc"))
import proof_roots  # noqa: E402

PROG = "stdlog-check"
SCRIPT = "etc/StdLogCheck.lean"
TESTS = "etc/stdlog-tests/StdLogTests.lean"
ROUTES = "etc/stdlog-routes/routes.txt"
PINFILE = "etc/stdlog-pins.txt"
PER = ".lake/packages/perennial/Perennial/"
P = "Perennial."
CRAQ = P + "github_com.despreston.go_craq."
FIX = ("the fix is a premise, not an entry of ALLOW: ServerServe_implOk (Proof/net/http/AxiomsCore.lean) must ask that a nil ErrorLog comes with "
       "a standard logger whose writer does not panic")

FIXSPAN = ("a claim about a source of real spans: the proofs are of a server with distributed tracing off (v3rpc.grpcCfgOk), and trace.isSpan covers otel's "
           "no-op spans only; review trace.isSpan and the axioms that use it (grpc.Server.Serve, traceutil.Tracer.Start) before an entry of ALLOW")
OTELGRPC = P + "go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc."
NSH, TAGRPC, HANDLERPC = "go.opentelemetry.io/contrib/instrumentation/google.golang.org/grpc/otelgrpc.NewServerHandler", "otelgrpc's serverHandler.TagRPC", "otelgrpc's serverHandler.HandleRPC"
SPANS = {NSH, TAGRPC, HANDLERPC, "go.opentelemetry.io/otel/sdk/trace.NewTracerProvider", "go.etcd.io/etcd/pkg/v3/traceutil.Init",
         "go.opentelemetry.io/otel/trace.ContextWithRemoteSpanContext", "go.opentelemetry.io/otel/trace.ContextWithSpanContext"}

EH = P + "go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp."
SV, SVB = "go.etcd.io/etcd/server/v3/etcdserver/api/etcdhttp.serveVars", "etcdhttp.serveVars's body"
OWN, CELL, SETOUT = "ownLogger", "a log.Logger or a field of one", "(*log.Logger).SetOutput"
OUT, OUTMU, STD = "log.Logger's out", "log.Logger's outMu", "StdLogger"

SETTER = "asks for `ownLogger l` and gives it back; only `log.New`'s result has it, and `log.std` is not one in the model"
STRUCT = "the struct's own definition and generated lemmas, for any logger: none gives a points-to that it does not take"
PROMOTED = ("the method `SetOutput` that `DefaultLogger` has from its embedded `*log.Logger`: it runs that logger's, whose memory must be owned; the logger is "
            "`log.New`'s, and no statement gives its memory")
RAFTERR = "takes `os`'s package fact and gives its first conjunct: the variable `os.Stderr`, read-only, and nothing of the `File`"
CRAQSPEC = "an operation on a logger that `StdLogger` names; it gives no memory, and `StdLogger` has no law"
# the findings accepted: (the key, the declaration): why
ALLOW = {
    ("log.std", P + "log.std.init"): "the trusted model of `std`'s initializer: it does nothing, so the variable has no memory (pinned)",
    ("log.Default", P + "log.Default.impl"): "an `opaque` body: nothing is said of it but go-craq's axiom below (pinned)",
    ("log.Default", P + "log.Assumptions"): "the table entry of that `opaque` body",
    ("log.Default", CRAQ + "LogDefault.implOk"): "go-craq's axiom: the result satisfies the `opaque` `StdLogger`, and there is no memory with it (pinned)",
    ("log.Default", CRAQ + "LogDefault.spec"): "that axiom's statement, about the function (pinned)",
    (STD, CRAQ + "LogDefault.implOk"): CRAQSPEC,
    (STD, CRAQ + "LogDefault.spec"): CRAQSPEC,
    (STD, CRAQ + "LoggerPrintf.implOk"): CRAQSPEC,
    (STD, CRAQ + "LoggerPrintf.spec"): CRAQSPEC,
    (STD, CRAQ + "LoggerPrintln.implOk"): CRAQSPEC,
    (STD, CRAQ + "LoggerPrintln.spec"): CRAQSPEC,
    (STD, CRAQ + "NodeP.nodeFields"): "go-craq's node keeps the logger it was given: a pure fact in its invariant",
    # not a logger: the opaque handler of `/debug/vars`, of which nothing is claimed. A finding here is a new claim about it: review it, no premise of `Serve`
    (SV, EH + "serveVars.impl"): "the trusted body: a function of two arguments that runs `serveVars.body` (pinned)",
    (SVB, EH + "serveVars.impl"): "the trusted body: a function of two arguments that runs `serveVars.body` (pinned)",
    (SV, EH + "Assumptions"): "the table entry of that body",
    # `HandleDebug`'s proof, read since a result imports it (`crash/m1/etcdmain/Results.lean`, etcd's own `main` at a member, 2026-12-28)
    (SV, P + "EtcdGrove.etcdhttp.serveVars_ne_nil"): "the handler is not a nil function: all that `HandleFunc` needs, and nothing about what it runs",
    (SV, EH + "serveVars.impl.eq_1"): "the equation Lean makes for the trusted body (pinned above)",
    (SVB, EH + "serveVars.impl.eq_1"): "the equation Lean makes for the trusted body (pinned above)",
    (NSH, OTELGRPC + "NewServerHandler.impl"): "an `opaque` body: no axiom says anything of it",
    (NSH, OTELGRPC + "Assumptions"): "the table entry of that body",
    (TAGRPC, OTELGRPC + "serverHandler.TypeAssumptions"): "the table entry of an `opaque` body: no axiom says anything of it",
    (HANDLERPC, OTELGRPC + "serverHandler.TypeAssumptions"): "the table entry of an `opaque` body: no axiom says anything of it",
    (OWN, P + "log.New.spec"): "the memory of the logger that `New` allocates, another one than `log.std` (pinned)",
    (OWN, P + "log.Logger.SetOutput.spec"): SETTER,
    (OWN, P + "log.Logger.SetPrefix.spec"): SETTER,
    (OWN, P + "log.Logger.SetFlags.spec"): SETTER,
    (SETOUT, P + "log.Logger.SetOutput.spec"): SETTER,
    (SETOUT, P + "log.Logger.TypeAssumptions"): "the table entry of Go's body, which stores into the logger it is given: it must be owned",
    (SETOUT, P + "go_etcd_io.raft.v3.DefaultLogger.TypeAssumptions"): PROMOTED,
    (SETOUT, P + "go_etcd_io.bbolt.DefaultLogger.TypeAssumptions"): PROMOTED,
    (SETOUT, P + "log.Logger.wp_SetOutput"): "the spec's proof",
    (SETOUT, P + "log.Logger.SetOutput.wp_proof"): "the spec's proof",
    (SETOUT, P + "log.New.wp_proof"): "`New` calls it on its own logger",
    (CELL, P + "EtcdGrove.http.httpSrvCfgOk"): "a premise about a server's own `ErrorLog`: its `isDiscard` (pinned)",
    ("os.Stderr", P + "os.Stderr.init"): "the trusted model: the variable holds an arbitrary address with no memory (pinned)",
    ("os.Stderr", P + "os.wp_Stderr_init"): "a theorem about that model: a points-to of the variable, not of the `File`",
    ("os.Stderr", P + "os.os_is_pkg_init_inst"): "`os`'s package fact: the variable, read-only; the `File` is bound in that conjunct, and nothing is said of it (pinned)",
    ("os.Stderr", P + "go_etcd_io.raft.v3.os_isPkgInit_Stderr"): RAFTERR,
}
# the generated modules of Perennial's `log`: the struct (their content is held by the pin of Code/log.toml)
ALLOW_MODULES = {(k, m): STRUCT for k, m in [
    (CELL, "Perennial.Code.log"), (CELL, "Perennial.GeneratedProof.log"), (OUT, "Perennial.Code.log"), (OUT, "Perennial.GeneratedProof.log"),
    (OUTMU, "Perennial.Code.log"), (OUTMU, "Perennial.GeneratedProof.log"), (CELL, "Perennial.Proof.log.Base"), (OUT, "Perennial.Proof.log.Base"),
    (OUTMU, "Perennial.Proof.log.Base"), (OWN, "Perennial.Proof.log.Base")]}

OPS = "it gives no memory of a logger"
# what is held to its text: (the file, a declaration of it or None for the whole file): why it is harmless
PINS = {
    (PER + "Code/log.toml", None): "`SetOutput`, `Writer` are not translated; `Default`, `std`, `init.0`, `Printf`, `Println` are trusted, by the models below",
    (PER + "TrustedCode/log.lean", None): "`std` is not allocated and `Default` is `opaque`, so no proof reaches the standard logger; `Printf`, `Println`, `init.0` do nothing",
    (PER + "Proof/log/Base.lean", None): "`log`'s package fact is `True`: its initializer hands out nothing; `ownLogger` is the memory of one logger",
    (PER + "Spec/log/initialize.lean", None): "the initializer gives the package fact and nothing else",
    (PER + "Spec/log/New.lean", None): "`ownLogger` of a logger that is allocated there",
    (PER + "Spec/log/Logger__SetOutput.lean", None): SETTER,
    (PER + "Spec/log/Logger__SetPrefix.lean", None): SETTER,
    (PER + "Spec/log/Logger__SetFlags.lean", None): SETTER,
    (PER + "Spec/log/Printf.lean", None): OPS,
    ("Net/Spec/log/Println.lean", None): OPS,
    ("Craq/Proof/github_com/despreston/go_craq/Craq/LogHyp.lean", "StdLogger"): "an `opaque` predicate of an address, with no law",
    ("Craq/Proof/github_com/despreston/go_craq/Craq/LogAx.lean", "LogDefault.implSpec"): CRAQSPEC,
    ("Craq/Proof/github_com/despreston/go_craq/Craq/LogHyp.lean", "LogDefault.spec"): CRAQSPEC,
    ("Craq/Proof/github_com/despreston/go_craq/Craq/LogAx.lean", "LoggerPrintf.implSpec"): CRAQSPEC,
    ("Craq/Proof/github_com/despreston/go_craq/Craq/LogHyp.lean", "LoggerPrintf.spec"): CRAQSPEC,
    ("Craq/Proof/github_com/despreston/go_craq/Craq/LogAx.lean", "LoggerPrintln.implSpec"): CRAQSPEC,
    ("Craq/Proof/github_com/despreston/go_craq/Craq/LogHyp.lean", "LoggerPrintln.spec"): CRAQSPEC,
    ("Craq/Proof/github_com/despreston/go_craq/Craq/LogAx.lean", "LogDefault.implOk"): CRAQSPEC,
    ("Craq/Proof/github_com/despreston/go_craq/Craq/LogAx.lean", "LoggerPrintf.implOk"): CRAQSPEC,
    ("Craq/Proof/github_com/despreston/go_craq/Craq/LogAx.lean", "LoggerPrintln.implOk"): CRAQSPEC,
    ("TrustedCode/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp.lean", "serveVars.body"): "`opaque`, and no axiom: no proof can run the handler",
    ("TrustedCode/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp.lean", "serveVars.impl"): "a function of two arguments, and nothing else is said of it",
    ("TrustedCode/os.lean", "Stderr.init"): "an address from `GoPrealloc`: an access through it has no proof",
    ("Proof/os/PkgInit.lean", "conjunct os.Stderr"): "the variable, read-only; the `File`'s address is bound in the conjunct",
    ("Proof/net/http/Preds.lean", "httpSrvCfgOk"): "a premise of the axiom itself: a nil `ErrorLog`, or a logger that discards",
}

# the self-tests: the finding each `caught_*` must have (those of routes.txt's names are added)
CAUGHT = {
    "caught_model_alloc": "log.std", "caught_model_load": "log.std", "caught_model_call": "log.SetOutput", "caught_entry_method": SETOUT,
    "caught_std_pointsto": "log.std", "caught_std_literal": "log.std", "caught_std_fact": "log.std", "caught_std_alias": "log.std",
    "caught_std_theorem": "log.std", "caught_ownLogger": OWN, "caught_ownLoggerDiscard": OWN, "caught_logger_cell": CELL, "caught_out": OUT, "caught_outMu": OUTMU,
    "caught_SetOutput_spec": SETOUT, "caught_SetOutput_body": SETOUT, "caught_Default_opaque": "log.Default",
    "caught_stderr_file": "os.Stderr", "caught_serveVars_body": SVB, "caught_StdLogger": STD, "caught_TagRPC": TAGRPC, "caught_HandleRPC": HANDLERPC, "caught_flag": CELL,
}
LIMITS = {
    "limit_every_variable": "a claim about every variable",
    "limit_joined_name": "a name put together from pieces",
    "limit_opaque": "what an opaque predicate means",
    "limit_unsaid": "a function whose Go body calls a route, when its name is not in routes.txt",
}


def routes():
    """The names looked for, and the scan's findings that are not."""
    names, skip = [], set()
    with open(os.path.join(ROOT, ROUTES), encoding="utf-8") as f:
        for l in map(str.strip, f):
            if l.startswith("- "):
                skip.add(l[2:].split(": ")[0])
            elif l and not l.startswith("#"):
                names.append(l)
    return names, skip


def lean_env():
    return dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + os.pathsep + os.environ.get("PATH", ""))


def big_stack():
    hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
    resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))


def lean(args):
    """The JSON lines of a run of the Lean side."""
    with tempfile.NamedTemporaryFile("w", suffix=".txt", dir=os.environ.get("TMPDIR")) as nf:
        nf.write("".join(n + "\n" for n in routes()[0]))
        nf.flush()
        env = lean_env()
        r = subprocess.run(proof_roots.lake("env", *proof_roots.lean_script(SCRIPT, env), f"--names={nf.name}", *args), cwd=ROOT, env=env,
                           capture_output=True, text=True, check=False, preexec_fn=big_stack)
    objs = [json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")]
    if r.returncode or not any(o["t"] == "done" for o in objs):
        sys.exit(f"{PROG}: {SCRIPT} exited {r.returncode}: {(r.stdout + r.stderr)[-4000:]}")
    return objs


def findings(objs):
    """(key, declaration, module) -> how it is mentioned."""
    out = collections.defaultdict(set)
    for o in objs:
        if o["t"] != "mention" or o["where"] != "has a body" and (o["body"] or o["name"]):
            continue
        if o["key"] == STD and o["kind"] == "theorem":
            continue
        out[o["key"], o["decl"], o["module"]].add(f"{o['kind']}, {o['where']}")
    return out


def allowed(key, decl, module):
    if (key, decl) in ALLOW:
        return ("decl", key, decl)
    return ("module", key, module) if (key, module) in ALLOW_MODULES else None


DECL = r"^(?:@\[[^\]]*\] *)*(?:noncomputable +)?(?:abbrev|def|opaque|axiom|theorem|instance) +(?:_root_\.)?%s(?![\w.'])"


def pinned_text(path, decl):
    """The text to pin, or None: a file's; a declaration's, from its name to the next blank line (its docstring aside); or, for
    `conjunct X`, the parenthesized `(∃ ..)` around the one mention of X in the file's code."""
    try:
        with open(os.path.join(ROOT, path), encoding="utf-8") as f:
            t = f.read()
    except OSError:
        return None
    if decl is None:
        return t.strip()
    if decl.startswith("conjunct "):
        spots = [m.start() for m in re.finditer(re.escape("globalAddr " + decl.removeprefix("conjunct ")) + r"\b", t)]
        out = set()
        for i in spots:
            a = t.rfind("(∃", 0, i)
            depth, j = 0, a
            while j < len(t):
                depth += {"(": 1, ")": -1}.get(t[j], 0)
                j += 1
                if depth == 0:
                    break
            out.add(t[a:j] if a >= 0 and j > i else t[max(0, i - 200):i + 200])
        return "\n".join(sorted(out)) or None
    m = re.search(DECL % re.escape(decl), t, re.M)
    return re.split(r"\n[ \t]*(?:\n|\Z)", t[m.start():] + "\n")[0].strip() if m else None


def pin_head(k):
    return f"@@ {k[0].replace(PER, 'PERENNIAL/')}" + (f" :: {k[1]}" if k[1] else "")


def read_pins():
    out, cur = {}, None
    with open(os.path.join(ROOT, PINFILE), encoding="utf-8") as f:
        for l in f:
            if l.startswith("@@ "):
                cur = out.setdefault(l.strip(), [])
            elif cur is not None:
                cur.append(l)
    return {k: "".join(v).strip() for k, v in out.items()}


def pin_errors(pins, texts):
    heads = {pin_head(k): k for k in PINS}
    errs = [f"pin: {h} is in {PINFILE} and not in this script" for h in pins if h not in heads]
    for h, k in heads.items():
        if texts[k] is None:
            errs.append(f"pin: {h}: not found")
        elif h not in pins:
            errs.append(f"pin: {h}: not in {PINFILE}")
        elif pins[h] != texts[k]:
            old, new = pins[h].splitlines(), texts[k].splitlines()
            i = next((i for i, (a, b) in enumerate(zip(old, new)) if a != b), min(len(old), len(new)))
            errs.append(f"pin: {h}: its text changed, first at its line {i + 1}: {(new + ['(end)'])[i][:160]!r}; it was harmless because: {PINS[k]}. "
                        f"Read the change against that; if it still holds, --write-pins")
    return errs


def write_pins(texts):
    with open(os.path.join(ROOT, PINFILE), "w", encoding="utf-8") as f:
        f.write("The text of what mentions Go's standard logger or a logger's memory and is harmless today. etc/stdlog-check.py says why for each,\n"
                "compares, and writes this file (--write-pins). PERENNIAL is the pinned Perennial's directory Perennial/.\n")
        for k in PINS:
            f.write(f"\n{pin_head(k)}\n{texts[k]}\n")


ROUTE_TESTS = """
section
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]
class caught_route{i}_entry : Prop where
  f : FuncUnfold go!"{r}" [] #()
def route{i} : GoString := go!"{r}"
def route{i}.impl : val := #()
end
axiom caught_route{i}_spec [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {{hlc : HasLC}} {{GF : BundledGFunctors}}
  [HeapGS hlc GF] [go.Semantics] : ⊢ WP (App (Val (@! go!"{r}")) (Val #())) {{{{ v, (True : IProp GF) }}}}
"""


def selftest():
    names = routes()[0]
    caught = dict(CAUGHT)
    gen = ""
    for i, r in enumerate(names):
        gen += ROUTE_TESTS.format(i=i, r=r)
        caught.update({f"caught_route{i}_entry": r, f"caught_route{i}_spec": r, f"route{i}.impl": r})
    with open(os.path.join(ROOT, TESTS), encoding="utf-8") as f:
        text = f.read()
    if text.count("-- ROUTES\n") != 1:
        return [f"self-test: {TESTS} has no line `-- ROUTES`"], 0
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=os.environ.get("TMPDIR"), encoding="utf-8") as tf:
        tf.write(text.replace("-- ROUTES\n", gen))
        tf.flush()
        objs = lean([f"--test={tf.name}"])
    got = collections.defaultdict(set)
    for key, decl, module in findings(objs):
        if allowed(key, decl, module) is None:
            got[decl.removeprefix(P + "Probe.")].add(key)
    probes = {n.removeprefix(P + "Probe.") for o in objs if o["t"] == "done" for n in o["probes"]}
    errs = [f"self-test: not caught: {n}: {k!r} not in {sorted(got[n])}" for n, k in caught.items() if k not in got[n]]
    errs += [f"self-test: wrongly caught: {n}: {sorted(ks)}" for n, ks in got.items() if ks and n not in caught]
    want = {n for n in caught if not n.endswith(".impl")} | set(LIMITS) | {n for n in probes if n.startswith("pass_")}
    errs += [f"self-test: {n} is in {TESTS} or in this script's tables, not in both" for n in sorted(probes ^ want)]
    # the pins: each with its text changed, and each gone
    good = {pin_head(k): pinned_text(*k) or "x" for k in PINS}
    texts = {k: good[pin_head(k)] for k in PINS}
    errs += [f"self-test: a changed pin is not caught: {pin_head(k)}" for k in PINS for t in (texts[k] + " x", None) if len(pin_errors(good, {**texts, k: t})) != 1]
    return errs, len(probes) + len(names) + 2 * len(PINS)


def check_tree(a):
    proof_roots.check_built_once(PROG, lean_env())
    runs = proof_roots.run_groups(lean, proof_roots.lean_runs(), default_jobs=proof_roots._tcb_default_jobs())
    objs = [o for r in runs for o in r]
    if a.raw:
        with open(a.raw, "w", encoding="utf-8") as f:
            f.writelines(json.dumps(o) + "\n" for o in objs)
    finds = findings(objs)
    used, errs = set(), []
    for (key, decl, module), how in sorted(finds.items()):
        w = allowed(key, decl, module)
        if w is None:
            errs.append(f"{decl} ({module}) mentions {key} ({'; '.join(sorted(how))})")
        else:
            used.add(w)
            if a.v:
                print(f"  allowed: {key} | {decl} | {module}\n    {ALLOW.get((key, decl)) or ALLOW_MODULES[key, module]}")
    # an environment that lacks the vocabulary would make the check pass for nothing
    known = {n for o in objs if o["t"] == "done" for n in o["known"]}
    errs += [f"no environment has {n}: renamed?" for n in (P + "log.std", P + "log.SetOutput", P + "log.Default", P + "log.Writer", P + "log.ownLogger", P + "log.ownLoggerDiscard", P + "log.Logger",
                                                         P + "log.Logger.ty", P + "os.Stderr", CRAQ + "StdLogger") if n not in known]
    errs += [f"an entry of ALLOW matches nothing: {k}" for k in ALLOW if ("decl", *k) not in used]
    errs += [f"an entry of ALLOW_MODULES matches nothing: {k}" for k in ALLOW_MODULES if ("module", *k) not in used]
    errs += pin_errors(read_pins(), {k: pinned_text(*k) for k in PINS})
    done = [o for o in objs if o["t"] == "done"]
    return errs, f"{len(done)} environments, {sum(o['constants'] for o in done)} constants with repeats, {len(routes()[0])} names, {len(PINS)} pins"


def scan_routes(dirs):
    names, skip = routes()
    env = dict(os.environ, GOFLAGS="-mod=readonly")
    r = subprocess.run(["go", "run", "-C", os.path.join(ROOT, "etc/stdlog-routes"), ".", *map(os.path.abspath, dirs)], env=env, capture_output=True, text=True, check=False)
    sys.stderr.write(r.stderr[-600:])
    if r.returncode:
        sys.exit(f"{PROG}: the scan failed")
    got = set(r.stdout.split("\n")) - {""}
    errs = [f"the scan finds {n}, which {ROUTES} does not list" for n in sorted(got - set(names) - skip) if not re.search(r"\.main$|\.var ", n)]
    return errs, f"{len(got)} functions found in {len(dirs)} modules; {len(set(names) - got - {'log.std', 'os.Stderr'})} listed not met there"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--raw")
    ap.add_argument("--selftest", "--self-test", action="store_true")
    ap.add_argument("--write-pins", action="store_true")
    ap.add_argument("--routes", nargs="+", metavar="DIR")
    ap.add_argument("-v", action="store_true")
    a = ap.parse_args()
    t0 = time.monotonic()
    if a.write_pins:
        texts = {k: pinned_text(*k) for k in PINS}
        if None in texts.values():
            sys.exit(f"{PROG}: not found: {[pin_head(k) for k, t in texts.items() if t is None]}")
        write_pins(texts)
        return 0
    if a.routes:
        errs, stats = scan_routes(a.routes)
    else:
        errs, stats = ([], "self-tests only") if a.selftest else check_tree(a)
        if errs:
            errs.append(FIXSPAN if all(any(k in e for k in SPANS) for e in errs) else FIX)
        e, ntests = selftest()
        errs += e
        stats += f"; {ntests} self-tests, {len(LIMITS)} of them stated limits"
    for e in errs:
        print(f"{PROG}: {e}")
    print(f"{PROG}: {'FAILED' if errs else 'ok'} ({stats}; {time.monotonic() - t0:.0f}s)")
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main())
