/-
Package initialization of `google_golang_org.grpc.internal.binarylog`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact is `True`. Its initializer allocates its translated variables, initializes its imports
(`fmt`, `os`, `grpclog`, `errors`, `regexp`, `strconv`, `strings`), runs its variables' initializers --
`grpclogLogger = grpclog.Component("binarylog")` (`Component`'s proof), the untranslated ones (the
trust-boundary axiom `opaqueInitsOk`: the four constant `regexp.MustCompile` patterns, the test-only
function values `MdToMetadataProto`, `AddrToProto`, and `DefaultSink = &noopSink{}`, whose types name the
untranslated `grpc_binarylog_v1`), `AllLogger = NewLoggerFromConfigString("*")` -- and its `init` (`binLogger =
NewLoggerFromConfigString(os.Getenv("GRPC_BINARY_LOG_FILTER"))`), on the path where the process's
environment does not set the variable (`hbinlog`: `os.Getenv` returns `""`, so no binary logger, `nil`;
env80, 2026-12-02, #80 + binarylog (d); until then names only, its `init` the trust-boundary axiom
`initFuncsOk`).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Perennial.Proof.errors.Link
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.strings.Link
public import Proof.google_golang_org.grpc.grpclog.Init
public import Proof.os.Init
public import Proof.regexp.Init
public import Proof.os.PkgInit

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.iris.dupNamespace false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial

/-- `x ∈ [a, ..., x, ...]`, linear in the list (`simp` overflows on the long ones). -/
local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section opaqueInits
namespace google_golang_org.grpc.internal.binarylog
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The trust boundary: `google_golang_org.grpc.internal.binarylog`'s untranslated variable initializers run.**
Goose translates them names-only, so each `X.init` is an axiom of the translation; Go
runs them at program start, and etcd starts, so each returns without panicking.
Narrowed (env80, 2026-12-02, #80 + binarylog (d), decision R1 of #81 7361614500, deviation 1 (a)
of 7364495166) from nine to these seven:
(1-4) the four constant `regexp.MustCompile` patterns (`env_config.go`: `longMethodConfigRegexp`,
`headerConfigRegexp`, `messageConfigRegexp`, `headerMessageConfigRegexp`; Go compiles them at
every start of a program importing grpc, whatever its environment);
(5-7) the two test-only function values `MdToMetadataProto = mdToMetadataProto`,
`AddrToProto = addrToProto` (`binarylog_testutil.go`) and `DefaultSink = &noopSink{}` (`sink.go`),
whose types name `binarylog/grpc_binarylog_v1`'s messages, a protobuf package not translated
(each a function value or an allocation of an empty struct: it cannot panic). These three are
retired when that package's descriptor initializer is translated (#37's route).
Satisfiable whatever the semantics (the `X.init`s are uninterpreted constants). -/
axiom opaqueInitsOk :
    ∀ v ∈ ([MdToMetadataProto.init,
        AddrToProto.init,
        longMethodConfigRegexp.init,
        headerConfigRegexp.init,
        messageConfigRegexp.init,
        headerMessageConfigRegexp.init,
        DefaultSink.init] : List val),
    {{ (True : IProp GF) }} (App (Val v) (Val #())) {{ RET #(); True }}

end google_golang_org.grpc.internal.binarylog
end opaqueInits

end Perennial
