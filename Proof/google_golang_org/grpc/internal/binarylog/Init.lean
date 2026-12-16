/-
Package initialization of `google_golang_org.grpc.internal.binarylog`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact is `True`. Its initializer allocates its translated variables, initializes its imports
(`fmt`, `os`, `grpclog`, `errors`, `regexp`, `strconv`, `strings`), runs its variables' initializers --
`grpclogLogger = grpclog.Component("binarylog")` (`Component`'s proof), the trusted ones, each an `opaque`
body with its trust-boundary axiom `X_initOk` (the four constant `regexp.MustCompile` patterns, the
test-only function values `MdToMetadataProto`, `AddrToProto`, and `DefaultSink = &noopSink{}`, whose types
name the untranslated `grpc_binarylog_v1`; etcd-grove#94, 2026-12-15, until then names-only and one axiom
`opaqueInitsOk`), `AllLogger = NewLoggerFromConfigString("*")` -- and its `init` (`binLogger =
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

/-- **The trust boundary: `google_golang_org.grpc.internal.binarylog`'s variable `MdToMetadataProto`'s initializer returns.** Its body is the
`opaque` `MdToMetadataProto.init` (`TrustedCode/google_golang_org/grpc/internal/binarylog.lean`: `MdToMetadataProto = mdToMetadataProto`, `binarylog_testutil.go`, untranslated), an uninterpreted constant the same in every
semantics instance, which `initialize'` calls directly (no function-table entry). It stores a top-level function value (a test-only export) into the variable:
it cannot panic, and the variable is not allocated, so it changes nothing a proof owns.
`MdToMetadataProto_initOk_witness` is its model. (Until 2026-12-15 one axiom, `opaqueInitsOk`, listed the package's
untranslated initializers, goose's names-only `opaque`s: etcd-grove#94.) -/
axiom MdToMetadataProto_initOk [sem : go.Semantics] :
    {{ (True : IProp GF) }} (App (Val MdToMetadataProto.init) (Val #())) {{ RET #(); True }}

/-- **`MdToMetadataProto_initOk` has a model.** The same triple, of the witness body `λ: <>, #()` in place
of the `opaque` `MdToMetadataProto.init`, holds in every instance: interpreting the opaque as the witness
turns the axiom into this theorem. -/
theorem MdToMetadataProto_initOk_witness :
    {{ (True : IProp GF) }} (App (Val (λ: <>, #() : val)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

/-- **The trust boundary: `google_golang_org.grpc.internal.binarylog`'s variable `AddrToProto`'s initializer returns.** Its body is the
`opaque` `AddrToProto.init` (`TrustedCode/google_golang_org/grpc/internal/binarylog.lean`: `AddrToProto = addrToProto`, `binarylog_testutil.go`, untranslated), an uninterpreted constant the same in every
semantics instance, which `initialize'` calls directly (no function-table entry). It stores a top-level function value (a test-only export) into the variable:
it cannot panic, and the variable is not allocated, so it changes nothing a proof owns.
`AddrToProto_initOk_witness` is its model. (Until 2026-12-15 one axiom, `opaqueInitsOk`, listed the package's
untranslated initializers, goose's names-only `opaque`s: etcd-grove#94.) -/
axiom AddrToProto_initOk [sem : go.Semantics] :
    {{ (True : IProp GF) }} (App (Val AddrToProto.init) (Val #())) {{ RET #(); True }}

/-- **`AddrToProto_initOk` has a model.** The same triple, of the witness body `λ: <>, #()` in place
of the `opaque` `AddrToProto.init`, holds in every instance: interpreting the opaque as the witness
turns the axiom into this theorem. -/
theorem AddrToProto_initOk_witness :
    {{ (True : IProp GF) }} (App (Val (λ: <>, #() : val)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

/-- **The trust boundary: `google_golang_org.grpc.internal.binarylog`'s variable `longMethodConfigRegexp`'s initializer returns.** Its body is the
`opaque` `longMethodConfigRegexp.init` (`TrustedCode/google_golang_org/grpc/internal/binarylog.lean`: `longMethodConfigRegexp = regexp.MustCompile(longMethodConfigRegexpStr)`, `env_config.go`, the constant `` ^([\w./]+)/((?:\w+)|[*])(.+)?$ ``, untranslated), an uninterpreted constant the same in every
semantics instance, which `initialize'` calls directly (no function-table entry). `MustCompile` panics only if its pattern does not compile, and this constant
compiles (Go's `regexp.Compile` returns no error; Go runs it at every start of a program importing grpc,
whatever its environment); it allocates the compiled `*Regexp` and stores it into the variable, which is
not allocated here (every load of it is stuck: the translated `parseHeaderMessageLengthConfig` loads the
three `{h..}`/`{m..}` patterns, on a path no proof takes), so it changes nothing a proof owns.
`longMethodConfigRegexp_initOk_witness` is its model. (Until 2026-12-15 one axiom, `opaqueInitsOk`, listed the package's
untranslated initializers, goose's names-only `opaque`s: etcd-grove#94.) -/
axiom longMethodConfigRegexp_initOk [sem : go.Semantics] :
    {{ (True : IProp GF) }} (App (Val longMethodConfigRegexp.init) (Val #())) {{ RET #(); True }}

/-- **`longMethodConfigRegexp_initOk` has a model.** The same triple, of the witness body `λ: <>, #()` in place
of the `opaque` `longMethodConfigRegexp.init`, holds in every instance: interpreting the opaque as the witness
turns the axiom into this theorem. -/
theorem longMethodConfigRegexp_initOk_witness :
    {{ (True : IProp GF) }} (App (Val (λ: <>, #() : val)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

/-- **The trust boundary: `google_golang_org.grpc.internal.binarylog`'s variable `headerConfigRegexp`'s initializer returns.** Its body is the
`opaque` `headerConfigRegexp.init` (`TrustedCode/google_golang_org/grpc/internal/binarylog.lean`: `headerConfigRegexp = regexp.MustCompile(headerConfigRegexpStr)`, `env_config.go`, the constant `` ^{h(?::(\d+))?}$ ``, untranslated), an uninterpreted constant the same in every
semantics instance, which `initialize'` calls directly (no function-table entry). `MustCompile` panics only if its pattern does not compile, and this constant
compiles (Go's `regexp.Compile` returns no error; Go runs it at every start of a program importing grpc,
whatever its environment); it allocates the compiled `*Regexp` and stores it into the variable, which is
not allocated here (every load of it is stuck: the translated `parseHeaderMessageLengthConfig` loads the
three `{h..}`/`{m..}` patterns, on a path no proof takes), so it changes nothing a proof owns.
`headerConfigRegexp_initOk_witness` is its model. (Until 2026-12-15 one axiom, `opaqueInitsOk`, listed the package's
untranslated initializers, goose's names-only `opaque`s: etcd-grove#94.) -/
axiom headerConfigRegexp_initOk [sem : go.Semantics] :
    {{ (True : IProp GF) }} (App (Val headerConfigRegexp.init) (Val #())) {{ RET #(); True }}

/-- **`headerConfigRegexp_initOk` has a model.** The same triple, of the witness body `λ: <>, #()` in place
of the `opaque` `headerConfigRegexp.init`, holds in every instance: interpreting the opaque as the witness
turns the axiom into this theorem. -/
theorem headerConfigRegexp_initOk_witness :
    {{ (True : IProp GF) }} (App (Val (λ: <>, #() : val)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

/-- **The trust boundary: `google_golang_org.grpc.internal.binarylog`'s variable `messageConfigRegexp`'s initializer returns.** Its body is the
`opaque` `messageConfigRegexp.init` (`TrustedCode/google_golang_org/grpc/internal/binarylog.lean`: `messageConfigRegexp = regexp.MustCompile(messageConfigRegexpStr)`, `env_config.go`, the constant `` ^{m(?::(\d+))?}$ ``, untranslated), an uninterpreted constant the same in every
semantics instance, which `initialize'` calls directly (no function-table entry). `MustCompile` panics only if its pattern does not compile, and this constant
compiles (Go's `regexp.Compile` returns no error; Go runs it at every start of a program importing grpc,
whatever its environment); it allocates the compiled `*Regexp` and stores it into the variable, which is
not allocated here (every load of it is stuck: the translated `parseHeaderMessageLengthConfig` loads the
three `{h..}`/`{m..}` patterns, on a path no proof takes), so it changes nothing a proof owns.
`messageConfigRegexp_initOk_witness` is its model. (Until 2026-12-15 one axiom, `opaqueInitsOk`, listed the package's
untranslated initializers, goose's names-only `opaque`s: etcd-grove#94.) -/
axiom messageConfigRegexp_initOk [sem : go.Semantics] :
    {{ (True : IProp GF) }} (App (Val messageConfigRegexp.init) (Val #())) {{ RET #(); True }}

/-- **`messageConfigRegexp_initOk` has a model.** The same triple, of the witness body `λ: <>, #()` in place
of the `opaque` `messageConfigRegexp.init`, holds in every instance: interpreting the opaque as the witness
turns the axiom into this theorem. -/
theorem messageConfigRegexp_initOk_witness :
    {{ (True : IProp GF) }} (App (Val (λ: <>, #() : val)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

/-- **The trust boundary: `google_golang_org.grpc.internal.binarylog`'s variable `headerMessageConfigRegexp`'s initializer returns.** Its body is the
`opaque` `headerMessageConfigRegexp.init` (`TrustedCode/google_golang_org/grpc/internal/binarylog.lean`: `headerMessageConfigRegexp = regexp.MustCompile(headerMessageConfigRegexpStr)`, `env_config.go`, the constant `` ^{h(?::(\d+))?;m(?::(\d+))?}$ ``, untranslated), an uninterpreted constant the same in every
semantics instance, which `initialize'` calls directly (no function-table entry). `MustCompile` panics only if its pattern does not compile, and this constant
compiles (Go's `regexp.Compile` returns no error; Go runs it at every start of a program importing grpc,
whatever its environment); it allocates the compiled `*Regexp` and stores it into the variable, which is
not allocated here (every load of it is stuck: the translated `parseHeaderMessageLengthConfig` loads the
three `{h..}`/`{m..}` patterns, on a path no proof takes), so it changes nothing a proof owns.
`headerMessageConfigRegexp_initOk_witness` is its model. (Until 2026-12-15 one axiom, `opaqueInitsOk`, listed the package's
untranslated initializers, goose's names-only `opaque`s: etcd-grove#94.) -/
axiom headerMessageConfigRegexp_initOk [sem : go.Semantics] :
    {{ (True : IProp GF) }} (App (Val headerMessageConfigRegexp.init) (Val #())) {{ RET #(); True }}

/-- **`headerMessageConfigRegexp_initOk` has a model.** The same triple, of the witness body `λ: <>, #()` in place
of the `opaque` `headerMessageConfigRegexp.init`, holds in every instance: interpreting the opaque as the witness
turns the axiom into this theorem. -/
theorem headerMessageConfigRegexp_initOk_witness :
    {{ (True : IProp GF) }} (App (Val (λ: <>, #() : val)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

/-- **The trust boundary: `google_golang_org.grpc.internal.binarylog`'s variable `DefaultSink`'s initializer returns.** Its body is the
`opaque` `DefaultSink.init` (`TrustedCode/google_golang_org/grpc/internal/binarylog.lean`: `DefaultSink Sink = &noopSink{}`, `sink.go`, untranslated), an uninterpreted constant the same in every
semantics instance, which `initialize'` calls directly (no function-table entry). It allocates an empty struct and stores the interface value into the variable: it
cannot panic, and the variable is not allocated, so it changes nothing a proof owns.
`DefaultSink_initOk_witness` is its model. (Until 2026-12-15 one axiom, `opaqueInitsOk`, listed the package's
untranslated initializers, goose's names-only `opaque`s: etcd-grove#94.) -/
axiom DefaultSink_initOk [sem : go.Semantics] :
    {{ (True : IProp GF) }} (App (Val DefaultSink.init) (Val #())) {{ RET #(); True }}

/-- **`DefaultSink_initOk` has a model.** The same triple, of the witness body `λ: <>, #()` in place
of the `opaque` `DefaultSink.init`, holds in every instance: interpreting the opaque as the witness
turns the axiom into this theorem. -/
theorem DefaultSink_initOk_witness :
    {{ (True : IProp GF) }} (App (Val (λ: <>, #() : val)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

end google_golang_org.grpc.internal.binarylog
end opaqueInits

end Perennial
