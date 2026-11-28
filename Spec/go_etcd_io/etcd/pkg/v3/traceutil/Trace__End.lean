/-
`(*traceutil.Trace).End` (`trace.go`, etcd-io/etcd#22774: ends the trace's span). Lean-first (no Rocq
counterpart); pr-nocrash/etcd-22774 (2026-11-27).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.Defs
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI _root_.Perennial.go_etcd_io.etcd.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.traceutil.Assumptions]

/-- `t.End()` of a trace whose struct is held, at any fraction (it reads the trace's `isEmpty` and `span`; a trace
logged by `LogIfLong` is no longer owned whole, `logInfo`'s post, but still held): it returns (it
ends the trace's span, otel's, when the trace is not empty and the span not nil); the struct
kept. An owned trace gives it (`traceutil.ownTrace_split_end`). -/
abbrev traceutil.Trace.End.spec : Prop :=
  ∀ (t : Loc) (v : go_etcd_io.etcd.pkg.v3.traceutil.Trace) (dq : DFrac),
  {{ (t ↦{dq} v : IProp GF) ∗ ⌜traceutil.spanOk v.span'⌝ }}
    (App (Val (t @!! go.GoType.PointerType go_etcd_io.etcd.pkg.v3.traceutil.Trace.ty @!! go!"End")) (Val #()))
  {{ RET #(); t ↦{dq} v }}

end spec

end EtcdGrove
end Perennial
