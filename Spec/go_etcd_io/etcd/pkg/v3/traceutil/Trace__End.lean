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

/-- `t.End()` of an owned trace: it returns (it ends the trace's span, otel's, when the trace is not
empty and the span not nil); the trace kept. -/
abbrev traceutil.Trace.End.spec : Prop :=
  ∀ (t : Loc) (e : Bool),
  {{ traceutil.ownTrace (GF := GF) t e }}
    (App (Val (t @!! go.GoType.PointerType go_etcd_io.etcd.pkg.v3.traceutil.Trace.ty @!! go!"End")) (Val #()))
  {{ RET #(); traceutil.ownTrace t e }}

end spec

end EtcdGrove
end Perennial
