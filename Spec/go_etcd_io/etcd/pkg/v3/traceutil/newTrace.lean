/-
`traceutil.newTrace` (`trace.go`: a trace of the operation, its fields, started now). Lean-first (no Rocq counterpart); unit P1b (2026-10-14): the trace owned (`ownTrace`,
`notes/decisions.md`, "Traces on the request path").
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

/-- `newTrace(op, lg, span, fields...)`, the fields owned, the logger nil or a zap logger (premise fixes 6:
the trace logs through it when not nil, `LogWithStepThreshold`), the span nil or otel's
(pr-nocrash/etcd-22774, etcd-io/etcd#22774's span argument): a fresh trace, owned, keeping them. -/
abbrev traceutil.newTrace.spec : Prop :=
  ∀ (op : GoString) (lg : Loc) (span : GoInterface) (fields : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.traceutil ∗ traceutil.ownFields fields ∗
      zapLoggerOrNil lg ∗ ⌜traceutil.spanOk span⌝ }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.pkg.v3.traceutil.newTrace)) (Val #op)) (Val #lg))
      (Val #span)) (Val #fields))
  {{ (t : Loc), RET #t; ⌜t ≠ null⌝ ∗ traceutil.ownTrace t false }}

end spec

end EtcdGrove
end Perennial
