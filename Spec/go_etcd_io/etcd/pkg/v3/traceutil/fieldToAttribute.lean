/-
`traceutil.fieldToAttribute` (`trace.go`, etcd-io/etcd#22774: a field as an otel attribute). Lean-first
(no Rocq counterpart); pr-nocrash/etcd-22774 (2026-11-27).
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

/-- `fieldToAttribute(f)` of a field whose value is formattable (`traceutil.fieldsWf`): it returns an
attribute (the value's own kind for a `string`, `bool`, `int`, `int64` or `uint64`, else its `%v`
string). -/
abbrev traceutil.fieldToAttribute.spec : Prop :=
  ∀ (f : traceutil.Field),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.traceutil ∗ ⌜traceutil.fieldsWf [f]⌝ }}
    (App (Val (@! go_etcd_io.etcd.pkg.v3.traceutil.fieldToAttribute)) (Val #f))
  {{ (kv : go_opentelemetry_io.otel.«attribute».KeyValue), RET #kv; True }}

end spec

end EtcdGrove
end Perennial
