/-
`metadata.MD.Set` (grpc, `metadata/metadata.go:189`): proved over grpc's translated body (pinEb,
2026-12-16; until then names-only). Stated in the pointer form, as Goose calls it on a variable
(etcd's client: `copied.Set(k, v)` in `withVersion` and `WithRequireLeader`). Lean-first.
-/
module

public import Proof.google_golang_org.grpc.metadata.Outgoing

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.grpc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `l.Set(k, vals...)` (`l` a `*MD` holding the map `md`; a key with no upper-case letter, which grpc's
`strings.ToLower` leaves unchanged; `vals` not empty): `md[k] = vals` (grpc returns at once on no values). -/
abbrev metadata.MD.Set.spec : Prop :=
  ∀ (l : Loc) (dl : DFrac) (md : GoMap) (m : GMap GoString GoSlice) (k : GoString) (vals : GoSlice)
    (dq : DFrac) (vs : List GoString),
  metadata.lowerKey k → vs ≠ [] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.metadata ∗ l ↦{dl} md ∗
      md ↦$ m ∗ vals ↦*{dq} vs }}
    (App (App (Val (l @!! go.GoType.PointerType google_golang_org.grpc.metadata.MD.ty @!! go!"Set"))
      (Val #k)) (Val #vals))
  {{ RET #(); l ↦{dl} md ∗ md ↦$ (<[k := vals]> m) ∗ vals ↦*{dq} vs }}

end spec

end EtcdGrove
end Perennial
