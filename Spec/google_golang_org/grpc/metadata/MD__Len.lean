/-
`metadata.MD.Len` (grpc, `metadata/metadata.go`): `len(md)`. Called, as Goose calls a value-receiver
method on a variable, through a `*MD` `l` holding the map `md`; `md` is `nil` (no entries) or a map the
caller holds at any fraction. The server stream's `SendHeader`, `SetHeader` and `SetTrailer` call it
(the grpc model's `model_transport.go`; #81 stage A11). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.grpc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `l.Len()` (`l` a `*MD`, at any fraction, holding `md`): the number of `md`'s entries, `0` for a
`nil` `md`. -/
abbrev metadata.MD.Len.spec : Prop :=
  ∀ (l : Loc) (dl : DFrac) (md : GoMap) (m : GMap GoString GoSlice) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.metadata ∗ l ↦{dl} md ∗
      (⌜md = map.nil ∧ m = ∅⌝ ∨ md ↦${dq} m) }}
    (App (Val (l @!! go.GoType.PointerType google_golang_org.grpc.metadata.MD.ty @!! go!"Len"))
      (Val #()))
  {{ RET #(W64 (GMap.size m)); l ↦{dl} md ∗ (⌜md = map.nil ∧ m = ∅⌝ ∨ md ↦${dq} m) }}

end spec

end EtcdGrove
end Perennial
