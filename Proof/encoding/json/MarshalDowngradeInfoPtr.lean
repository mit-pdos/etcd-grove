/-
`json.Marshal` of a `*version.DowngradeInfo` (`Spec/encoding/json/MarshalDowngradeInfoPtr.lean`; cluster-writers,
2026-12-08): the encoding/json model's `Marshal` dispatches a `*DowngradeInfo` to its
`JSONModelMarshalPtr` (`marshalVia`: `*DowngradeInfo` has that method), whose proof gives the bytes
`version.downgradeJson`.
-/
module

public import Spec.encoding.json.MarshalDowngradeInfoPtr
public import Spec.encoding.json.Codec.Marshal
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo__JSONModelMarshalPtr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [json_sem : encoding.json.Assumptions]
variable [ver_sem : go_etcd_io.etcd.server.v3.etcdserver.version.Assumptions]

open go_etcd_io.etcd.server.v3.etcdserver in
/-- The codec contract of one `json.Marshal(downgrade)` call: the record, given back with the bytes
`downgradeJson v`. -/
def version.downgradePtrEncJ (l : Loc) (q : DFrac) (v : version.DowngradeInfo) :
    models_lab.jsoncodec.JsonCodec GF :=
  { enc := fun _ Ψ => iprop(l ↦{q} v ∗ (l ↦{q} v -∗ Ψ (some (version.downgradeJson v))))
    dec := fun _ _ _ => iprop(False) }

open go_etcd_io.etcd.server.v3.etcdserver in
theorem encoding.json.MarshalDowngradeInfoPtr.wp_proof
    (wp_Marshal : _root_.Perennial.encoding.json.Marshal.spec (GF := GF) (hG := hG))
    (wp_method : version.DowngradeInfo.JSONModelMarshalPtr.spec (GF := GF) (hG := hG)) :
    encoding.json.MarshalDowngradeInfoPtr.spec (GF := GF) (hG := hG) := by
  intro l q v
  wp_start_folded as Hl
  have h1 : go.typeSetContains (go.GoType.PointerType version.DowngradeInfo.ty)
      _root_.Perennial.encoding.json.modelMarshalerPtr.ty = true := by go_type_set
  wp_apply (wp_Marshal (version.downgradePtrEncJ l q v) (fun _ _ => (W64 0, W64 0)) _
    (fun r => iprop(⌜r = some (version.downgradeJson v)⌝ ∗ l ↦{q} v)))
    $$ [Hl] as %s %err Hret
  · iframe
    isplitr
    · simp only [_root_.Perennial.encoding.json.marshalVia, h1, ↓reduceIte,
        _root_.Perennial.encoding.json.marshalAt]
      unfold version.downgradePtrEncJ; dsimp only
      iintro %Ψ' %Φ' ⟨Hl, Hk⟩ Hpost
      wp_apply (wp_method l l q v) $$ [$Hl] as %s' ⟨Hs, Hcap, Hl⟩
      icases Hpost with ⟨Hok, -⟩
      iapply Hok $$ Hs Hcap
      iapply Hk $$ Hl
    · unfold version.downgradePtrEncJ; dsimp only
      iframe
      iintro Hl
      iframe
      ipureintro; rfl
  unfold _root_.Perennial.encoding.json.marshalRet
  icases Hret with (⟨%Herr, %bs, Hs, Hcap, %Hbs, Hl⟩ | ⟨%Herr, %Hbs, -⟩)
  · subst Herr
    cases Hbs
    iapply HΦ
    iframe
  · cases Hbs

end proof

end EtcdGrove
end Perennial
