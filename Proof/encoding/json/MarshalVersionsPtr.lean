/-
`json.Marshal` of a `*version.Versions` (`Spec/encoding/json/MarshalVersionsPtr.lean`; #85,
2026-12-04): the encoding/json model's `Marshal` dispatches a `*Versions` to its
`JSONModelMarshalPtr` (`marshalVia`: `*Versions` has that method), whose proof gives the bytes
`version.versionsJson`.
-/
module

public import Spec.encoding.json.MarshalVersionsPtr
public import Spec.encoding.json.Codec.Marshal
public import Spec.go_etcd_io.etcd.api.v3.version.Versions__JSONModelMarshalPtr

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
variable [ver_sem : go_etcd_io.etcd.api.v3.version.Assumptions]

open go_etcd_io.etcd.api.v3 in
/-- The codec contract of one `json.Marshal(&vs)` call: the record, given back with the bytes
`versionsJson v`. -/
def version.versionsPtrEncJ (l : Loc) (q : DFrac) (v : version.Versions) :
    models_lab.jsoncodec.JsonCodec GF :=
  { enc := fun _ Ψ => iprop(l ↦{q} v ∗ (l ↦{q} v -∗ Ψ (some (version.versionsJson v))))
    dec := fun _ _ _ => iprop(False) }

open go_etcd_io.etcd.api.v3 in
theorem encoding.json.MarshalVersionsPtr.wp_proof
    (wp_Marshal : _root_.Perennial.encoding.json.Marshal.spec (GF := GF) (hG := hG))
    (wp_method : version.Versions.JSONModelMarshalPtr.spec (GF := GF) (hG := hG)) :
    encoding.json.MarshalVersionsPtr.spec (GF := GF) (hG := hG) := by
  intro l q v
  wp_start_folded as Hl
  have h1 : go.typeSetContains (go.GoType.PointerType version.Versions.ty)
      _root_.Perennial.encoding.json.modelMarshalerPtr.ty = true := by go_type_set
  wp_apply (wp_Marshal (version.versionsPtrEncJ l q v) (fun _ _ => (W64 0, W64 0)) _
    (fun r => iprop(⌜r = some (version.versionsJson v)⌝ ∗ l ↦{q} v)))
    $$ [Hl] as %s %err Hret
  · iframe
    isplitr
    · simp only [_root_.Perennial.encoding.json.marshalVia, h1, ↓reduceIte,
        _root_.Perennial.encoding.json.marshalAt]
      unfold version.versionsPtrEncJ; dsimp only
      iintro %Ψ' %Φ' ⟨Hl, Hk⟩ Hpost
      wp_apply (wp_method l l q v) $$ [$Hl] as %s' ⟨Hs, Hcap, Hl⟩
      icases Hpost with ⟨Hok, -⟩
      iapply Hok $$ Hs Hcap
      iapply Hk $$ Hl
    · unfold version.versionsPtrEncJ; dsimp only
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
