/-
`json.Marshal` of a `*etcdserverpb.HashKVRequest` (`Spec/encoding/json/MarshalHashKVRequestPtr.lean`; #99,
2026-12-19, after `MarshalHashKVRequestPtrBytes.lean`): the model's `Marshal` dispatches to `JSONModelMarshalPtr`.
-/
module

public import Spec.encoding.json.MarshalHashKVRequestPtr
public import Spec.encoding.json.Codec.Marshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest__JSONModelMarshalPtr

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
variable [pb_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

open go_etcd_io.etcd.api.v3 in
/-- The codec contract of one `json.Marshal(hashReq)` call: the request given back with its JSON. -/
def etcdserverpb.hashKVReqPtrEncJ (l : Loc) (q : DFrac) (v : etcdserverpb.HashKVRequest) :
    models_lab.jsoncodec.JsonCodec GF :=
  { enc := fun _ Ψ => iprop(l ↦{q} v ∗ (l ↦{q} v -∗ Ψ (some (hkvReqJson v.Revision'))))
    dec := fun _ _ _ => iprop(False) }

open go_etcd_io.etcd.api.v3 in
theorem encoding.json.MarshalHashKVRequestPtr.wp_proof
    (wp_Marshal : _root_.Perennial.encoding.json.Marshal.spec (GF := GF) (hG := hG))
    (wp_method : etcdserverpb.HashKVRequest.JSONModelMarshalPtr.spec (GF := GF) (hG := hG)) :
    encoding.json.MarshalHashKVRequestPtr.spec (GF := GF) (hG := hG) := by
  intro l q v
  wp_start_folded as Hl
  have h1 : go.typeSetContains (go.GoType.PointerType etcdserverpb.HashKVRequest.ty)
      _root_.Perennial.encoding.json.modelMarshalerPtr.ty = true := by go_type_set
  wp_apply (wp_Marshal (etcdserverpb.hashKVReqPtrEncJ l q v) (fun _ _ => (W64 0, W64 0)) _
    (fun r => iprop(⌜r = some (hkvReqJson v.Revision')⌝ ∗ l ↦{q} v)))
    $$ [Hl] as %s %err Hret
  · iframe
    isplitr
    · simp only [_root_.Perennial.encoding.json.marshalVia, h1, ↓reduceIte,
        _root_.Perennial.encoding.json.marshalAt]
      unfold etcdserverpb.hashKVReqPtrEncJ; dsimp only
      iintro %Ψ' %Φ' ⟨Hl, Hk⟩ Hpost
      wp_apply (wp_method l l q v) $$ [$Hl] as %s' ⟨Hs, Hcap, Hl⟩
      icases Hpost with ⟨Hok, -⟩
      iapply Hok $$ Hs Hcap
      iapply Hk $$ Hl
    · unfold etcdserverpb.hashKVReqPtrEncJ; dsimp only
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
  · exact absurd Hbs (by simp)

end proof

end EtcdGrove
end Perennial
