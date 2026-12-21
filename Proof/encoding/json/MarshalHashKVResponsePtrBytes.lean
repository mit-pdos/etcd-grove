/-
`json.Marshal` of a `*etcdserverpb.HashKVResponse`, its bytes stated (`Spec/encoding/json/MarshalHashKVResponsePtrBytes.lean`;
#99, 2026-12-19, after #85's `MarshalHashKVResponsePtr.lean`): the encoding/json model's `Marshal` dispatches a `*HashKVResponse` to its
`JSONModelMarshalPtr` (`marshalVia`: `*HashKVResponse` has that method).
-/
module

public import Spec.encoding.json.MarshalHashKVResponsePtrBytes
public import Spec.encoding.json.MarshalHashKVResponsePtr
public import Spec.encoding.json.Codec.Marshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__JSONModelMarshalPtr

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
/-- The codec contract of one `json.Marshal(resp)` call, its bytes stated: the response and its header,
given back with the response's JSON. -/
def etcdserverpb.hashKVRespPtrEncJB (l : Loc) (q : DFrac) (v : etcdserverpb.HashKVResponse)
    (qh : DFrac) (h : etcdserverpb.ResponseHeader) : models_lab.jsoncodec.JsonCodec GF :=
  { enc := fun _ Ψ => iprop(l ↦{q} v ∗ v.Header' ↦{qh} h ∗
      (l ↦{q} v -∗ v.Header' ↦{qh} h -∗ Ψ (some (hkvRespJsonV v h))))
    dec := fun _ _ _ => iprop(False) }

open go_etcd_io.etcd.api.v3 in
theorem encoding.json.MarshalHashKVResponsePtr.wp_proofBytes
    (wp_Marshal : _root_.Perennial.encoding.json.Marshal.spec (GF := GF) (hG := hG))
    (wp_method : etcdserverpb.HashKVResponse.JSONModelMarshalPtr.spec (GF := GF) (hG := hG)) :
    encoding.json.MarshalHashKVResponsePtr.specBytes (GF := GF) (hG := hG) := by
  intro l q v qh h
  wp_start_folded as ⟨Hl, Hh⟩
  have h1 : go.typeSetContains (go.GoType.PointerType etcdserverpb.HashKVResponse.ty)
      _root_.Perennial.encoding.json.modelMarshalerPtr.ty = true := by go_type_set
  wp_apply (wp_Marshal (etcdserverpb.hashKVRespPtrEncJB l q v qh h) (fun _ _ => (W64 0, W64 0)) _
    (fun r => iprop(⌜r = some (hkvRespJsonV v h)⌝ ∗ l ↦{q} v ∗ v.Header' ↦{qh} h)))
    $$ [Hl Hh] as %s %err Hret
  · iframe
    isplitr
    · simp only [_root_.Perennial.encoding.json.marshalVia, h1, ↓reduceIte,
        _root_.Perennial.encoding.json.marshalAt]
      unfold etcdserverpb.hashKVRespPtrEncJB; dsimp only
      iintro %Ψ' %Φ' ⟨Hl, Hh, Hk⟩ Hpost
      wp_apply (wp_method l l q v qh h) $$ [$Hl $Hh] as %s' ⟨Hs, Hcap, Hl, Hh⟩
      icases Hpost with ⟨Hok, -⟩
      iapply Hok $$ Hs Hcap
      iapply Hk $$ Hl Hh
    · unfold etcdserverpb.hashKVRespPtrEncJB; dsimp only
      iframe
      iintro Hl Hh
      iframe
      ipureintro; rfl
  unfold _root_.Perennial.encoding.json.marshalRet
  icases Hret with (⟨%Herr, %bs, Hs, Hcap, %Hbs, Hl, Hh⟩ | ⟨%Herr, %Hbs, -, -⟩)
  · subst Herr
    cases Hbs
    iapply HΦ
    iframe
  · exact absurd Hbs (by simp)

end proof

end EtcdGrove
end Perennial
