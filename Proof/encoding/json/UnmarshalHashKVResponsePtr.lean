/-
`json.Unmarshal` into a fresh `*etcdserverpb.HashKVResponse` at the handler's bytes `hkvJson x`
(`Spec/encoding/json/UnmarshalHashKVResponsePtr.lean`): the encoding/json model's `Unmarshal` (proved,
`Codec/Unmarshal`, its first route) dispatches a `*HashKVResponse` to its generated `JSONModelUnmarshal`
(`unmarshalVia`), under the contract `hkvRespJ p x` (the bytes are `hkvJson x`, `*p` is zero; the outcome
no error and the decoded answer `x`); the bytes are valid (`hkvR.hkvJson_validL`) and the generated
decoder reads them back (`hkvR.hrDec_hkvJson`, `HashKVRespJsonRT.lean`). The scanner's contract
`scanOk JsonScan.scanF` is a hypothesis (linked: `jsoncodec.scanOk_scanF`). #99 helper "http", 2026-12-19.
-/
module

public import Spec.encoding.json.UnmarshalHashKVResponsePtr
public import Spec.encoding.json.Codec.Unmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__JSONModelUnmarshal
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVRespJsonRT

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [json_sem : encoding.json.Assumptions]
variable [pb_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

open go_etcd_io.etcd.api.v3 in
/-- What decoding `hkvJson x` into the zero `*p` leaves: no error, a `Header` allocated, the answer `x`. -/
def etcdserverpb.hkvRespPost (p : Loc) (x : HkvAnsM) (ok : Bool) : IProp GF :=
  iprop(⌜ok = true⌝ ∗ ∃ (v : etcdserverpb.HashKVResponse) (h : etcdserverpb.ResponseHeader),
    p ↦ v ∗ v.Header' ↦ h ∗ ⌜v.Header' ≠ null ∧ hkvAnsOf v h = x⌝)

open go_etcd_io.etcd.api.v3 in
/-- The codec contract of one `json.Unmarshal(hkvJson x, p)` into the zero `HashKVResponse` `*p`. -/
def etcdserverpb.hkvRespJ (p : Loc) (x : HkvAnsM) : models_lab.jsoncodec.JsonCodec GF :=
  { enc := fun _ _ => iprop(False)
    dec := fun bs _ Ψ => iprop(⌜bs = hkvJson x⌝ ∗ p ↦ (zero_val etcdserverpb.HashKVResponse) ∗
      (∀ ok, etcdserverpb.hkvRespPost p x ok -∗ Ψ ok)) }

open go_etcd_io.etcd.api.v3 in
theorem encoding.json.UnmarshalHashKVResponsePtr.wp_proof
    (wp_Unmarshal : _root_.Perennial.encoding.json.Unmarshal.spec (GF := GF) (hG := hG))
    (wp_method : etcdserverpb.HashKVResponse.JSONModelUnmarshal.spec (GF := GF) (hG := hG))
    (hscan : ⊢ models_lab.jsoncodec.scanOk (GF := GF) JsonScan.scanF models_lab.jsoncodec.scanFn) :
    encoding.json.UnmarshalHashKVResponsePtr.spec (GF := GF) (hG := hG) := by
  intro sl dq x p
  wp_start_folded as ⟨Hsl, Hp⟩
  have h1 : go.typeSetContains (go.GoType.PointerType etcdserverpb.HashKVResponse.ty)
      _root_.Perennial.encoding.json.modelUnmarshaler.ty = true := by go_type_set
  have hv := hkvR.hkvJson_validL x
  have hd := hkvR.hrDec_hkvJson x
  ihave %Hlen := ownSlice_len $$ Hsl
  have hl63 : (hkvJson x).length < 2 ^ 63 := by
    have := Hlen.1; have := Hlen.2
    have : sint.nat sl.len < 2 ^ 63 := by word
    omega
  have hjv := (etcdserverpb.validL_iff_jsonValid (hkvJson x) hl63).mp hv
  wp_apply (wp_Unmarshal.1 (etcdserverpb.hkvRespJ p x) JsonScan.scanF sl dq (hkvJson x)
    (interface.mkOk (go.GoType.PointerType etcdserverpb.HashKVResponse.ty) #p)
    (fun ok => etcdserverpb.hkvRespPost p x ok)) $$ [Hsl Hp]
    as %err ⟨Hsl, Hret⟩
  · iframe
    isplitr [Hp]
    · simp only [_root_.Perennial.encoding.json.unmarshalVia, interface.mkOk, h1, ↓reduceIte]
      isplitr
      · iapply hscan
      unfold _root_.Perennial.encoding.json.unmarshalAt
      iintro %data %dq' %bs' %Ψ %Φ' Hd Hdec Hk
      unfold etcdserverpb.hkvRespJ; dsimp only
      icases Hdec with ⟨%Hbs, Hp, Hpost⟩
      subst Hbs
      wp_apply (wp_method p data dq' (hkvJson x) p (zero_val etcdserverpb.HashKVResponse) none _ _ hd)
        $$ [$Hd $Hp] as %err' ⟨Hd, Hres⟩
      · iunfold etcdserverpb.hdrOwn
        ipureintro; rfl
      iapply Hk $$ Hd
      icases Hres with (⟨%Hbad, -, -⟩ | ⟨%Hok, %hp, Hp, Hh⟩)
      · exact absurd hv Hbad.1
      ileft
      isplitr
      · ipureintro; exact hjv
      iexists true
      isplitr
      · ipureintro; simpa using Hok.2
      iapply Hpost
      iunfold etcdserverpb.hkvRespPost
      iunfold etcdserverpb.hdrOwn at Hh
      ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hh
      isplitr
      · ipureintro; rfl
      iexists _, hkvR.hdrRes x.cur (zero_val etcdserverpb.ResponseHeader)
      isplitl [Hp]
      · iexact Hp
      simp only []
      iframe
      ipureintro
      refine ⟨Hnn, ?_⟩
      unfold hkvAnsOf
      simp only [hkvR.hdrRes_rev]
    · unfold etcdserverpb.hkvRespJ; dsimp only
      iframe
      isplitr
      · ipureintro; rfl
      iintro %ok Hpost
      iexact Hpost
  unfold _root_.Perennial.encoding.json.unmarshalRet
  icases Hret with (⟨%Hv, %ok, %Hok, Hpost⟩ | ⟨%Hbad, -⟩)
  · iunfold etcdserverpb.hkvRespPost at Hpost
    icases Hpost with ⟨%Hokt, %v, %h, Hp, Hh, %Hvh⟩
    iapply HΦ
    iframe
    ipureintro
    exact ⟨Hok.mpr Hokt, Hvh⟩
  · exact absurd hjv Hbad.1

end proof

end EtcdGrove
end Perennial
