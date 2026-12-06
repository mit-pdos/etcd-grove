/-
`json.Unmarshal` into a `*etcdserverpb.HashKVRequest` (`Spec/encoding/json/UnmarshalHashKVRequestPtr.lean`):
the encoding/json model's `Unmarshal` (proved, `Codec/Unmarshal`, its first route) dispatches a
`*HashKVRequest` to its generated `JSONModelUnmarshal` (`unmarshalVia`: the pointer type has that
method), under the contract `hkvJ p v` (a `*HashKVRequest` `p` holding `v`, the outcome once `*p` holds
the decoding), which the total `JSONModelUnmarshal` meets; the scanner's contract `scanOk JsonScan.scanF`
is a hypothesis (linked: `jsoncodec.scanOk_scanF`). #85 hashkv2, 2026-12-04.
-/
module

public import Spec.encoding.json.UnmarshalHashKVRequestPtr
public import Spec.encoding.json.Codec.Unmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest__JSONModelUnmarshal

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
/-- What decoding into `*p` (holding `v`) leaves, given the bytes: `validL` and the decoded `Revision`,
the outcome `ok` the decoding's (no error recorded). -/
def etcdserverpb.hkvPost (p : Loc) (v : etcdserverpb.HashKVRequest) (bs : List w8) (ok : Bool) :
    IProp GF :=
  iprop(⌜models_lab.jsoncodec.validL bs ∧
      (ok = true ↔ (etcdserverpb.hkvDecode v.Revision' bs).err = false)⌝ ∗
    p ↦ { v with Revision' := (etcdserverpb.hkvDecode v.Revision' bs).rev })

open go_etcd_io.etcd.api.v3 in
/-- The codec contract of one `json.Unmarshal(data, p)` into the `HashKVRequest` `v`. -/
def etcdserverpb.hkvJ (p : Loc) (v : etcdserverpb.HashKVRequest) :
    models_lab.jsoncodec.JsonCodec GF :=
  { enc := fun _ _ => iprop(False)
    dec := fun bs _ Ψ => iprop(p ↦ v ∗ (∀ ok, etcdserverpb.hkvPost p v bs ok -∗ Ψ ok)) }

theorem etcdserverpb.len63 (data : GoSlice) (bs : List w8)
    (h : bs.length = sint.nat data.len ∧ 0 ≤ sint.Z data.len) : bs.length < 2 ^ 63 := by
  have := h.1; have := h.2
  have : sint.nat data.len < 2 ^ 63 := by word
  omega

open go_etcd_io.etcd.api.v3 in
theorem encoding.json.UnmarshalHashKVRequestPtr.wp_proof
    (wp_Unmarshal : _root_.Perennial.encoding.json.Unmarshal.spec (GF := GF) (hG := hG))
    (wp_method : etcdserverpb.HashKVRequest.JSONModelUnmarshal.spec (GF := GF) (hG := hG))
    (hscan : ⊢ models_lab.jsoncodec.scanOk (GF := GF) JsonScan.scanF models_lab.jsoncodec.scanFn) :
    encoding.json.UnmarshalHashKVRequestPtr.spec (GF := GF) (hG := hG) := by
  intro sl dq bs p v
  wp_start_folded as ⟨Hsl, Hp⟩
  have h1 : go.typeSetContains (go.GoType.PointerType etcdserverpb.HashKVRequest.ty)
      _root_.Perennial.encoding.json.modelUnmarshaler.ty = true := by go_type_set
  ihave %Hlen := ownSlice_len $$ Hsl
  have hl63 := etcdserverpb.len63 sl bs Hlen
  wp_apply (wp_Unmarshal.1 (etcdserverpb.hkvJ p v) JsonScan.scanF sl dq bs
    (interface.mkOk (go.GoType.PointerType etcdserverpb.HashKVRequest.ty) #p)
    (fun ok => etcdserverpb.hkvPost p v bs ok)) $$ [Hsl Hp]
    as %err ⟨Hsl, Hret⟩
  · iframe
    isplitr [Hp]
    · simp only [_root_.Perennial.encoding.json.unmarshalVia, interface.mkOk, h1, ↓reduceIte]
      isplitr
      · iapply hscan
      unfold _root_.Perennial.encoding.json.unmarshalAt
      iintro %data %dq' %bs' %Ψ %Φ' Hd Hdec Hk
      unfold etcdserverpb.hkvJ; dsimp only
      icases Hdec with ⟨Hp, Hpost⟩
      ihave %Hlen' := ownSlice_len $$ Hd
      have hl63' := etcdserverpb.len63 data bs' Hlen'
      wp_apply (wp_method p data dq' bs' p v) $$ [$Hd $Hp] as %err' ⟨Hd, Hres⟩
      iapply Hk $$ Hd
      icases Hres with (⟨%Hbad, Hp⟩ | ⟨%Hok, Hp⟩)
      · iright
        isplitr
        · ipureintro
          exact ⟨fun hv => Hbad.1 ((etcdserverpb.validL_iff_jsonValid bs' hl63').mpr hv), Hbad.2⟩
        iframe
      · ileft
        isplitr
        · ipureintro; exact (etcdserverpb.validL_iff_jsonValid bs' hl63').mp Hok.1
        iexists !(etcdserverpb.hkvDecode v.Revision' bs').err
        isplitr
        · ipureintro
          rw [Hok.2]; cases (etcdserverpb.hkvDecode v.Revision' bs').err <;> simp
        iapply Hpost
        iunfold etcdserverpb.hkvPost
        iframe
        ipureintro
        refine ⟨Hok.1, ?_⟩
        cases (etcdserverpb.hkvDecode v.Revision' bs').err <;> simp
    · unfold etcdserverpb.hkvJ; dsimp only
      iframe
      iintro %ok Hpost
      iexact Hpost
  unfold _root_.Perennial.encoding.json.unmarshalRet
  icases Hret with (⟨%Hv, %ok, %Hok, Hpost⟩ | ⟨%Hbad, Hdec⟩)
  · iunfold etcdserverpb.hkvPost at Hpost
    icases Hpost with ⟨%Hpo, Hp⟩
    iapply HΦ
    iframe Hsl
    iright
    iframe Hp
    ipureintro
    exact ⟨Hpo.1, Hok.trans Hpo.2⟩
  · unfold etcdserverpb.hkvJ; dsimp only
    icases Hdec with ⟨Hp, -⟩
    iapply HΦ
    iframe Hsl
    ileft
    iframe Hp
    ipureintro
    exact ⟨fun hv => Hbad.1 ((etcdserverpb.validL_iff_jsonValid bs hl63).mp hv), Hbad.2⟩

end proof

end EtcdGrove
end Perennial
