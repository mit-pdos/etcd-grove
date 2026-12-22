/-
`json.Unmarshal` into a fresh `*version.Versions` (`Spec/encoding/json/UnmarshalVersionsPtr.lean`): the
encoding/json model's `Unmarshal` (`Codec/Unmarshal`, its first route) dispatches a `*Versions` to its generated
`JSONModelUnmarshal` (`unmarshalVia`: the pointer type has that method), under the contract `unmJ p v` (a
`*Versions` `p` holding `v`, the outcome once `*p` holds the decoding), which the total `JSONModelUnmarshal` meets;
the decoding of a member's answer is `version.verDecode_body` (`JsonRT.lean`). The scanner's contract
`scanOk JsonScan.scanF` is a hypothesis (linked: `jsoncodec.scanOk_scanF`). #102 item 11, 2026-12-22.
-/
module

public import Spec.encoding.json.UnmarshalVersionsPtr
public import Spec.encoding.json.Codec.Unmarshal
public import Proof.go_etcd_io.etcd.api.v3.version.JsonRT
public import Net.Proof.models_lab.jsoncodec.ScanString
public import Spec.go_etcd_io.etcd.api.v3.version.Versions__JSONModelUnmarshal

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
variable [pb_sem : go_etcd_io.etcd.api.v3.version.Assumptions]

open go_etcd_io.etcd.api.v3 in
/-- What decoding into `*p` (holding `v`) leaves, given the bytes: `validL` and the decoded `Versions`,
the outcome `ok` the decoding's (no error recorded). -/
private def version.unmPost (p : Loc) (v : version.Versions) (bs : List w8) (ok : Bool) :
    IProp GF :=
  iprop(⌜models_lab.jsoncodec.validL bs ∧
      (ok = true ↔ (version.verDecode v bs).err = false)⌝ ∗
    p ↦ (version.verDecode v bs).v)

open go_etcd_io.etcd.api.v3 in
/-- The codec contract of one `json.Unmarshal(data, p)` into the `Versions` `v`. -/
private def version.unmJ (p : Loc) (v : version.Versions) :
    models_lab.jsoncodec.JsonCodec GF :=
  { enc := fun _ _ => iprop(False)
    dec := fun bs _ Ψ => iprop(p ↦ v ∗ (∀ ok, version.unmPost p v bs ok -∗ Ψ ok)) }

open go_etcd_io.etcd.api.v3 in
theorem encoding.json.UnmarshalVersionsPtr.wp_proof
    (wp_Unmarshal : _root_.Perennial.encoding.json.Unmarshal.spec (GF := GF) (hG := hG))
    (wp_method : version.Versions.JSONModelUnmarshal.spec (GF := GF) (hG := hG))
    (hscan : ⊢ models_lab.jsoncodec.scanOk (GF := GF) JsonScan.scanF models_lab.jsoncodec.scanFn) :
    encoding.json.UnmarshalVersionsPtr.spec (GF := GF) (hG := hG) := by
  intro sl dq bs p
  generalize hv0 : zero_val version.Versions = v
  wp_start_folded as ⟨Hsl, Hp⟩
  have h1 : go.typeSetContains (go.GoType.PointerType version.Versions.ty)
      _root_.Perennial.encoding.json.modelUnmarshaler.ty = true := by go_type_set
  ihave %Hlen := ownSlice_len $$ Hsl
  have hl63 := models_lab.jsoncodec.len_lt sl bs Hlen
  wp_apply (wp_Unmarshal.1 (version.unmJ p v) JsonScan.scanF sl dq bs
    (interface.mkOk (go.GoType.PointerType version.Versions.ty) #p)
    (fun ok => version.unmPost p v bs ok)) $$ [Hsl Hp]
    as %err ⟨Hsl, Hret⟩
  · iframe
    isplitr [Hp]
    · simp only [_root_.Perennial.encoding.json.unmarshalVia, interface.mkOk, h1, ↓reduceIte]
      isplitr
      · iapply hscan
      unfold _root_.Perennial.encoding.json.unmarshalAt
      iintro %data %dq' %bs' %Ψ %Φ' Hd Hdec Hk
      unfold version.unmJ; dsimp only
      icases Hdec with ⟨Hp, Hpost⟩
      ihave %Hlen' := ownSlice_len $$ Hd
      have hl63' := models_lab.jsoncodec.len_lt data bs' Hlen'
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
        iexists !(version.verDecode v bs').err
        isplitr
        · ipureintro
          rw [Hok.2]; cases (version.verDecode v bs').err <;> simp
        iapply Hpost
        iunfold version.unmPost
        iframe
        ipureintro
        refine ⟨Hok.1, ?_⟩
        cases (version.verDecode v bs').err <;> simp
    · unfold version.unmJ; dsimp only
      iframe
      iintro %ok Hpost
      iexact Hpost
  unfold _root_.Perennial.encoding.json.unmarshalRet
  icases Hret with (⟨%Hv, %ok, %Hok, Hpost⟩ | ⟨%Hbad, Hdec⟩)
  · iunfold version.unmPost at Hpost
    icases Hpost with ⟨%Hpo, Hp⟩
    iapply HΦ
    iframe Hsl
    iexists (version.verDecode v bs).v
    iframe Hp
    ipureintro
    intro hn w hpw hw
    subst hv0
    exact version.verDecode_body Hpo.1 (Hpo.2.mp (Hok.mp hn)) hpw hw
  · unfold version.unmJ; dsimp only
    icases Hdec with ⟨Hp, -⟩
    iapply HΦ
    iframe Hsl
    iexists v
    iframe Hp
    ipureintro
    exact fun hn => absurd hn Hbad.2

end proof

end EtcdGrove
end Perennial
