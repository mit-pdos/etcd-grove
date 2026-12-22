/-
Proof of `Spec/go_etcd_io/etcd/client/v3/naming/endpoints/endpointManager__List.lean` (#102 item 7, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.endpointManager__List
public import Spec.go_etcd_io.etcd.client.v3.kv__Get
public import Spec.go_etcd_io.etcd.client.v3.WithPrefix
public import Spec.go_etcd_io.etcd.client.v3.WithSerializable
public import Spec.encoding.json.UnmarshalUpdatePtr
public import Proof.go_etcd_io.etcd.client.v3.InvOpLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace naming

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.client.v3.naming go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.endpoints.Assumptions]

theorem endpointManager.List.wp_proof (wp_Prefix : EtcdGrove.WithPrefix.spec (GF := GF) (hG := hG))
    (wp_Ser : EtcdGrove.WithSerializable.spec (GF := GF) (hG := hG))
    (wp_Get : EtcdGrove.kv.Get.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : encoding.json.UnmarshalUpdatePtr.spec (GF := GF) (hG := hG)) :
    endpointManager.List.spec (GF := GF) (hG := hG) := by
  intro m cl api target γ dup ci cd hsz
  wp_start as ⟨Hlt, #Hm, #Hcli, #Hctx, #Hce, #Hlaw⟩
  iunfold isEM at Hm
  icases Hm with ⟨#Hmc, #Hmt⟩
  iunfold namingCli at Hcli
  icases Hcli with ⟨#Hkvf, #Hkv⟩
  wp_auto
  wp_apply wp_Prefix as %f1 #Hf1
  (try wp_auto)
  wp_apply wp_Ser as %f2 #Hf2
  (try wp_auto)
  wp_apply wp_slice_literal (l := [f1, f2])
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨Hosl, -⟩
  ipersist Hosl
  (try wp_auto)
  ihave #Hopts := optsAt_two _ f1 f2 _ _ $$ [$Hosl $Hf1 $Hf2]
  rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Get_unfold.method_unfold]
  wp_pures
  wp_auto
  wp_apply (wp_Get api γ dup ci cd (epDir target) _ epGetOps iprop(True) (fun _ => iprop(True))) $$ [Hlt]
    as %resp %err ⟨Hlt, -, Hout⟩
  · iframe Hlt
    iframe #
    isplitl []
    · iapply optsAt_res $$ Hopts
    isplitl []
    · itrivial
    isplitl []
    · rw [(epGet_base target).2.2]; iapply sortNamesIf_false
    isplitl []
    · ipureintro; exact epGet_ok target
    isplitl []
    · imodintro
      ileft; ipureintro; rfl
    ipureintro; exact hsz
  icases Hout with (⟨%Herr, %mr, %σ, #Hm', #Hpast, %Hσ⟩ | ⟨%Herr, -⟩)
  · subst Herr
    obtain ⟨-, hrng, -, -, -, hlog⟩ := Hσ
    iunfold epLaw at Hlaw
    imod Hlaw $$ %σ Hpast with %Hwf
    have hkvs := epGet_kvs target _ _ _ hrng
    rw [show (withPrefixM (OpFull.getInit (epDir target))).base.rev = W64 0 by
        simp [withPrefixM, OpFull.getInit, OpFull.newOp, OpModel.zero],
      show σ.readRev (W64 0) = σ.rev by simp [KVState.readRev], KVState.at_rev] at hkvs
    replace hkvs : mr.kvs = epKvs target σ.kvs := hkvs
    iunfold rangeRespMsg at Hm'
    icases Hm' with ⟨%Hnn, %hd, %sl, %ps, #Hh, #Hhf, #Hks, #Hsl, #Hms, -, -⟩
    iunfold txn.kvsIs at Hms
    icases Hms with ⟨%Hlen, #Hms⟩
    ihave %Hl := ownSlice_len $$ Hsl
    (try wp_auto)
    wp_apply wp_map_make1 (K := GoString) (V := endpoints.Endpoint) as %mref Hmap
    (try wp_auto)
    ihave HI : (∃ (j : w64) (p1 : Loc), "i" ∷ i_ptr ↦ j ∗ "kv" ∷ kv_ptr ↦ p1 ∗
        "Hmap" ∷ mref ↦$ epMap (mr.kvs.take (sint.nat j)) ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len⌝ : IProp GF) $$ [i kv Hmap]
    · iexists W64 0, _
      iframe
      ipureintro; exact ⟨by word, by word⟩
    wp_for HI
    by_cases Hif : sint.Z j < sint.Z sl.len
    · (try simp only [decide_eq_true Hif]); wp_pures; cleanup_bool_decide
      (try wp_auto); cleanup_bool_decide
      obtain ⟨p, hp⟩ : ∃ p, ps[sint.nat j]? = some p := ⟨_, List.getElem?_eq_getElem (by rw [Hl.1]; word)⟩
      obtain ⟨v, hv⟩ : ∃ v, mr.kvs[sint.nat j]? = some v :=
        ⟨_, List.getElem?_eq_getElem (by rw [← Hlen, Hl.1]; word)⟩
      ihave #Hkvi := Hms $$ %(sint.nat j) %p %v %hp %hv
      iunfold txn.kvIs at Hkvi
      icases Hkvi with ⟨%kSl, %vSl, #Hkf, #HkS, -, -, -, #Hvf, #HvS, -, %Hpn⟩
      obtain ⟨hua, hva⟩ := epDec_eq (Hwf.1 v (by rw [← hkvs]; exact List.mem_of_getElem? hv))
      have htk : mr.kvs.take (sint.nat (j + W64 1)) = mr.kvs.take (sint.nat j) ++ [v] := by
        rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one, hv]; rfl
      rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len from ⟨Hj.1, Hif⟩)]
      wp_apply wp_load_slice_index sl (sint.Z j) ps DFrac.discard p Hj.1 $$ [Hsl] as -
      · iframe #; ipureintro; exact hp
      (try wp_auto)
      ihave #HvS' : vSl ↦*□ internal.updateJson (W8 0) (addrOf v.value) $$ []
      · rw [← hva]; iexact HvS
      wp_apply (wp_Unmarshal vSl DFrac.discard (W8 0) (addrOf v.value) iup_ptr
        (zero_val endpoints.internal.Update) hua rfl) $$ [iup] as ⟨-, iup⟩
      · iframe iup HvS'
      (try wp_auto)
      wp_apply wp_bytes_to_string kSl v.key DFrac.discard $$ [HkS] as -
      · iframe #
      (try wp_auto)
      wp_apply (wp_mapInsert (K := GoString) (V := endpoints.Endpoint)) $$ [$Hmap] as Hmap
      (try wp_auto)
      wp_for_post
      iframe
      iexists j + W64 1, _
      iframe
      rw [htk, epMap_snoc, epOf]
      isplitl [Hmap]
      · iexact Hmap
      ipureintro; word
    · (try simp only [decide_eq_false Hif, Bool.false_eq_true, ↓reduceIte]); wp_pures
      cleanup_bool_decide; (try wp_auto); cleanup_bool_decide
      have hall : mr.kvs.take (sint.nat j) = mr.kvs := List.take_of_length_le (by rw [← Hlen, Hl.1]; word)
      rw [hall, hkvs]
      iapply HΦ
      iframe Hlt
      ileft
      isplitr
      · ipureintro; rfl
      iexists σ
      iframe Hpast Hmap
      ipureintro; exact ⟨hlog, Hwf⟩
  · obtain ⟨Hne, Hnull⟩ := Herr
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright
      ipureintro; exact ⟨by simp, rfl⟩

end proof

end naming
end EtcdGrove
end Perennial
