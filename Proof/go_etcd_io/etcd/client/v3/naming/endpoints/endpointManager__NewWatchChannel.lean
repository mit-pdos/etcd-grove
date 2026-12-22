/-
Proof of `Spec/go_etcd_io/etcd/client/v3/naming/endpoints/endpointManager__NewWatchChannel.lean` (#102 item 7, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.endpointManager__NewWatchChannel
public import Spec.go_etcd_io.etcd.client.v3.kv__Get
public import Spec.go_etcd_io.etcd.client.v3.WithPrefix
public import Spec.go_etcd_io.etcd.client.v3.WithSerializable
public import Spec.encoding.json.UnmarshalUpdatePtr
public import Spec.go_etcd_io.etcd.client.v3.Client__GetLogger
public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.endpointManager__watch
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

theorem endpointManager.NewWatchChannel.wp_proof (wp_Prefix : EtcdGrove.WithPrefix.spec (GF := GF) (hG := hG))
    (wp_Ser : EtcdGrove.WithSerializable.spec (GF := GF) (hG := hG))
    (wp_Get : EtcdGrove.kv.Get.spec (GF := GF) (hG := hG))
    (wp_GetLogger : EtcdGrove.Client.GetLogger.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : encoding.json.UnmarshalUpdatePtr.spec (GF := GF) (hG := hG))
    (wp_watch : endpointManager.watch.spec (GF := GF) (hG := hG)) :
    endpointManager.NewWatchChannel.spec (GF := GF) (hG := hG) := by
  intro m cl api w target γ dup ci cd cdw hsz hszw
  wp_start as ⟨Hlt, #Hm, #Hcli, #Hwc, #Hctx, #Hce, #Hwctx, #HAU, #Hlaw⟩
  ihave #Hm' := Hm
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
  icases Hout with (⟨%Herr, %mr, %σ, #Hm', #Hpast, %Hσ⟩ | ⟨%Herr, #Hke⟩)
  · subst Herr
    obtain ⟨-, hrng, -, hhr, hfit, hlog⟩ := Hσ
    ihave #Hlaw' := Hlaw
    iunfold epLaw at Hlaw'
    imod Hlaw' $$ %σ Hpast with %Hwf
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
    wp_apply wp_GetLogger cl $$ [] as %lg #Hlgo
    · iunfold epWatchCli at Hwc; icases Hwc with ⟨-, -, #Hlg⟩; iframe #
    (try wp_auto)
    wp_apply wp_slice_make3 (V := Loc) (W64 0) sl.len ⟨by word, by word⟩ as %d0 ⟨Hd, Hdcap, -⟩
    rw [List.replicate_zero]
    (try wp_auto)
    ihave HI : (∃ (j : w64) (p1 : Loc) (dsl : GoSlice) (dls : List Loc),
        "i" ∷ i_ptr ↦ j ∗ "kv" ∷ kv_ptr ↦ p1 ∗ "initUpdates" ∷ initUpdates_ptr ↦ dsl ∗
        "Hd" ∷ dsl ↦* dls ∗ "Hdcap" ∷ ownSliceCap Loc dsl (DFrac.own 1) ∗
        "#Hus" ∷ ([∗list] l;u ∈ dls;(mr.kvs.take (sint.nat j)).map epUpKv, l ↦□ u.val) ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len⌝ : IProp GF) $$ [i kv initUpdates Hd Hdcap]
    · iexists W64 0, _, d0, []
      iframe
      isplitl
      · rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.map_nil]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      · ipureintro; exact ⟨by word, by word⟩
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
      rw [show endpoints.Add = #(W8 0) from rfl]
      (try wp_auto)
      wp_apply wp_bytes_to_string kSl v.key DFrac.discard $$ [HkS] as -
      · iframe #
      (try wp_auto)
      ipersist «$r0»
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %l1 ⟨Hl1, _⟩
      wp_apply wp_slice_append $$ [$Hd $Hdcap $Hl1] as %dsl' ⟨Hd, Hdcap, -⟩
      (try wp_auto)
      wp_for_post
      iframe
      iexists j + W64 1, _, dsl', _
      iframe
      isplitl
      · rw [htk, List.map_append]
        simp only [named, List.map_cons, List.map_nil]
        iapply (BigSepL2.bigSepL2_snoc (Φ := fun _ l u => iprop(l ↦□ EpUp.val u))).2
        iframe Hus
        rw [show (epUpKv v).val = { Op' := W8 0, Key' := v.key, Endpoint' :=
            { Addr' := addrOf v.value, Metadata' := GoInterface.nil } } by simp [epUpKv, EpUp.val]]
        iexact «$r0»
      · ipureintro; word
    · (try simp only [decide_eq_false Hif, Bool.false_eq_true, ↓reduceIte]); wp_pures
      cleanup_bool_decide; (try wp_auto); cleanup_bool_decide
      have hall : mr.kvs.take (sint.nat j) = mr.kvs := List.take_of_length_le (by rw [← Hlen, Hl.1]; word)
      rw [hall, hkvs]
      ihave %Hdl := ownSlice_len $$ Hd
      ihave %Hdu := BigSepL2.bigSepL2_length $$ Hus
      rw [List.length_map] at Hdu
      ipersist Hd
      wp_apply chan.wp_make2 (V := GoSlice) (W64 1) as %ch %γch ⟨#Hchan, %-, Hcho⟩
      · ipureintro; word
      imod epChan_alloc ch γch γ target σ $$ Hchan [Hcho] with ⟨%γn, #Hech, Hprod, Hrd⟩
      · iexact Hcho
      (try wp_auto)
      wp_join iprop(∃ n : Nat, epProducer γn n σ.rev ∗ ⌜n = 0 → epKvs target σ.kvs = []⌝ ∗ upch_ptr ↦ ch)
        with [Hprod upch initUpdates] as ⟨%n, Hprod, %hn, upch⟩
      · -- the endpoints read: the channel's first value
        rename_i hz
        (try wp_auto)
        have hne : epKvs target σ.kvs ≠ [] := by
          intro h
          have h0 : dls.length = 0 := by rw [Hdu, h]; rfl
          have := Hdl.1
          word
        ihave #Hu : updsAt dsl ((epKvs target σ.kvs).map epUpKv) $$ []
        · iunfold updsAt; iexists dls; iframe Hd Hus
        ihave #Hst : epStep γ target σ 0 σ.rev σ.rev ((epKvs target σ.kvs).map epUpKv) $$ []
        · iunfold epStep; ileft; ipureintro; exact ⟨rfl, hne, rfl, rfl⟩
        wp_apply wp_epChan_send ch γ target γn σ 0 σ.rev σ.rev _ dsl $$ [$Hech $Hprod $Hu $Hst] as Hprod
        (try wp_auto)
        wp_join_done
        iexists 1
        iframe
        ipureintro; omega
      · rename_i hz
        (try wp_auto)
        iexists 0
        iframe
        ipureintro; intro _
        have h0 : (epKvs target σ.kvs).length = 0 := by rw [← Hdu, Hdl.1]; word
        exact List.length_eq_zero_iff.mp h0
      iunfold hdrFull at Hhf
      icases Hhf with ⟨-, -, -, #Hrv, -, -⟩
      (try wp_auto)
      rw [hhr]
      have hf := hfit.lt
      wp_apply (wp_fork (e := (App (App (App (Val (m @!! go.GoType.PointerType endpoints.endpointManager.ty @!!
        go!"watch")) (Val #(GoInterface.ok ci))) (Val #(W64 (σ.rev : Int) + W64 1))) (Val #ch)))) $$ [Hprod]
      · wp_apply (wp_watch m cl w target γ ci cdw _ ch γn σ n hszw (by word) hn) $$ [Hprod]
        · iframe Hprod
          iframe #
        itrivial
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      ileft
      isplitr
      · ipureintro; rfl
      iexists γn, σ
      iframe Hpast Hech Hrd
      ipureintro; exact ⟨hlog, Hwf⟩
  · obtain ⟨Hne, Hnull⟩ := Herr
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright
      iframe Hke
      ipureintro; exact ⟨by simp, rfl⟩

end proof

end naming
end EtcdGrove
end Perennial
