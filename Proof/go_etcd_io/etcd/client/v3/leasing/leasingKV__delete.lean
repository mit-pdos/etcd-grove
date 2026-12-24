/-
Proof of `Spec/go_etcd_io/etcd/client/v3/leasing/leasingKV__delete.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.leasing.leasingKV__delete
public import Spec.go_etcd_io.etcd.client.v3.leasing.leasingKV__waitSession
public import Spec.go_etcd_io.etcd.client.v3.Op__RangeBytes
public import Spec.go_etcd_io.etcd.client.v3.leasing.leasingKV__deleteRange
public import Spec.go_etcd_io.etcd.client.v3.Op__KeyBytes
public import Spec.go_etcd_io.etcd.client.v3.leasing.leasingKV__tryModifyOp
public import Spec.go_etcd_io.etcd.client.v3.leasing.leasingKV__revoke
public import Spec.go_etcd_io.etcd.client.v3.leasing.leaseCache__Evict
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__GetResponseDeleteRange
public import Spec.go_etcd_io.etcd.client.v3.leasing.leaseCache__Delete
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingKVLemmas
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingDeleteLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasing

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.leasing go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.leasing.Assumptions]

theorem leasingKV.delete.wp_proof
    (hWS : leasingKV.waitSession.spec (GF := GF) (hG := hG))
    (hRange : EtcdGrove.Op.RangeBytes.spec (GF := GF) (hG := hG))
    (hDR : leasingKV.deleteRange.spec (GF := GF) (hG := hG))
    (hKey : EtcdGrove.Op.KeyBytes.spec (GF := GF) (hG := hG))
    (hTry : leasingKV.tryModifyOp.spec (GF := GF) (hG := hG))
    (hRevoke : leasingKV.revoke.spec (GF := GF) (hG := hG))
    (hEv : leaseCache.Evict.spec (GF := GF) (hG := hG))
    (hGRD : EtcdGrove.ResponseOp.GetResponseDeleteRange.spec (GF := GF) (hG := hG))
    (hLD : leaseCache.Delete.spec (GF := GF) (hG := hG)) :
    leasingKV.delete.spec (GF := GF) (hG := hG) := by
  intro lkv γ pfx ctx cs opv o lo K F
  wp_start as ⟨Hlt, ⟨#Hlkv, Hrd, #Hctx, #HctxC, #Hcc, #Hop, #Hlo, %Hpre⟩, #Hsend, Ht, %HK⟩
  obtain ⟨Hot, Hsh⟩ := Hpre
  have Htop : txnOpOf o = some (.delete o) := by simp [txnOpOf, Hot]
  ihave #Hlkv' := Hlkv
  iunfold isLeasingKV at Hlkv'
  icases Hlkv' with ⟨%cl, %kv, %lctx, %lcs, %cancel, %osl, %Hpfx, -, -, -, -, -, -, -, -,
    -, -, -, -, -, #Hcache, -⟩
  ihave #Hcv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Hctx2 := Hctx
  iNamed Hctx2
  ihave #Hop' := Hop
  iunfold opFullAt at Hop'
  icases Hop' with ⟨#HopAt, -⟩
  ihave #Hpeek := leasingX_peek (GF := GF) lkv γ
  (try wp_auto)
  wp_apply (hWS lkv γ pfx ctx cs) $$ [$Hlkv $Hrd $Hctx] as %err0 ⟨Hrd, Hws⟩
  unfold sessionReadyQ
  icases Hws with (%Hne | ⟨%Heq, #Hsr, -⟩)
  · obtain ⟨e, rfl⟩ : ∃ e, err0 = GoInterface.ok e := by
      cases err0 with
      | nil => exact absurd rfl Hne
      | ok e => exact ⟨e, rfl⟩
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iframe
    ileft; ipureintro; exact ⟨Hne, rfl, fun _ _ _ => Or.inl rfl⟩
  subst Heq
  (try wp_auto)
  wp_apply hRange $$ [$Hcv $HopAt] as %esl #He
  ihave %Helen := ownSlice_len _ _ _ $$ He
  (try wp_auto)
  ihave %Hel := ownSlice_len _ _ _ $$ He
  wp_if_destruct
  · have Hene : o.base.rangeEnd ≠ [] := by
      intro h
      have h1 := Helen.1
      rw [h] at h1
      have h0 : sint.Z (W64 0) = 0 := by decide
      rw [h0] at Hif
      have e1 : ((sint.nat esl.len : Nat) : Int) = sint.Z esl.len := Int.toNat_of_nonneg Helen.2
      simp only [List.length_nil] at h1
      omega
    ihave #Hs1 := lkvSends_mono lkv
      (T := deleteWrites pfx o (tokGuard γ K F))
      (T' := fun t => ∃ m, t = drpcTxn pfx o.key o.base.rangeEnd m)
      (fun t h => Or.inr ⟨Hene, h⟩) $$ Hsend
    wp_apply (hDR lkv γ pfx ctx cs opv o lo K F) $$ [$Hlt $Hlkv $Hrd $Hsr $Hctx $HctxC $Hcc $Hop $Hlo $Hs1 $Ht]
      as %dr0 %err0 ⟨Hlt, Hrd, %F', Ht, Hres⟩
    · ipureintro; exact ⟨⟨Hene, Hsh⟩, HK⟩
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iframe
    icases Hres with (%Hbad | Hres)
    · ileft; ipureintro
      exact ⟨Hbad.1, Hbad.2.1, by rw [Hbad.2.2]; exact fun _ _ _ => Or.inl rfl⟩
    · iright; iexact Hres
  have Hend : o.base.rangeEnd = [] := by
    have h1 := Helen.1
    have e1 : ((sint.nat esl.len : Nat) : Int) = sint.Z esl.len := Int.toNat_of_nonneg Helen.2
    have h0 : sint.Z (W64 0) = 0 := by decide
    rw [h0] at Hif
    exact List.length_eq_zero_iff.1 (by omega)
  have HKk : o.key ∈ γ.keys → K o.key = true := fun h => HK _ h (by simp [inRange, Hend])
  ihave #Hsw := lkvSends_mono lkv (T := deleteWrites pfx o (tokGuard γ K F))
      (T' := keyWrites pfx o.key (.delete o) (tokGuard γ K F))
    (fun t h => Or.inl ⟨Hend, h⟩) $$ Hsend
  wp_apply hKey $$ [$Hcv $Hop] as %ksl #Hk
  wp_apply wp_bytes_to_string ksl o.key DFrac.discard $$ [$Hk] as -
  (try wp_auto)
  ihave IH : iprop(∃ (drv : Loc) (v0 : Option LeaseVal), "dr" ∷ dr_ptr ↦ drv ∗ "Hrd" ∷ lkvReader lkv γ pfx ∗
      "op" ∷ op_ptr ↦ opv ∗ "ctx" ∷ ctx_ptr ↦ GoInterface.ok ctx ∗ "lkv" ∷ lkv_ptr ↦ lkv ∗
      "key" ∷ key_ptr ↦ o.key ∗ "Ht" ∷ leasingToks γ K (tokSet F o.key v0) ∗
      "%Hv0" ∷ ⌜v0 = F o.key ∨ v0 = none⌝) $$ [dr Hrd op ctx lkv key Ht]
  · iexists _, F o.key; simp only [named]; rw [tokSet_id]; iframe; ipureintro; exact Or.inl trivial
  wp_for IH
  ihave #HErrU := HErr $$ %Broadcast.Unknown
  wp_apply HErrU as %cerr Hcerr -
  cases cerr with
  | ok e =>
    rw [ite_eq_right (show GoInterface.ok e ≠ GoInterface.nil from fun h => by cases h)]
    icases Hcerr with ⟨#HPD, #HCC⟩
    (try wp_auto)
    simp only [goose_wp_simp_extra, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    ihave #HErrD := HErr $$ %Broadcast.Done
    wp_apply HErrD $$ [$HCC] as %cerr2 %Hcerr2 -
    iapply HΦ
    iframe Hlt
    iframe
    ileft; ipureintro; exact ⟨Hcerr2, rfl, toksKept_set Hv0⟩
  | nil =>
  (try wp_auto)
  simp only [goose_wp_simp_extra, ↓reduceIte]
  (try wp_auto)
  ihave #Hs1 := lkvSends_modify lkv Hv0 $$ Hsw
  wp_apply (hTry lkv γ pfx ctx cs opv o (.delete o) lo K (tokSet F o.key v0))
    $$ [$Hlt $Hlkv $Hctx $HctxC $Hop $Hlo $Hs1 $Ht] as %resp1 %wc %err1 ⟨Hlt, %v, %Hv, Ht, Htry⟩
  · ipureintro; exact ⟨⟨Htop, Or.inr Hot, Hsh⟩, HKk⟩
  have Hv : v = F o.key ∨ v = none := by
    rw [tokSet_same] at Hv; rcases Hv with rfl | h
    · exact Hv0
    · exact Or.inr h
  ihave #Hs2 := lkvSends_revoke lkv Hv $$ Hsw
  (try wp_auto)
  wp_join iprop(∃ (resp : Loc) (err : GoInterface), "resp" ∷ resp_ptr ↦ resp ∗ "err" ∷ err_ptr ↦ err ∗
      "Hrd" ∷ lkvReader lkv γ pfx ∗ "ctx" ∷ ctx_ptr ↦ GoInterface.ok ctx ∗ "op" ∷ op_ptr ↦ opv ∗
      "lkv" ∷ lkv_ptr ↦ lkv ∗ "key" ∷ key_ptr ↦ o.key ∗ "wcp" ∷ wc_ptr ↦ wc ∗
      "Hres" ∷ (⌜err ≠ GoInterface.nil⌝ ∨
        (⌜err = GoInterface.nil⌝ ∗ (opCommitted lo (.delete o) (ToksGuard γ pfx K (tokSet F o.key v) o.key) resp ∨
          notCommitted resp))) ∗
      "Hwc" ∷ (⌜wc = null⌝ ∨ waitcClose wc) ∗ "Hlt" ∷ levelTok 0 ∗
      "Ht" ∷ leasingToks γ K (tokSet F o.key v))
    at next with [Ht resp err Hrd Htry ctx op lkv key wc Hlt]
    as ⟨%resp, %err, resp, err, Hrd, ctx, op, lkv, key, wcp, Hres, Hwc, Hlt, Ht⟩
  · rw [tokSet_set]
    icases Htry with (⟨%Hr1, %Hw1, -⟩ | ⟨%He1, Hc1, Hw1⟩)
    · subst Hw1
      cases err1 with
      | ok e =>
        (try wp_auto)
        wp_apply (hRevoke lkv γ pfx ctx cs o.key opv o (.delete o) lo K (tokSet F o.key v)) $$ [$Hlt $Hlkv $Hrd $Hctx $HctxC $Hcc $Hop $Hlo $Hs2 $Ht]
          as %resp2 %err2 ⟨Hlt, Hrd, Ht, Hr2⟩
        · ipureintro; exact ⟨Htop, Hsh.1, Hsh⟩
        (try wp_auto)
        wp_join_done
        iexists resp2, err2
        iframe
        ileft; ipureintro; rfl
      | nil =>
        (try wp_auto)
        wp_apply (hRevoke lkv γ pfx ctx cs o.key opv o (.delete o) lo K (tokSet F o.key v)) $$ [$Hlt $Hlkv $Hrd $Hctx $HctxC $Hcc $Hop $Hlo $Hs2 $Ht]
          as %resp2 %err2 ⟨Hlt, Hrd, Ht, Hr2⟩
        · ipureintro; exact ⟨Htop, Hsh.1, Hsh⟩
        (try wp_auto)
        wp_join_done
        iexists resp2, err2
        iframe
        ileft; ipureintro; rfl
    · subst He1
      icases Hw1 with (⟨%Hw1, -⟩ | ⟨-, Hw1⟩)
      · subst Hw1
        (try wp_auto)
        wp_apply (hRevoke lkv γ pfx ctx cs o.key opv o (.delete o) lo K (tokSet F o.key v)) $$ [$Hlt $Hlkv $Hrd $Hctx $HctxC $Hcc $Hop $Hlo $Hs2 $Ht]
          as %resp2 %err2 ⟨Hlt, Hrd, Ht, Hr2⟩
        · ipureintro; exact ⟨Htop, Hsh.1, Hsh⟩
        (try wp_auto)
        wp_join_done
        iexists resp2, err2
        iframe
        ileft; ipureintro; rfl
      · (try wp_auto)
        wp_if_destruct
        · (try wp_auto)
          wp_apply (hRevoke lkv γ pfx ctx cs o.key opv o (.delete o) lo K (tokSet F o.key v)) $$ [$Hlt $Hlkv $Hrd $Hctx $HctxC $Hcc $Hop $Hlo $Hs2 $Ht]
            as %resp2 %err2 ⟨Hlt, Hrd, Ht, Hr2⟩
          · ipureintro; exact ⟨Htop, Hsh.1, Hsh⟩
          (try wp_auto)
          wp_join_done
          iexists resp2, err2
          iframe
          ileft; ipureintro; rfl
        · (try wp_auto)
          wp_join_done
          iexists resp1, GoInterface.nil
          simp only [named]
          iframe
  icases Hres with (%Hne | ⟨%Heq, Hc⟩)
  · obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
      cases err with
      | nil => exact absurd rfl Hne
      | ok e => exact ⟨e, rfl⟩
    (try wp_auto)
    wp_apply (hEv (lkvLeases lkv) γ.lc pfx (leasingX lkv γ) (leasingSeen γ) o.key (fun _ => iprop(True)))
      $$ [$Hcache $Hpeek] as %rv -
    · iintro %st %t HX
      imod leasingX_step lkv γ st (st.evict o.key t) (keepKeys_evict o.key t st) $$ HX with ⟨HX, -⟩
      imodintro; iframe
    (try wp_auto)
    wp_for_post
    iapply HΦ
    iframe Hlt
    iframe
    ileft; ipureintro; exact ⟨Hne, rfl, toksKept_set Hv⟩
  subst Heq
  icases Hc with (Hc | Hc)
  · icases opCommitted_delete lo o _ resp $$ Hc with
      ⟨%r, %s, %hm, %hdr, %rsl, %p0, %w, %dr, %h0, %Hhm, #HH, #Hhf, HS, #HR, #Hrsl, %Hp0, #Hw,
        #Hdr, %Hdrn, Hh0, #Hdel, #Hr, %Hf, #Hts⟩
    (try wp_auto)
    ihave %Hlen := ownSlice_len _ _ _ $$ Hrsl
    have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z rsl.len := by
      simp only [List.length_singleton] at Hlen
      constructor <;> word
    rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
    wp_apply wp_load_slice_index rsl (sint.Z (W64 0)) [p0] _ p0 (by decide) $$ [Hrsl] as -
    · iframe #; ipureintro; rfl
    ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
    · iPkgInit
    wp_apply hGRD p0 w dr $$ [$Hpb $Hw $Hdr]
    · ipureintro; exact Hp0
    (try wp_auto)
    wp_apply (hLD (lkvLeases lkv) γ.lc pfx (leasingX lkv γ) (leasingSeen γ) o.key hdr hm
        (fun _ => iprop(∃ v' : Option LeaseVal, leasingToks γ K (tokSet F o.key v') ∗
          ⌜v' = none ∨ ∃ w, v = some w ∧ v' = some (w.del hm)⌝))) $$ [$Hcache $Hpeek $Hhf Ht]
        as ⟨%_, -, %v', Ht, %Hv'⟩
    · iintro %st %h' HX
      imod leasingX_modify_step lkv γ st K (tokSet F o.key v) o.key (fun en => en.del h' hm)
        (fun w => w.del hm) HKk (fun en => val_del en h' hm) (fun w => (w.del_fields hm).1)
        $$ [$HX $Ht] with ⟨%v', HX, Ht, -, %Hv'⟩
      rw [tokSet_set]
      rw [tokSet_same] at Hv'
      imodintro
      iframe HX
      iexists v'
      iframe Ht
      ipureintro; exact Hv'
    (try wp_auto)
    wp_join iprop(wc_ptr ↦ wc) at (if: _ then _ else _) with [Hwc wcp] as wcp
    · icases Hwc with (%Hwn | Hwc)
      · subst Hwn; (try wp_auto); wp_join_done; (try iframe)
      · wp_if_destruct
        · (try wp_auto); wp_join_done; (try iframe)
        · unfold waitcClose
          icases Hwc with ⟨%γch, Hwc⟩
          (try wp_auto)
          wp_apply wp_broadcast_chan_close $$ [$Hwc] as -
          · unfold waitQ; imodintro; itrivial
          (try wp_auto); wp_join_done; (try iframe)
    (try wp_auto)
    wp_for_post
    iapply HΦ
    iframe Hlt
    iframe Hrd
    iexists tokSet F o.key v'
    iframe Ht
    iright
    isplitr
    · ipureintro; rfl
    unfold deleteCommitted
    iexists r, s, hdr, hm, (rangeIn s o).length
    iframe
    iframe #
    ipureintro
    rw [Hend]
    exact ⟨⟨Hdrn, Hhm, rfl⟩, ⟨Hf.1, Hf.2.1, Hf.2.2.1, Hf.2.2.2.1⟩,
      toksDeleted_key Hv Hf.2.2.2.2 Hv'⟩
  · unfold notCommitted
    (try wp_auto)
    wp_join iprop(wc_ptr ↦ wc) at (if: _ then _ else _) with [Hwc wcp] as wcp
    · icases Hwc with (%Hwn | Hwc)
      · subst Hwn; (try wp_auto); wp_join_done; (try iframe)
      · wp_if_destruct
        · (try wp_auto); wp_join_done; (try iframe)
        · unfold waitcClose
          icases Hwc with ⟨%γch, Hwc⟩
          (try wp_auto)
          wp_apply wp_broadcast_chan_close $$ [$Hwc] as -
          · unfold waitQ; imodintro; itrivial
          (try wp_auto); wp_join_done; (try iframe)
    (try wp_auto)
    wp_for_post
    iframe
    iexists _, v
    simp only [named]
    iframe
    ipureintro; exact Hv

end proof

end leasing
end EtcdGrove
end Perennial
