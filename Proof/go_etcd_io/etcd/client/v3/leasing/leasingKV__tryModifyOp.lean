/-
Proof of `Spec/go_etcd_io/etcd/client/v3/leasing/leasingKV__tryModifyOp.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.leasing.leasingKV__tryModifyOp
public import Spec.go_etcd_io.etcd.client.v3.leasing.leaseCache__Lock
public import Spec.go_etcd_io.etcd.client.v3.leasing.leaseCache__Evict
public import Spec.go_etcd_io.etcd.client.v3.Op__KeyBytes
public import Spec.go_etcd_io.etcd.client.v3.CreateRevision
public import Spec.go_etcd_io.etcd.client.v3.Compare
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingKVLemmas
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingPutLemmas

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

theorem leasingKV.tryModifyOp.wp_proof
    (hKey : EtcdGrove.Op.KeyBytes.spec (GF := GF) (hG := hG))
    (hLock : leaseCache.Lock.spec (GF := GF) (hG := hG))
    (hCR : EtcdGrove.CreateRevision.spec (GF := GF) (hG := hG))
    (hCmp : EtcdGrove.Compare.spec (GF := GF) (hG := hG))
    (hEvict : leaseCache.Evict.spec (GF := GF) (hG := hG)) :
    leasingKV.tryModifyOp.spec (GF := GF) (hG := hG) := by
  intro lkv γ pfx ctx cs opv o top lo K F
  wp_start as ⟨Hlt, ⟨#Hlkv, #Hctx, #HctxC, #Hop, #Hlo, %Hpre⟩, #Hsend, Ht, %HK⟩
  obtain ⟨Htop, Hot, Hsh⟩ := Hpre
  ihave #Hlkv' := Hlkv
  iunfold isLeasingKV at Hlkv'
  icases Hlkv' with ⟨%cl, %kv0, %lctx, %lcs, %cancel, %osl, %Hpfx, #Hcl, -, #Hpfxf, #Hctxf,
    #Hcan, #Hosl, #HKV, #HDo, -, #HLC, #Hlctx, #Hlcc, #HlctxC, #Hcache, #Hwg, #Hwginv, #Hpool, %Hbound⟩
  iunfold lkvSends at Hsend
  icases Hsend with ⟨%kv, #Hkvf, #HTxn⟩
  ihave #Hpeek := leasingX_peek (GF := GF) lkv γ
  ihave Hlk := leasingX_lock_step lkv γ K F o.key HK $$ Ht
  ihave #Hcv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply hKey $$ [$Hcv $Hop] as %ksl #Hk
  wp_apply wp_bytes_to_string ksl o.key DFrac.discard $$ [$Hk] as -
  (try wp_auto)
  wp_apply (hLock (lkvLeases lkv) γ.lc pfx (leasingX lkv γ) (leasingSeen γ) o.key
    (lockToks γ K F o.key)) $$ [$Hcache $Hpeek $Hlk] as %wc %rv ⟨%st, %Hrv, -, -, Ht, Hwcres⟩
  unfold lockToks
  icases Ht with ⟨%v, Ht, %Hv⟩
  (try wp_auto)
  wp_apply hCR (pfx ++ o.key) $$ [$Hcv] as %c0 #Hc0
  (try wp_auto)
  wp_apply hCmp c0 _ go!"<" .lt _ (.num (rv + W64 1)) $$ [$Hcv $Hc0] as %c1 #Hc1
  · ipureintro
    refine ⟨by simp [cmpOpOf], ?_⟩
    simp [cmpKeyM, cmpArgOf]
  (try wp_auto)
  wp_apply wp_slice_literal (l := [opv])
  isplitr
  · ipureintro; rfl
  iintro %slT ⟨HslT, -⟩
  ipersist HslT
  (try wp_auto)
  wp_apply wp_slice_literal (l := [c1])
  isplitr
  · ipureintro; rfl
  iintro %slC ⟨HslC, -⟩
  ipersist HslC
  (try wp_auto)
  iunfold isEtcdTxnKVOn at HTxn
  wp_apply HTxn $$ %ctx %cs [$Hctx $HctxC] as %t ⟨%B, HB, #HBs⟩
  iunfold txnBuilderSpecOn at HBs
  iunfold txnBuilderSpecFor at HBs
  icases HBs with ⟨#HIf, #HThen, #HElse, #HCommit⟩
  wp_apply_raw HIf $$ %TxnBuild.empty %_ %([compareM (cmpKeyM .create (pfx ++ o.key)) .lt (.num (rv + W64 1))] : List CmpModel) [$HB]
  · isplitl
    · unfold cmpsAt
      iexists [c1]
      iframe HslC
      isplitr
      · ipureintro; rfl
      imodintro
      iintro %i %c %mm %Hc %Hmm
      rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at Hc Hmm; subst Hc Hmm; iexact Hc1
      · simp at Hc
    · ipureintro; simp [TxnBuild.empty]
  inext
  iintro HB
  (try wp_auto)
  ihave #HopsT : opsAt (GF := GF) _ [o] $$ []
  · unfold opsAt
    iexists [opv]
    iframe HslT
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %v %oo %Hv %Ho
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at Hv Ho; subst Hv Ho; iexact Hop
    · simp at Hv
  have Hmap : [o].map txnOpOf = [top].map some := by simp [Htop]
  ihave #HopsTT := opsAt_leaves _ [o] [top] Hmap $$ HopsT
  wp_apply_raw HThen $$ %_ %_ %([o].map OpT.leaf) %([top]) [$HB]
  · isplitl
    · iexact HopsTT
    · ipureintro
      refine ⟨txnOps_leaves [o] [top] Hmap, rfl, rfl⟩
  inext
  iintro HB
  (try wp_auto)
  ihave HB := txnBuild_conv B _ ({ model := ⟨[compareM (cmpKeyM .create (pfx ++ o.key)) .lt (.num (rv + W64 1))], [top], []⟩, cif := true, cthen := true, celse := false } : TxnBuild) (by rfl) $$ HB
  wp_apply HCommit $$ %_ %lo [$Hlt $HB $Hlo] as %resp %err ⟨Hlt, Hres⟩
  · (try iframe Hlt)
    ipureintro
    refine ⟨TxnModel.under_nil _, ?_, rv + W64 1,
      tokGuard_set Hv.1 (fun hin _ => by rw [tokSet_same, Hrv]; exact (Hv.2.1 hin).guardRev),
      by rw [modifyTxn, leaseGuard_key]⟩
    have hw := txnOpOf_wireLen_le Htop
    obtain ⟨h1, h2, h3⟩ := Hsh
    simp only [opWireLen, wireSlack] at hw
    simp [txnSizeOk, txnWireLen, cmpWireLen, TxnOp.wireLen, compareM, cmpKeyM, wireSlack]
    word
  iunfold txnCommitResultO at Hres
  icases Hres with (⟨%Hne, -⟩ | ⟨%Heq, Hok⟩)
  · obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
      cases err with
      | nil => exact absurd rfl Hne
      | ok e => exact ⟨e, rfl⟩
    ihave Hstep := leasingX_evict_step lkv γ K (tokSet F o.key v) o.key HK $$ Ht
    (try wp_auto)
    wp_apply (hEvict (lkvLeases lkv) γ.lc pfx (leasingX lkv γ) (leasingSeen γ) o.key
      (fun _ => leasingToks γ K (tokSet (tokSet F o.key v) o.key none))) $$ [$Hcache $Hpeek $Hstep]
      as %_ ⟨%_, -, -, -, Ht⟩
    rw [tokSet_set]
    icases Hwcres with (⟨%Hn, %Hwc⟩ | ⟨%Hs, Hwc⟩)
    · subst Hwc
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iexists none
      iframe Ht
      isplitr
      · ipureintro; right; rfl
      ileft; ipureintro; exact ⟨rfl, rfl, fun _ => rfl⟩
    · (try wp_auto)
      wp_if_destruct
      · iapply HΦ
        iframe Hlt
        iexists none
        iframe Ht
        isplitr
        · ipureintro; right; rfl
        ileft; ipureintro; exact ⟨rfl, rfl, fun _ => rfl⟩
      · unfold waitcClose
        icases Hwc with ⟨%γch, Hwc⟩
        wp_apply wp_broadcast_chan_close $$ [$Hwc] as -
        · unfold waitQ; imodintro; itrivial
        (try wp_auto)
        iapply HΦ
        iframe Hlt
        iexists none
        iframe Ht
        isplitr
        · ipureintro; right; rfl
        ileft; ipureintro; exact ⟨rfl, rfl, fun _ => rfl⟩
  subst Heq
  have HG : ∀ s, [compareM (cmpKeyM .create (pfx ++ o.key)) .lt (.num (rv + W64 1))].all (cmpHolds s)
      = true → ToksGuard γ pfx K (tokSet F o.key v) o.key s := by
    intro s hs hin _
    rw [tokSet_same]
    refine keyGuarded_of_cmp (Hv.2.1 hin) ?_
    rw [← Hrv]
    exact List.all_eq_true.1 hs _ List.mem_cons_self
  have Hlin : (TxnModel.linearizable ⟨[compareM (cmpKeyM .create (pfx ++ o.key)) .lt (.num (rv + W64 1))], [top], []⟩) = true := by
    simp [TxnModel.linearizable, txnOpOf_write_lin Htop Hot]
  icases txnCommitOk_guarded lo _ top [] resp
    (ToksGuard γ pfx K (tokSet F o.key v) o.key) HG Hlin $$ Hok with ⟨%ok, %hdr, %hm, -, -, -, HS, Hok⟩
  (try wp_auto)
  cases ok
  · (try wp_auto)
    icases Hwcres with (⟨%Hn, %Hwc⟩ | ⟨%Hs, Hwc⟩)
    · subst Hwc
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iexists v
      iframe Ht
      isplitr
      · ipureintro; exact Hv.1
      ileft; ipureintro; exact ⟨rfl, rfl, fun h => absurd rfl h⟩
    · (try wp_auto)
      wp_if_destruct
      · iapply HΦ
        iframe Hlt
        iexists v
        iframe Ht
        isplitr
        · ipureintro; exact Hv.1
        ileft; ipureintro; exact ⟨rfl, rfl, fun h => absurd rfl h⟩
      · unfold waitcClose
        icases Hwc with ⟨%γch, Hwc⟩
        wp_apply wp_broadcast_chan_close $$ [$Hwc] as -
        · unfold waitQ; imodintro; itrivial
        (try wp_auto)
        iapply HΦ
        iframe Hlt
        iexists v
        iframe Ht
        isplitr
        · ipureintro; exact Hv.1
        ileft; ipureintro; exact ⟨rfl, rfl, fun h => absurd rfl h⟩
  · simp only [↓reduceIte]
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iexists v
    iframe Ht
    isplitr
    · ipureintro; exact Hv.1
    iright
    isplitr
    · ipureintro; rfl
    isplitl [Hok HS]
    · iapply Hok $$ HS
    icases Hwcres with (⟨%Hn, %Hwc⟩ | ⟨%Hs, Hwc⟩)
    · ileft; ipureintro; exact ⟨Hwc, Hv.2.2 Hn⟩
    · iright
      isplitr
      · ipureintro; exact Hs.2
      iexact Hwc

end proof

end leasing
end EtcdGrove
end Perennial
