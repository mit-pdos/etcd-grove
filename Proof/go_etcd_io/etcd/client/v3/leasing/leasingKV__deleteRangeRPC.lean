/-
Proof of `Spec/go_etcd_io/etcd/client/v3/leasing/leasingKV__deleteRangeRPC.lean`. Lean-first (no
Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.leasing.leasingKV__deleteRangeRPC
public import Spec.go_etcd_io.etcd.client.v3.CreateRevision
public import Spec.go_etcd_io.etcd.client.v3.Cmp__WithRange
public import Spec.go_etcd_io.etcd.client.v3.Compare
public import Spec.go_etcd_io.etcd.client.v3.WithRange
public import Spec.go_etcd_io.etcd.client.v3.WithKeysOnly
public import Spec.go_etcd_io.etcd.client.v3.OpGet
public import Spec.go_etcd_io.etcd.client.v3.OpDelete
public import Spec.go_etcd_io.etcd.client.v3.leasing.leaseCache__EvictRange
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__GetResponseRange
public import Spec.go_etcd_io.etcd.client.v3.leasing.leaseCache__Delete
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__GetResponseDeleteRange
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingKVLemmas
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingDeleteLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasing

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.leasing go_etcd_io.etcd.api.v3

/-- `deleteRangeRPC`'s transaction: the keys-only get and the delete of `[key, e)`, if every lease
key of `[pfx ++ key, pfx ++ e)` was created at or before `m`. -/
def drpcTxn (pfx key e : GoString) (m : w64) : TxnModel :=
  { cmps := [compareM (cmpWithRangeM (pfx ++ e) (cmpKeyM .create (pfx ++ key))) .lt (.num (m + W64 1))],
    thenOps := [.get (opGetModel key [withRangeM e, withKeysOnlyM]), .delete (rangeDeleteOp key e)],
    elseOps := [] }

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.leasing.Assumptions]

theorem leasingKV.deleteRangeRPC.wp_proof
    (hCR : EtcdGrove.CreateRevision.spec (GF := GF) (hG := hG))
    (hCWR : EtcdGrove.Cmp.WithRange.spec (GF := GF) (hG := hG))
    (hCmp : EtcdGrove.Compare.spec (GF := GF) (hG := hG))
    (hWR : EtcdGrove.WithRange.spec (GF := GF) (hG := hG))
    (hWKO : EtcdGrove.WithKeysOnly.spec (GF := GF) (hG := hG))
    (hGet : EtcdGrove.OpGet.spec (GF := GF) (hG := hG))
    (hDel : EtcdGrove.OpDelete.spec (GF := GF) (hG := hG))
    (hER : leaseCache.EvictRange.spec (GF := GF) (hG := hG))
    (hGRR : EtcdGrove.ResponseOp.GetResponseRange.spec (GF := GF) (hG := hG))
    (hLD : leaseCache.Delete.spec (GF := GF) (hG := hG))
    (hGRD : EtcdGrove.ResponseOp.GetResponseDeleteRange.spec (GF := GF) (hG := hG)) :
    leasingKV.deleteRangeRPC.spec (GF := GF) (hG := hG) := by
  intro lkv γ pfx ctx cs maxLeaseRev key e lo K F
  wp_start as ⟨Hlt, ⟨#Hlkv, #Hctx, #HctxC, #Hlo, %Hke'⟩, Ht, %HK⟩
  obtain ⟨Hene, Hke⟩ := Hke'
  ihave #Hlkv' := Hlkv
  iunfold isLeasingKV at Hlkv'
  icases Hlkv' with ⟨%cl, %kv, %lctx, %lcs, %cancel, %osl, %Hpfx, -, #Hkv, #Hp, -, -, -, -, -,
    #HTxn, -, -, -, -, #Hlc, -⟩
  wp_auto
  ihave #Hcv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  wp_apply hWR e as %f1 #Hf1
  wp_apply hWKO as %f2 #Hf2
  wp_apply wp_slice_literal (l := [f1, f2])
  isplitr
  · ipureintro; rfl
  iintro %slg ⟨Hslg, -⟩
  ipersist Hslg
  ihave #Hoptg : optsAt (GF := GF) _ [withRangeM e, withKeysOnlyM] $$ []
  · unfold optsAt
    iexists [f1, f2]
    iframe Hslg
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %f' %g %Hf' %Hg
    rcases i with _ | _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at Hf' Hg; subst Hf' Hg; iexact Hf1
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at Hf' Hg
      subst Hf' Hg; iexact Hf2
    · simp at Hf'
  wp_apply hGet key _ [withRangeM e, withKeysOnlyM] $$ [$Hoptg] as %opG #HopG
  · ipureintro; simp [opGetPanics, op_simps]
  (try wp_auto)
  wp_apply hWR e as %f3 #Hf3
  wp_apply wp_slice_literal (l := [f3])
  isplitr
  · ipureintro; rfl
  iintro %sld ⟨Hsld, -⟩
  ipersist Hsld
  ihave #Hoptd : optsAt (GF := GF) _ [withRangeM e] $$ []
  · unfold optsAt
    iexists [f3]
    iframe Hsld
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %f' %g %Hf' %Hg
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at Hf' Hg; subst Hf' Hg; iexact Hf3
    · simp at Hf'
  wp_apply hDel key _ [withRangeM e] $$ [$Hoptd] as %opD #HopD
  · ipureintro
    simp [opDeletePanics, opGetPanics, op_simps, OpFull.deletePanics]
  (try wp_auto)
  wp_apply wp_slice_literal (l := [opG, opD])
  isplitr
  · ipureintro; rfl
  iintro %slT ⟨HslT, -⟩
  ipersist HslT
  (try wp_auto)
  wp_apply hCR (pfx ++ key) as %c0 #Hc0
  wp_apply hCWR c0 _ (pfx ++ e) $$ [$Hc0] as %c1 #Hc1
  (try wp_auto)
  wp_apply hCmp c1 _ go!"<" .lt _ (.num (maxLeaseRev + W64 1)) $$ [$Hc1] as %c2 #Hc2
  · ipureintro
    refine ⟨by simp [cmpOpOf], ?_⟩
    simp [cmpWithRangeM, cmpKeyM, cmpArgOf]
  wp_apply wp_slice_literal (l := [c2])
  isplitr
  · ipureintro; rfl
  iintro %slC ⟨HslC, -⟩
  ipersist HslC
  (try wp_auto)
  iunfold isEtcdTxnKVO at HTxn
  wp_apply HTxn $$ %ctx %cs [$Hctx $HctxC] as %t ⟨%B, HB, #HBs⟩
  iunfold txnBuilderSpecO at HBs
  icases HBs with ⟨#HIf, #HThen, -, #HCommit⟩
  wp_apply_raw HIf $$ %TxnBuild.empty %_
      %([compareM (cmpWithRangeM (pfx ++ e) (cmpKeyM .create (pfx ++ key))) .lt
          (.num (maxLeaseRev + W64 1))] : List CmpModel) [$HB]
  · isplitl
    · unfold cmpsAt
      iexists [c2]
      iframe HslC
      isplitr
      · ipureintro; rfl
      imodintro
      iintro %i %c %mm %Hc %Hmm
      rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at Hc Hmm; subst Hc Hmm; iexact Hc2
      · simp at Hc
    · ipureintro; simp [TxnBuild.empty]
  inext
  iintro HB
  (try wp_auto)
  have Hg : txnOpOf (opGetModel key [withRangeM e, withKeysOnlyM]) =
      some (.get (opGetModel key [withRangeM e, withKeysOnlyM])) := by
    simp [op_simps]
  have Hd : txnOpOf (rangeDeleteOp key e) = some (.delete (rangeDeleteOp key e)) := by
    simp [op_simps, rangeDeleteOp]
  have Hmap : [opGetModel key [withRangeM e, withKeysOnlyM], rangeDeleteOp key e].map txnOpOf =
      ([.get (opGetModel key [withRangeM e, withKeysOnlyM]), .delete (rangeDeleteOp key e)] :
        List TxnOp).map some := by simp [Hg, Hd]
  ihave #HopsT := opsAt_leaves (GF := GF) _ _ _ Hmap $$ []
  · unfold opsAt
    iexists [opG, opD]
    iframe HslT
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %v %o %Hv %Ho
    rcases i with _ | _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at Hv Ho; subst Hv Ho; iexact HopG
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at Hv Ho
      subst Hv Ho; unfold rangeDeleteOp; iexact HopD
    · simp at Hv
  wp_apply_raw HThen $$ %_ %_ %_
      %([.get (opGetModel key [withRangeM e, withKeysOnlyM]), .delete (rangeDeleteOp key e)] :
        List TxnOp) [$HB]
  · isplitl
    · iexact HopsT
    · ipureintro
      exact ⟨txnOps_leaves _ _ Hmap, rfl, rfl⟩
  inext
  iintro HB
  (try wp_auto)
  ihave HB := txnBuild_conv B _ (TxnBuild.mk (drpcTxn pfx key e maxLeaseRev) true true false) (by rfl) $$ HB
  wp_apply_raw HCommit $$ %_ %lo [$Hlt $HB $Hlo]
  · ipureintro
    refine ⟨TxnModel.under_nil _, ?_⟩
    simp [txnSizeOk, txnWireLen, drpcTxn, cmpWireLen, TxnOp.wireLen, opWireLen, wireSlack, compareM,
      cmpKeyM, cmpWithRangeM, rangeDeleteOp, op_simps]
    word
  inext
  iintro %resp %err ⟨Hlt, Hres⟩
  iunfold txnCommitResultO at Hres
  icases Hres with (⟨%Hne, -⟩ | ⟨%Heq, Hok⟩)
  · obtain ⟨g, rfl⟩ : ∃ g, err = GoInterface.ok g := by
      cases err with
      | nil => exact absurd rfl Hne
      | ok g => exact ⟨g, rfl⟩
    (try wp_auto)
    ihave #Hpeek := leasingX_peek (GF := GF) lkv γ
    wp_apply hER (lkvLeases lkv) γ.lc pfx (leasingX lkv γ) (leasingSeen γ) key e (fun _ => iprop(True))
      $$ [$Hlc $Hpeek] as -
    · iintro %st %tm HX
      imod leasingX_step lkv γ st (st.evictRange key e tm)
        (keepKeys_evictRange key e tm st) $$ HX with ⟨HX, -⟩
      imodintro; iframe
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iexists F
    iframe Ht
    ileft; ipureintro; exact ⟨rfl, rfl⟩
  subst Heq
  iunfold txnCommitOk at Hok
  icases Hok with ⟨%r, %s, %hm, %Hhm, Hresp, #Hr, %Hfacts, #Hts⟩
  iunfold txnRespOwn at Hresp
  icases Hresp with ⟨%hdr, %rsl, %ps, #HH, #Hhdr, HSucc, #HR, #Hps, Hops⟩
  have hmod : (TxnBuild.mk (drpcTxn pfx key e maxLeaseRev) true true false).model =
      drpcTxn pfx key e maxLeaseRev := rfl
  simp only at Hfacts ⊢
  obtain ⟨Hlin, Hr0, Hrmax, Hwf⟩ := Hfacts
  have Hlor : sint.Z lo ≤ sint.Z r :=
    Hlin (by simp [drpcTxn, TxnModel.linearizable, TxnOp.linearizable])
  cases hok : (runTxn r s (drpcTxn pfx key e maxLeaseRev)).1
  · have hrun : runTxn r s (drpcTxn pfx key e maxLeaseRev) =
        (false, s, []) := by
      have h : (drpcTxn pfx key e maxLeaseRev).cmps.all (cmpHolds s) = false := hok
      simp only [runTxn]; rw [h]; simp [TxnModel.branch, drpcTxn, runOps]
    simp only [hrun]
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iexists F
    iframe Ht
    ileft; ipureintro; exact ⟨rfl, rfl⟩
  · have hrun : runTxn r s (drpcTxn pfx key e maxLeaseRev) =
        (true, s.filter (fun v => !inRange (rangeDeleteOp key e).key (rangeDeleteOp key e).base.rangeEnd v.key),
          [.range (rangeSel s (opGetModel key [withRangeM e, withKeysOnlyM]))
              (rangeIn s (opGetModel key [withRangeM e, withKeysOnlyM])).length,
            .delete (rangeIn s (rangeDeleteOp key e)).length]) := by
      have h : (drpcTxn pfx key e maxLeaseRev).cmps.all (cmpHolds s) = true := hok
      simp only [runTxn]; rw [h]
      simp only [TxnModel.branch, drpcTxn, ite_true, runOps_getDelete]
    have hb : (drpcTxn pfx key e maxLeaseRev).branch true =
        [.get (opGetModel key [withRangeM e, withKeysOnlyM]), .delete (rangeDeleteOp key e)] := rfl
    simp only [hrun, hb, txnWrote_getDelete]
    rcases ps with _ | ⟨p0, _ | ⟨p1, ps⟩⟩
    · simp only [txnOpsRespOwn]; iexfalso; iexact Hops
    · simp only [txnOpsRespOwn]; iexfalso; icases Hops with ⟨-, Hf⟩; iexact Hf
    simp only [txnOpsRespOwn, txnOpRespOwn, rangeRespOwn, rangeBodyOwn]
    icases Hops with ⟨⟨%Hp0, %w0, %rr, #Hu0, #Hw0, %Hrr, ⟨%rh, Hrh, %ksl, %cs, %more, Hksl, Hkps,
      Hkcap, Hcs, %Hkok, Hmore, Hcount⟩⟩, ⟨%Hp1, %w1, %dr, %dh, #Hu1, #Hw1, %Hdr, Hdh, #Hdel⟩, -⟩
    imod (DFractional.dfractional_persist (Φ := fun dq => iprop([∗list] c ∈ cs, cachedKvOwn (GF := GF) c dq))
      (DFrac.own 1)) $$ Hcs with #Hcs
    ihave %Hrlen := ownSlice_len _ _ _ $$ Hps
    have h0 : sint.Z (W64 0) = 0 := by decide
    have hrl : 2 ≤ sint.Z rsl.len := by
      obtain ⟨h1, h2⟩ := Hrlen; simp at h1; word
    (try wp_auto)
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z rsl.len by
      rw [h0]; omega))]
    wp_apply wp_load_slice_index rsl (sint.Z (W64 0)) _ _ p0 (by decide) $$ [Hps] as -
    · iframe Hps; ipureintro; rfl
    ihave #Hpbi : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
    · iPkgInit
    wp_apply hGRR p0 w0 rr $$ [$Hpbi $Hu0 $Hw0]
    · ipureintro; exact Hp0
    ihave %Hklen := ownSlice_len _ _ _ $$ Hkps
    (try wp_auto)
    ihave #Hpeek := leasingX_peek (GF := GF) lkv γ
    obtain ⟨Hkin, Hkall⟩ := rangeKeysOnly_keys Hkok
    ihave IH : iprop(∃ (n : w64) (kp : Loc) (F' : GoString → Option LeaseVal),
        "i" ∷ i_ptr ↦ n ∗ "kv" ∷ kv_ptr ↦ kp ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ (cs.length : Int)⌝ ∗ "Ht" ∷ leasingToks γ K F' ∗
        "%HF" ∷ ⌜ToksDeleting γ K key e hm (((cs.map CachedKv.kv).map EtcdKv.key).take (sint.nat n))
          F F'⌝) $$ [i kv Ht]
    · iexists W64 0, _, F
      simp only [named]
      iframe
      ipureintro
      refine ⟨by constructor <;> word, ?_⟩
      have h0 : sint.nat (W64 0) = 0 := by decide
      rw [h0, List.take_zero]; exact toksDeleting_nil γ K key e hm F
    wp_for IH
    wp_if_destruct
    · have Hlt : sint.nat n < cs.length := by
        obtain ⟨h1, h2⟩ := Hklen; simp at h1; word
      obtain ⟨c, Hci⟩ : ∃ c, cs[sint.nat n]? = some c := ⟨_, List.getElem?_eq_getElem Hlt⟩
      have Hpi : (cs.map CachedKv.p)[sint.nat n]? = some c.p := by simp [Hci]
      have Hcin : inRange key e c.kv.key = true :=
        Hkin c.kv (List.mem_map.2 ⟨c, List.mem_of_getElem? Hci, rfl⟩)
      have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z ksl.len := ⟨Hn.1, by assumption⟩
      simp only [Hbnd, and_self, ↓reduceIte]
      wp_apply wp_load_slice_index ksl (sint.Z n) _ _ c.p Hn.1 $$ [Hkps] as Hkps
      · iframe; ipureintro; exact Hpi
      ihave #Hc := (BigSepL.bigSepL_lookup (Φ := fun _ c => cachedKvOwn (GF := GF) c DFrac.discard) Hci) $$ Hcs
      iunfold cachedKvOwn at Hc
      icases Hc with ⟨%Hcp, #HK, #Hks, -⟩
      (try wp_auto)
      wp_apply wp_bytes_to_string c.keySl c.kv.key DFrac.discard $$ [$Hks] as -
      (try wp_auto)
      wp_apply hLD (lkvLeases lkv) γ.lc pfx (leasingX lkv γ) (leasingSeen γ) c.kv.key hdr hm
          (fun _ => iprop(∃ v' : Option LeaseVal, leasingToks γ K (tokSet F' c.kv.key v') ∗
            ⌜v' = none ∨ ∃ w, F' c.kv.key = some w ∧ v' = some (w.del hm)⌝))
          $$ [$Hlc $Hpeek $Hhdr Ht] as ⟨%_, -, %v', Ht, %Hv'⟩
      · iintro %st %h' HX
        imod leasingX_modify_step lkv γ st K F' c.kv.key (fun en => en.del h' hm)
          (fun w => w.del hm) (fun h => HK _ h Hcin) (fun en => val_del en h' hm)
          (fun w => (w.del_fields hm).1) $$ [$HX $Ht] with ⟨%v', HX, Ht, -, %Hv'⟩
        imodintro
        iframe HX
        iexists v'
        iframe Ht
        ipureintro; exact Hv'
      wp_for_post
      iframe
      iexists n + W64 1, c.p, tokSet F' c.kv.key v'
      simp only [named]
      iframe
      ipureintro
      refine ⟨by constructor <;> word, ?_⟩
      have hn1 : sint.nat (n + W64 1) = sint.nat n + 1 := by word
      have := toksDeleting_snoc HF Hcin Hv'
      rw [hn1, List.take_add_one]
      simpa [Hci] using this
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) < sint.Z rsl.len by
      constructor <;> word))]
    wp_apply wp_load_slice_index rsl (sint.Z (W64 1)) _ _ p1 (by decide) $$ [Hps] as -
    · iframe Hps; ipureintro; rfl
    wp_apply hGRD p1 w1 dr $$ [$Hpbi $Hu1 $Hw1]
    · ipureintro; exact Hp1
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iexists F'
    iframe Ht
    iright
    isplitr
    · ipureintro; rfl
    unfold deleteCommitted
    iexists r, s, hdr, hm, (rangeIn s (rangeDeleteOp key e)).length
    iframe
    iframe #
    ipureintro
    refine ⟨⟨Hdr, Hhm, rfl⟩, ⟨Hlor, Hr0, Hrmax, Hwf⟩, ?_⟩
    rw [rangeDeleteOp_key, rangeDeleteOp_end]
    refine toksDeleted_of_deleting Hene HF fun k hin hnd => Hkall k hin fun hmem => hnd ?_
    rw [List.take_of_length_le (by
      have h := Hklen.1
      simp only [List.length_map] at h ⊢
      word)]
    exact hmem

end proof

end leasing
end EtcdGrove
end Perennial
