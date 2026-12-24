/- Lean-first (no Rocq counterpart); #102 item 13, 2026-12-24.

The proof of `stmTransfer`: `NewSTM` with the update `stmXferUpdate` (two receipts of its steps for the puts it may make),
whose closure, run on any state of the reads, has moved a part of a balance when it returns `nil` (`StmXfer`). The tokens
of a committed transfer go to the counters, with what they say of the puts so far (`stmToks_record`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.stmTransfer
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.stmKey
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.stmBalance
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.pickInt
public import Spec.go_etcd_io.etcd.client.v3.concurrency.NewSTM
public import Spec.go_etcd_io.etcd.client.v3.concurrency.WithAbortContext
public import Spec.go_etcd_io.etcd.client.v3.concurrency.WithIsolation
public import Spec.strconv.Itoa
public import Perennial.Spec.context.Background
public import Perennial.Proof.context.Link
public import Perennial.Proof.context.Results
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Proof.ReceiptTactics

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist concurrency internal.strconv
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- An attempt that has named no key has read and written nothing. -/
theorem stmSt_empty {st : STMSt} (h : STMSizeOk st) (h0 : st.n = 0) : st.writes = ∅ := by
  obtain ⟨-, rk, wk, hl, -, hw, -⟩ := h
  have : wk = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst this
  apply GMap.ext
  intro k
  cases hk : st.writes.lookup k with
  | none => rfl
  | some w => exact absurd (hw k (by rw [show st.writes !! k = some w from hk]; rfl)) (by simp)

/-- **What the closure did when it returned `nil`**: the first `Get`, a part `x` taken from the balance, the second
`Get` (of what the first `Put` wrote, if the accounts are the same), and the second `Put`. -/
theorem stmXfer_intro {i j : Nat} (hi : i < 4) (hj : j < 4) {st st1 st3 : STMSt} {v1 v2 : GoString} {a b x : Int}
    {n2 n4 : Nat} (h0 : st.writes = ∅) (h1 : GetPost [stmKeyOf i] st v1 st1) (ha : stmBal v1 = some a)
    (hx : 0 ≤ x ∧ x ≤ a)
    (h2 : GetPost [stmKeyOf j] { st1 with
      writes := GMap.insert (stmKeyOf i) (.put (fmtInt (W64 (a - x)) (W64 10)) (W64 0)) st1.writes, n := n2 } v2 st3)
    (hb : stmBal v2 = some b) :
    StmXfer i j { st3 with
      writes := GMap.insert (stmKeyOf j) (.put (fmtInt (W64 (b + x)) (W64 10)) (W64 0)) st3.writes, n := n4 } := by
  obtain ⟨hw1, -, -, -, hr1⟩ := h1
  obtain ⟨hw2, hg2, -, -, hr2⟩ := h2
  obtain ⟨k, hk, hr1⟩ := hr1 (by simp)
  obtain rfl := List.mem_singleton.1 hk
  rw [h0] at hw1 hr1
  rcases hr1 with ⟨w, hw, -⟩ | ⟨-, e, he, rfl⟩
  · cases hw
  have hra := stmBal_range ha
  refine ⟨hi, hj, e, a, x, hg2.1 _ _ he, ha, hx.1, hx.2, ?_⟩
  obtain ⟨k, hk, hr2⟩ := hr2 (by simp)
  obtain rfl := List.mem_singleton.1 hk
  simp only at hw2 hr2 ⊢
  rw [hw2, hw1]
  rw [hw1] at hr2
  split
  · rename_i hij
    subst hij
    rw [GMap.lookup_insert] at hr2
    rcases hr2 with ⟨w, hw, rfl⟩ | ⟨h, -⟩
    · cases hw
      simp only [WriteM.val] at hb
      rw [stmBal_fmt (by omega)] at hb
      cases hb
      rw [show a - x + x = a by omega]
      apply GMap.ext
      intro k
      by_cases hk : k = stmKeyOf i
      · subst hk
        exact (GMap.lookup_insert ..).trans (GMap.lookup_insert ..).symm
      · exact ((GMap.lookup_insert_ne _ _ (Ne.symm hk)).trans (GMap.lookup_insert_ne _ _ (Ne.symm hk))).trans
          (GMap.lookup_insert_ne _ _ (Ne.symm hk)).symm
    · cases h
  · rename_i hij
    have hne : stmKeyOf i ≠ stmKeyOf j := fun h => hij (stmKeyOf_inj hi hj h)
    rw [GMap.lookup_insert_ne _ _ hne] at hr2
    rcases hr2 with ⟨w, hw, -⟩ | ⟨-, e', he', rfl⟩
    · cases hw
    exact ⟨e', b, he', hb, rfl⟩

theorem stmCnt_add1 {ks ks' : List Nat} (h : ks'.length = 1) :
    W64 (ks.length : Int) + W64 1 = W64 ((ks ++ ks').length : Int) := by
  rw [List.length_append, h]; word

theorem stmCnt_add2 {ks ks' : List Nat} (h : ks'.length = 2) :
    W64 (ks.length : Int) + W64 1 + W64 1 = W64 ((ks ++ ks').length : Int) := by
  rw [List.length_append, h]; word

/-- A `Put` with no options. -/
theorem stmPut_ok (k v : GoString) : PutOptsOk k v [] ∧ (opPutModel k v []).leaseID = W64 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
    simp [OpFull.putPanics, txnOpOf, opPutModel, opFold, OpFull.putInit, OpFull.newOp, OpModel.zero]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem stmTransfer.wp_proof
    (wp_stmKey : stmKey.spec (GF := GF) (hG := hG))
    (wp_stmBalance : stmBalance.spec (GF := GF) (hG := hG))
    (wp_pickInt : pickInt.spec (GF := GF) (hG := hG))
    (wp_Itoa : EtcdGrove.strconv.Itoa.spec (GF := GF) (hG := hG))
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_WithAbortContext : WithAbortContext.spec (GF := GF) (hG := hG))
    (wp_WithIsolation : WithIsolation.spec (GF := GF) (hG := hG))
    (wp_NewSTM : ∀ [EtcdModel GF], NewSTM.spec (GF := GF) (hG := hG))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    stmTransfer.spec (GF := GF) (hG := hG) := by
  intro EM cl cnt f t lm γ γm γt hrb hAs hf ht
  wp_start as ⟨Hlt, #Hcl, #Hcnt⟩
  iunfold isStmClient at Hcl
  icases Hcl with ⟨#Hstm, #Hlo, #Hinv⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Pstr : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  ihave #Pcc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency $$ []
  · iPkgInit
  iunfold isStmCount at Hcnt
  icases Hcnt with ⟨%γl, #Hmu⟩
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %gctx %gcd %gcancel ⟨#Hgcancel, -, -, #Hgctx, #Hgmd⟩
  (try wp_auto)
  ipersist cnt
  ipersist «from»
  ipersist to
  wp_apply +noauto wp_WithAbortContext gctx gcd $$ [] as %o1 #Ho1
  · iframe #
  wp_take_receipt as Hr1
  wp_apply +noauto wp_pickInt as %lvl %Hlvl
  wp_take_receipt as Hr2
  wp_apply wp_WithIsolation lvl as %o2 #Ho2
  (try wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨Hosl, -⟩
  ipersist Hosl
  (try wp_auto)
  generalize hosl : slice.mk osl _ _ = optsSl
  ihave #Hopts : stmOptsAt optsSl [id, withIsoM lvl] $$ []
  · iunfold stmOptsAt
    iexists _
    iframe Hosl
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %f %g %Hf %Hg
    rcases i with _ | _ | i
    · cases Hf; cases Hg; iexact Ho1
    · cases Hf; cases Hg; iexact Ho2
    · simp at Hf
  have hl3 := Hlvl.2.1 (by decide)
  have hlv : lvl ≠ isoRC := by intro h; rw [h] at hl3; exact absurd hl3 (by decide)
  have hlvl : isoValid lvl := by
    unfold isoValid
    have h0 := Hlvl.1
    have h3 : sint.Z (W64 3) = 3 := by decide
    rcases (by omega : sint.Z lvl = 0 ∨ sint.Z lvl = 1 ∨ sint.Z lvl = 2) with h | h | h
    · left; word
    · right; left; word
    · right; right; left; word
  ihave #Hupd := stmXferUpdate γ γm γt lm (sint.nat f) (sint.nat t) lvl (W64 0) hrb hlv $$ Hinv
  have hf4 : sint.nat f < 4 := by word
  have ht4 : sint.nat t < 4 := by word
  have hlen : ∀ i : Nat, (stmKeyOf i).length ≤ stmKeyMax := fun i =>
    Nat.le_trans (stmKeyOf_length i) (by decide)
  ihave #Hon := optsAt_nil (GF := GF)
  wp_apply (wp_NewSTM (kvPfxView γ lm) cl stmPfx 0 _ (StmXfer (sint.nat f) (sint.nat t)) optsSl [id, withIsoM lvl] (W64 0)
    iprop(⧗ 2) (fun _ _ _ _ => iprop(∃ ks, stmToks (Gg := hG.goose_globalGS) γt ks ∗
      ⌜ks.length = stmXferPuts (sint.nat f) (sint.nat t)⌝))) $$ [Hr1 Hr2] as %resp %err Hres
  · iframe #
    isplitl []
    rotate_left
    · isplitl []
      · ipureintro
        exact ⟨hlvl, by simp [stmOptsFold, withIsoM, STMOpts.init]⟩
      isplitl []
      · ipureintro
        simp [stmOptsFold, withIsoM, STMOpts.init]
      isplitl [Hr1 Hr2]
      · iapply (receipt_add (GF := GF) 1 1).2
        iframe Hr1 Hr2
      rw [show (stmOptsFold [id, withIsoM lvl] STMOpts.init).iso = lvl from rfl]
      iexact Hupd
    -- the closure
    unfold applySpec
    imodintro
    iintro %lv %p %st #Hm
    wp_start_folded as ⟨Hlt, Hst, %Hn0⟩
    icases stmState_sizeOk _ _ _ _ _ $$ Hst with ⟨Hst, %Hsz⟩
    have hn0 : st.n = 0 := by omega
    have hw0 := stmSt_empty Hsz.1 hn0
    iunfold stmMethods at Hm
    icases Hm with ⟨#HGet, #HPut, -⟩
    simp only [stmIface]
    wp_auto
    wp_apply wp_Lock γl _ (stmCountInv γm γt cnt) $$ [] as ⟨Hown, HC⟩
    · iframe #
    iunfold stmCountInv at HC
    icases HC with ⟨%ks, %r, %au, Hp, Hrn, Hau, Hks, #Hlb⟩
    (try wp_auto)
    wp_apply wp_Unlock γl _ (stmCountInv γm γt cnt) $$ [Hown Hp Hrn Hau Hks]
    · iframe Hmu Hown
      inext
      iapply stmCountInv_close γm γt cnt ks _ _ _ rfl
      iframe Hp Hrn Hau Hks Hlb
    (try wp_auto)
    wp_apply wp_stmKey f hf.1
    (try wp_auto)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    ipersist Hsl1
    (try wp_auto)
    generalize hsl1 : slice.mk sl1 _ _ = s1
    -- the first account's balance
    ihave #HGet1 := HGet $$ %st %s1 %([stmKeyOf (sint.nat f)])
    wp_apply HGet1 $$ [$Hst $Hlt] as %r1 ⟨Hlt, Hr⟩
    · iframe Hsl1
      ipureintro
      refine ⟨fun k hk => by rw [List.mem_singleton.1 hk]; exact stmKeyOf_pfx _, ?_, fun k hk => ?_, by simp⟩
      · simp [hn0, stmCallMax]
      · rw [List.mem_singleton.1 hk]; exact hlen _
    iunfold stmRet at Hr
    icases Hr with (⟨%v1, %Hv1, %st1, Hst, %Hg1⟩ | %Hab)
    rotate_left
    · obtain ⟨err, Hne, rfl⟩ := Hab
      unfold stmAbort
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iapply stmRet_abort _ Hne
    subst Hv1
    (try wp_auto)
    wp_apply wp_stmBalance v1 as %aw %e1 %Hb1
    (try wp_auto)
    rcases Hb1 with ⟨rfl, a, ha, rfl⟩ | ⟨hne, -⟩
    rotate_left
    · cases e1 with
      | nil => exact absurd rfl hne
      | ok ei => ?_
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iapply stmRet_ret (V := GoInterface)
      iexists st1
      iframe Hst
      ipureintro
      intro h; cases h
    (try wp_auto)
    have har := stmBal_range ha
    wp_apply wp_pickInt as %xw %Hxw
    (try wp_auto)
    have hx1 := Hxw.2.1 (by word)
    have hxr : 0 ≤ sint.Z xw ∧ sint.Z xw ≤ a := ⟨Hxw.1, by word⟩
    generalize hxe : sint.Z xw = x at hxr
    -- the first write
    wp_apply wp_stmKey f hf.1
    (try wp_auto)
    wp_apply wp_Itoa as %s2 %Hs2
    (try wp_auto)
    have hs2 : s2 = fmtInt (W64 (a - x)) (W64 10) := by
      rw [Hs2]; congr 1; rw [← hxe]; word
    subst hs2
    have hfl : ∀ n : w64, (fmtInt n (W64 10)).length ≤ stmKeyMax := fun n =>
      Nat.le_trans (fmtInt_length_le n _) (by decide)
    ihave #HPut1 := HPut $$ %st1 %(stmKeyOf (sint.nat f)) %(fmtInt (W64 (a - x)) (W64 10)) %slice.nil %([])
    have hn1 : st1.n = 1 := by have := Hg1.2.2.1; simpa [hn0] using this
    wp_apply HPut1 $$ [$Hst] as Hst
    · iframe Hon
      ipureintro
      refine ⟨⟨stmKeyOf_pfx _, (stmPut_ok _ _).1⟩, ⟨?_, fun k hk => ?_, fun v hv => ?_⟩, Or.inl (stmPut_ok _ _).2⟩
      · simp [hn1, stmCallMax]
      · rw [List.mem_singleton.1 hk]; exact hlen _
      · rw [List.mem_singleton.1 hv]; exact hfl _
    rw [(stmPut_ok _ _).2]
    (try wp_auto)
    wp_apply wp_stmKey t ht.1
    (try wp_auto)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    ipersist Hsl2
    (try wp_auto)
    generalize hsl2 : slice.mk sl2 _ _ = s3
    -- the second account's
    ihave #HGet2 := HGet $$ %_ %s3 %([stmKeyOf (sint.nat t)])
    wp_apply HGet2 $$ [$Hst $Hlt] as %r2 ⟨Hlt, Hr⟩
    · iframe Hsl2
      ipureintro
      refine ⟨fun k hk => by rw [List.mem_singleton.1 hk]; exact stmKeyOf_pfx _, ?_, fun k hk => ?_, by simp⟩
      · simp [hn1, stmCallMax]
      · rw [List.mem_singleton.1 hk]; exact hlen _
    iunfold stmRet at Hr
    icases Hr with (⟨%v2, %Hv2, %st3, Hst, %Hg2⟩ | %Hab)
    rotate_left
    · obtain ⟨err, Hne, rfl⟩ := Hab
      unfold stmAbort
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iapply stmRet_abort _ Hne
    subst Hv2
    (try wp_auto)
    wp_apply wp_stmBalance v2 as %bw %e2 %Hb2
    (try wp_auto)
    rcases Hb2 with ⟨rfl, b, hb, rfl⟩ | ⟨hne, -⟩
    rotate_left
    · cases e2 with
      | nil => exact absurd rfl hne
      | ok ei => ?_
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iapply stmRet_ret (V := GoInterface)
      iexists st3
      iframe Hst
      ipureintro
      intro h; cases h
    (try wp_auto)
    wp_apply wp_stmKey t ht.1
    (try wp_auto)
    wp_apply wp_Itoa as %s4 %Hs4
    (try wp_auto)
    have hs4 : s4 = fmtInt (W64 (b + x)) (W64 10) := by
      rw [Hs4]; congr 1; rw [← hxe]; word
    subst hs4
    ihave #HPut2 := HPut $$ %st3 %(stmKeyOf (sint.nat t)) %(fmtInt (W64 (b + x)) (W64 10)) %slice.nil %([])
    have hn3 : st3.n = 3 := by have := Hg2.2.2.1; simpa [hn1] using this
    wp_apply HPut2 $$ [$Hst] as Hst
    · iframe Hon
      ipureintro
      refine ⟨⟨stmKeyOf_pfx _, (stmPut_ok _ _).1⟩, ⟨?_, fun k hk => ?_, fun v hv => ?_⟩, Or.inl (stmPut_ok _ _).2⟩
      · simp [hn3, stmCallMax]
      · rw [List.mem_singleton.1 hk]; exact hlen _
      · rw [List.mem_singleton.1 hv]; exact hfl _
    rw [(stmPut_ok _ _).2]
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iapply stmRet_ret (V := GoInterface)
    iexists _
    iframe Hst
    ipureintro
    intro _
    exact stmXfer_intro hf4 ht4 hw0 Hg1 ha hxr Hg2 hb
  -- the counters
  (try wp_auto)
  wp_apply wp_Lock γl _ (stmCountInv γm γt cnt) $$ [] as ⟨Hown, HC⟩
  · iframe #
  iunfold stmCountInv at HC
  icases HC with ⟨%ks, %r, %au, Hp, Hrn, Hau, Hks, #Hlb⟩
  (try wp_auto)
  iunfold stmResult at Hres
  icases Hres with (%Hne | ⟨%Heq, %st, %Hx, Hres⟩)
  · cases err with
    | nil => exact absurd rfl Hne
    | ok ei => ?_
    (try wp_auto)
    wp_apply wp_Unlock γl _ (stmCountInv γm γt cnt) $$ [Hown Hp Hrn Hau Hks]
    · iframe Hmu Hown
      inext
      iapply stmCountInv_close γm γt cnt ks _ _ _ rfl
      iframe Hp Hrn Hau Hks Hlb
    (try wp_auto)
    wp_apply Hgcancel
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Heq
  iunfold stmOutcome at Hres
  icases Hres with ⟨%R, %s, %s', %ops, -, -, -, %Hc, -, HPost⟩
  rw [stmXfer_wrote Hx Hc.2.2.1 R s]
  simp only [↓reduceIte]
  icases HPost with ⟨%ks', Hks', %Hl'⟩
  ihave Hks := stmToks_append (Gg := hG.goose_globalGS) γt ks ks' $$ [Hks Hks']
  · iframe Hks Hks'
  imod stmToks_record γ γm γt (ks ++ ks') $$ [Hks] with ⟨Hks, #Hlb'⟩
  · iframe Hks Hinv
  (try wp_auto)
  by_cases hft : f = t
  · have hl1 : ks'.length = 1 := by rw [Hl', stmXferPuts, ite_eq_left (by rw [hft])]
    simp only [hft, _root_.decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    wp_apply wp_Unlock γl _ (stmCountInv γm γt cnt) $$ [Hown Hp Hrn Hau Hks]
    · iframe Hmu Hown
      inext
      iapply stmCountInv_close γm γt cnt (ks ++ ks') (W64 (ks.length : Int) + W64 1) r au (stmCnt_add1 hl1)
      iframe Hp Hrn Hau Hks Hlb'
    (try wp_auto)
    wp_apply Hgcancel
    (try wp_auto)
    iapply HΦ; iframe Hlt
  · have hl2 : ks'.length = 2 := by rw [Hl', stmXferPuts, ite_eq_right (fun h => hft (by word))]
    simp only [hft, _root_.decide_false, Bool.not_false, ↓reduceIte]
    (try wp_auto)
    wp_apply wp_Unlock γl _ (stmCountInv γm γt cnt) $$ [Hown Hp Hrn Hau Hks]
    · iframe Hmu Hown
      inext
      iapply stmCountInv_close γm γt cnt (ks ++ ks') (W64 (ks.length : Int) + W64 1 + W64 1) r au (stmCnt_add2 hl2)
      iframe Hp Hrn Hau Hks Hlb'
    (try wp_auto)
    wp_apply Hgcancel
    (try wp_auto)
    iapply HΦ; iframe Hlt

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
