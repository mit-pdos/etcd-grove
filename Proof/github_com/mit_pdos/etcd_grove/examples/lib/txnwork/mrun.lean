/-
Lean-first (no Rocq counterpart).

The proof of `mrun`: its four kinds. A transaction's run (`runTx`) needs the store and its results
below `2^63`: the store has at most `NKeys` entries (`kvs_length_le_wks`, from `GoodSt`) and the
results at most the input's size (`runTxL_top_res_le_size`, from `WorkIn`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.mrun
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.rangeAll
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.more
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.lookup
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.putIgn
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.prevOf
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.ClientOps
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.delRange
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.topTx
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.tooManyOps
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.branchOk
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.ignOk
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.runTx
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.ResLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open Classical

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- An output whose scalar fields are `m`'s, with its results and key-values. -/
theorem outOwn_intro (y : Output) (m : OutM) (rs : List TRes)
    (h : y.Err' = m.err ∧ y.Fail' = m.fail ∧ y.Rev' = m.rev ∧ y.N' = m.n ∧ y.Ok' = m.ok ∧
      y.Count' = m.count ∧ y.More' = m.more)
    (hp : y.Prev' = slice.nil := by rfl) (hpm : m.prev = [] := by rfl) :
    (y.Res' ↦*□ rs ∗ ([∗list] r;rm ∈ rs;m.res, tresOwn r rm) ∗ y.KVs' ↦*□ m.kvs : IProp GF) ⊢
      outOwn y m :=
  outOwn_mk y m rs h hp hpm

/-- An output without results. -/
theorem outOwn_nores (y : Output) (m : OutM) (hr : y.Res' = slice.nil) (hm : m.res = [])
    (h : y.Err' = m.err ∧ y.Fail' = m.fail ∧ y.Rev' = m.rev ∧ y.N' = m.n ∧ y.Ok' = m.ok ∧
      y.Count' = m.count ∧ y.More' = m.more)
    (hp : y.Prev' = slice.nil := by rfl) (hpm : m.prev = [] := by rfl) :
    (y.KVs' ↦*□ m.kvs : IProp GF) ⊢ outOwn y m := by
  iintro #Hk
  iapply outOwn_intro y m [] h hp hpm
  isplit
  · rw [hr]; iapply ownSlice_nil
  isplit
  · rw [hm]; iapply BigSepL2.bigSepL2_nil.2; iempintro
  · iexact Hk

/-- An output without results or key-values. -/
theorem outOwn_none (y : Output) (m : OutM) (hr : y.Res' = slice.nil) (hm : m.res = [])
    (hk : y.KVs' = slice.nil) (hkm : m.kvs = [])
    (h : y.Err' = m.err ∧ y.Fail' = m.fail ∧ y.Rev' = m.rev ∧ y.N' = m.n ∧ y.Ok' = m.ok ∧
      y.Count' = m.count ∧ y.More' = m.more)
    (hp : y.Prev' = slice.nil := by rfl) (hpm : m.prev = [] := by rfl) :
    ⊢ (outOwn y m : IProp GF) := by
  iapply outOwn_nores y m hr hm h hp hpm
  rw [hk, hkm]
  iapply ownSlice_nil

set_option hygiene false in
/-- A put that takes effect (after its flag's check). -/
local macro "mrun_put_tail" : tactic => `(tactic| (
    rw [hput hn]
    wp_apply +noauto wp_putIgn s.kvs' g.kvs DFrac.discard (s.rev' + W64 1) x.Key' x.Val' x.Ign' $$ []
      as %nk ⟨-, Hnk, -⟩
    · isplit
      · iexact Hk
      isplit
      · ipureintro; exact Hg.1
      · ipureintro; exact hplen
    ipersist Hnk
    wp_auto
    wp_apply wp_prevOf x m s.kvs' g.kvs DFrac.discard _ $$ [] as %pv ⟨-, #Hpv⟩
    · isplit
      · iexact Hin
      · iexact Hk
    try wp_auto
    iapply HΦ
    rw [← hKey, ← hVal, ← hIgn, ← Hr]
    isplit
    · iunfold storeOwn
      isplit
      · iexact Hnk
      · ipureintro; rfl
    isplit
    · iapply outOwn_mkP _ _ [] ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      dsimp only [zOut]
      isplit
      · iapply ownSlice_nil
      isplit
      · iapply BigSepL2.bigSepL2_nil.2; iempintro
      isplit
      · iapply ownSlice_nil
      · iexact Hpv
    · iapply ownSlice_nil))

theorem mrun.wp_proof (wp_rangeAll : rangeAll.spec (GF := GF) (hG := hG))
    (wp_more : more.spec (GF := GF) (hG := hG)) (wp_lookup : lookup.spec (GF := GF) (hG := hG))
    (wp_putIgn : putIgn.spec (GF := GF) (hG := hG)) (wp_prevOf : prevOf.spec (GF := GF) (hG := hG))
    (wp_delRange : delRange.spec (GF := GF) (hG := hG))
    (wp_topTx : topTx.spec (GF := GF) (hG := hG)) (wp_tooManyOps : tooManyOps.spec (GF := GF) (hG := hG))
    (wp_branchOk : branchOk.spec (GF := GF) (hG := hG)) (wp_ignOk : ignOk.spec (GF := GF) (hG := hG))
    (wp_runTx : runTx.spec (GF := GF) (hG := hG)) :
    mrun.spec (GF := GF) (hG := hG) := by
  intro x m s g
  wp_start as ⟨#Hin, %Hw, #Hs, %Hg⟩
  ihave %Hf := (show inOwn x m ⊢ ⌜x.Kind' = m.kind ∧ x.Key' = m.key ∧ x.Val' = m.val ∧
      x.End' = m.end_ ∧ x.Ign' = m.ign ∧ x.Opt' = m.opt⌝ from by
    iintro H; iunfold inOwn at H; icases H with ⟨%Hp, -⟩; ipureintro
    exact ⟨Hp.1, Hp.2.1, Hp.2.2.1, Hp.2.2.2.1, Hp.2.2.2.2.1, Hp.2.2.2.2.2.1⟩) $$ Hin
  obtain ⟨hK, hKey, hVal, hEnd, hIgn, hOpt⟩ := Hf
  iunfold storeOwn at Hs
  icases Hs with ⟨#Hk, %Hr⟩
  have hlen := kvs_length_le_wks g.kvs Hg.1 Hg.2
  wp_auto
  wp_if_destruct
  · -- a range
    obtain ⟨ra, hra⟩ : ∃ ra, ra = rangeAllL g.kvs m.key m.end_ m.opt := ⟨_, rfl⟩
    have e : mrunL m g =
        (g, { zOut with rev := g.rev, kvs := ra.1, count := ra.2, more := moreL m.opt ra.2 }, []) := by
      rw [hra]
      unfold mrunL; rw [if_pos (by rw [← hK]; exact Hif)]
    subst hra
    rw [hKey, hEnd, hOpt]
    wp_apply wp_rangeAll s.kvs' g.kvs DFrac.discard m.key m.end_ m.opt $$ [] as %out %cnt ⟨-, Hout, -, %Hcnt⟩
    · iexact Hk
    ipersist Hout
    wp_apply wp_more x.Opt' cnt
    iapply HΦ
    rw [e]
    isplit
    · iunfold storeOwn
      isplit
      · iexact Hk
      · ipureintro; exact Hr
    isplit
    · iapply outOwn_nores _ _ rfl rfl (by
        refine ⟨rfl, rfl, Hr, rfl, rfl, ?_, ?_⟩
        · rw [Hcnt]
        · rw [hOpt, Hcnt])
      dsimp only [rangeAllL]
      iexact Hout
    · iapply ownSlice_nil
  have H0 := Hif
  clear Hif
  have hm0 : m.kind ≠ W64 0 := by rw [← hK]; exact H0
  wp_if_destruct
  · -- a put
    have hm1 : m.kind = W64 1 := by rw [← hK]; exact Hif
    clear Hif
    have hput : (¬ (m.ign ≠ W64 0 ∧ (lookupL g.kvs m.key).2 = false)) →
        mrunL m g = (⟨putIgnL g.kvs (g.rev + W64 1) m.key m.val m.ign, g.rev + W64 1⟩,
          { zOut with rev := g.rev + W64 1, prev := prevOfL m g.kvs [] }, []) := by
      intro hn; unfold mrunL; rw [if_neg hm0, if_pos hm1, if_neg hn]
    have hplen : g.kvs.length + 1 < 2 ^ 63 := by omega
    wp_if_destruct
    · have hn : ¬ (m.ign ≠ W64 0 ∧ (lookupL g.kvs m.key).2 = false) := by
        rw [← hIgn]; intro h; exact h.1 Hif
      mrun_put_tail
    · have Hig : m.ign ≠ W64 0 := by rw [← hIgn]; exact Hif
      clear Hif
      wp_apply wp_lookup s.kvs' g.kvs DFrac.discard x.Key' $$ [] as %v %ok ⟨-, %Hlk⟩
      · isplit
        · iexact Hk
        · ipureintro; exact Hg.1
      cases ok
      · -- a flagged put of a missing key
        wp_auto
        have e : mrunL m g = (g, { zOut with fail := W64 1 }, []) := by
          unfold mrunL
          rw [if_neg hm0, if_pos hm1, if_pos ⟨Hig, by rw [← hKey, ← Hlk]⟩]
        iapply HΦ
        rw [e]
        isplit
        · iunfold storeOwn
          isplit
          · iexact Hk
          · ipureintro; exact Hr
        isplit
        · iapply outOwn_none _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · iapply ownSlice_nil
      · wp_auto
        have hn : ¬ (m.ign ≠ W64 0 ∧ (lookupL g.kvs m.key).2 = false) := by
          rw [← hKey, ← Hlk]; intro h; simp at h
        mrun_put_tail
  have H1 := Hif
  clear Hif
  have hm1 : m.kind ≠ W64 1 := by rw [← hK]; exact H1
  wp_if_destruct
  · -- a delete
    have hm2 : m.kind = W64 2 := by rw [← hK]; exact Hif
    clear Hif
    wp_apply +noauto wp_delRange s.kvs' g.kvs DFrac.discard x.Key' x.End' $$ [] as %nk %n ⟨-, Hnk, -, %Hn⟩
    · iexact Hk
    ipersist Hnk
    wp_auto
    have h0 : sint.Z (W64 0) = 0 := by word
    wp_if_destruct
    · have e : mrunL m g = (⟨(delRangeL g.kvs m.key m.end_).1, g.rev + W64 1⟩,
          { zOut with rev := g.rev + W64 1, n := (delRangeL g.kvs m.key m.end_).2, prev := prevOfL m g.kvs m.end_ },
          []) := by
        unfold mrunL; rw [if_neg hm0, if_neg hm1, if_pos hm2]; (try simp only)
        rw [if_pos (by rw [← hKey, ← hEnd, ← Hn]; omega)]
      wp_apply wp_prevOf x m s.kvs' g.kvs DFrac.discard x.End' $$ [] as %pv ⟨-, #Hpv⟩
      · isplit
        · iexact Hin
        · iexact Hk
      try wp_auto
      iapply HΦ
      rw [e, ← hKey, ← hEnd, ← Hr]
      isplit
      · iunfold storeOwn
        isplit
        · dsimp only [delRangeL]; iexact Hnk
        · ipureintro; rfl
      isplit
      · iapply outOwn_mkP _ _ [] ⟨rfl, rfl, rfl, Hn, rfl, rfl, rfl⟩
        dsimp only [zOut]
        isplit
        · iapply ownSlice_nil
        isplit
        · iapply BigSepL2.bigSepL2_nil.2; iempintro
        isplit
        · iapply ownSlice_nil
        · iexact Hpv
      · iapply ownSlice_nil
    · have e : mrunL m g = (g, { zOut with rev := g.rev, n := W64 0 }, []) := by
        unfold mrunL; rw [if_neg hm0, if_neg hm1, if_pos hm2]; (try simp only)
        rw [if_neg (by rw [← hKey, ← hEnd, ← Hn]; omega)]
      iapply HΦ
      rw [e]
      isplit
      · iunfold storeOwn
        isplit
        · iexact Hk
        · ipureintro; exact Hr
      isplit
      · iapply outOwn_none _ _ rfl rfl rfl rfl ⟨rfl, rfl, Hr, rfl, rfl, rfl, rfl⟩
      · iapply ownSlice_nil
  · -- a transaction
    have hm2 : m.kind ≠ W64 2 := by rw [← hK]; exact Hif
    clear Hif
    wp_apply wp_topTx x m $$ [] as %t #Ht
    · iexact Hin
    ihave %Hidx := (show txOwn t (topTxL m) ⊢ ⌜sint.Z t.idx' = (topTxL m).idx ∧ -1 ≤ (topTxL m).idx⌝ from by
      iintro H; iunfold txOwn at H; icases H with ⟨-, -, -, %Hp⟩; ipureintro; exact Hp) $$ Ht
    ihave #Hth := (show txOwn t (topTxL m) ⊢ t.then' ↦*□ (topTxL m).thn from by
      iintro H; iunfold txOwn at H; icases H with ⟨-, #H1, -, -⟩; iexact H1) $$ Ht
    ihave #Hel := (show txOwn t (topTxL m) ⊢ t.els' ↦*□ (topTxL m).els from by
      iintro H; iunfold txOwn at H; icases H with ⟨-, -, #H1, -⟩; iexact H1) $$ Ht
    have hTx : mrunL m g = (if tooManyOpsL m (topTxL m) (W64 128) then (g, { zOut with fail := W64 3 }, [])
        else if Bool.or (!(branchOkL m (topTxL m).idx (topTxL m).thn).2)
            (!(branchOkL m (topTxL m).idx (topTxL m).els).2) then (g, { zOut with fail := W64 2 }, [])
        else if !ignOkL m g.kvs (topTxL m) then (g, { zOut with fail := W64 1 }, [])
        else
          ((⟨(runTxL m g.kvs g.kvs (g.rev + W64 1) (topTxL m)).1,
              if (runTxL m g.kvs g.kvs (g.rev + W64 1) (topTxL m)).2.2.2.1 then g.rev + W64 1 else g.rev⟩ : GSt),
            { zOut with
              rev := if (runTxL m g.kvs g.kvs (g.rev + W64 1) (topTxL m)).2.2.2.1 then g.rev + W64 1 else g.rev,
              ok := (runTxL m g.kvs g.kvs (g.rev + W64 1) (topTxL m)).2.2.2.2,
              res := (runTxL m g.kvs g.kvs (g.rev + W64 1) (topTxL m)).2.1 },
            (runTxL m g.kvs g.kvs (g.rev + W64 1) (topTxL m)).2.2.1)) := by
      unfold mrunL; rw [if_neg hm0, if_neg hm1, if_neg hm2]
    wp_apply wp_tooManyOps x m t (topTxL m) (W64 128) $$ []
    · isplit
      · iexact Hin
      · iexact Ht
    cases htm : tooManyOpsL m (topTxL m) (W64 128)
    case true =>
      -- too many operations
      wp_auto
      rw [htm, if_pos rfl] at hTx
      iapply HΦ
      rw [hTx]
      isplit
      · iunfold storeOwn
        isplit
        · iexact Hk
        · ipureintro; exact Hr
      isplit
      · iapply outOwn_none _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · iapply ownSlice_nil
    rw [htm, if_neg Bool.false_ne_true] at hTx
    wp_auto
    wp_apply wp_branchOk x m t.idx' t.then' (topTxL m).thn $$ [] as %w1 %ok1 ⟨-, %Hok1⟩
    · isplit
      · iexact Hin
      isplit
      · ipureintro; exact ⟨Hw, by rw [Hidx.1]; exact Hidx.2⟩
      · iexact Hth
    wp_apply wp_branchOk x m t.idx' t.els' (topTxL m).els $$ [] as %w2 %ok2 ⟨-, %Hok2⟩
    · isplit
      · iexact Hin
      isplit
      · ipureintro; exact ⟨Hw, by rw [Hidx.1]; exact Hidx.2⟩
      · iexact Hel
    rw [Hidx.1] at Hok1 Hok2
    rw [← Hok1, ← Hok2] at hTx
    by_cases hb : ok1 = true ∧ ok2 = true
    case neg =>
      have hbad : Bool.or (!ok1) (!ok2) = true := by
        cases ok1 <;> cases ok2 <;> simp_all
      rw [if_pos hbad] at hTx
      (cases ok1 <;> cases ok2) <;> (try (exfalso; exact hb ⟨rfl, rfl⟩)) <;> wp_auto <;>
      · iapply HΦ
        rw [hTx]
        isplit
        · iunfold storeOwn
          isplit
          · iexact Hk
          · ipureintro; exact Hr
        isplit
        · iapply outOwn_none _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · iapply ownSlice_nil
    obtain ⟨rfl, rfl⟩ := hb
    rw [if_neg (by decide)] at hTx
    wp_auto
    wp_apply wp_ignOk x m s.kvs' g.kvs t (topTxL m) $$ []
    · isplit
      · iexact Hin
      isplit
      · iexact Hk
      isplit
      · ipureintro; exact Hg.1
      · iexact Ht
    cases hio : ignOkL m g.kvs (topTxL m)
    case false =>
      -- a flagged put of a missing key
      wp_auto
      rw [hio, if_pos (by decide)] at hTx
      iapply HΦ
      rw [hTx]
      isplit
      · iunfold storeOwn
        isplit
        · iexact Hk
        · ipureintro; exact Hr
      isplit
      · iapply outOwn_none _ _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · iapply ownSlice_nil
    rw [hio, if_neg (by decide)] at hTx
    wp_auto
    have hres := runTxL_top_res_le_size m Hw g.kvs g.kvs (g.rev + W64 1)
    have hsz := Hw.2.1
    wp_apply wp_runTx x m s.kvs' s.kvs' g.kvs g.kvs (s.rev' + W64 1) t (topTxL m) $$ []
      as %kvs %res %ops %ch %ok ⟨#Hkvs, Hres, #Hops, %Hch⟩
    · isplit
      · iexact Hin
      isplit
      · ipureintro; exact Hw
      isplit
      · iexact Hk
      isplit
      · iexact Hk
      isplit
      · ipureintro; exact ⟨Hg.1, Hg.1, by rw [Hr]; omega⟩
      · iexact Ht
    icases Hres with ⟨%rs, #Hrs, #Hrso⟩
    rw [Hr] at Hch
    rw [Hr]
    obtain ⟨hch, hok⟩ := Hch
    subst hok
    cases ch
    all_goals wp_auto
    all_goals iapply HΦ
    all_goals rw [hTx, ← hch]
    all_goals simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals try rw [Hr]
    all_goals (
      isplit
      · iunfold storeOwn
        isplit
        · iexact Hkvs
        · ipureintro; rfl
      isplit
      · iapply outOwn_intro _ _ rs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        isplit
        · iexact Hrs
        isplit
        · iexact Hrso
        · dsimp only [zOut]; iapply ownSlice_nil
      · iexact Hops)

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
