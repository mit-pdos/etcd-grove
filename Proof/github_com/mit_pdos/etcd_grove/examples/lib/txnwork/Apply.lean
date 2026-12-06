/-
Lean-first (no Rocq counterpart).

The proof of `Apply(cli, input)` over the extended model and lintest's commit-then-answer
`decApplySpec` (rewritten 2026-12-06, kvscw-tw19, #84; the commits are `ApplySteps.lean`'s). `NewProph()`
gives a prophecy of the `ResolveBool` at the end (`!out.Err`, the call's outcome), and the commit is
chosen by the input's kind and the prophecy's head before `call` is called:

- the prophecy says error: commit at once (`err_commit`: a write as pending, its update the pending
  write's; a transaction the model does not write, its update a no-op; a read, or a transaction the
  handler's check refuses, no update); at return the answer is the failure;
- a transaction the handler's check refuses (`staticRef`), prophecy `ok`: commit at once
  (`okNow_commit`), the call given `Q` false, so that it can only return the refusal, which the model
  allows at every store;
- a write (a put, a delete, or a writing transaction whose puts `txnPlain` admits), prophecy `ok`:
  the call's update commits at the server's apply (`write_ok_au`), its result `wQ` the continuation for
  the answers the model allows at that state, which `call`'s spec gives;
- a read (a range, or a read-only transaction), prophecies `ok` and revision `R`: the persistent read
  update commits at its first firing at revision `R` (`read_ok_au`, the call invariant `callInv`);
  after the reply, whose revision is the state's (`outOkAt_rev`), `ResolveU64` gives `R` the reply's
  revision, so the commit bit holds the state the reply was read at, and `Apply` takes the
  continuation (`callInv_take`).

**The one case left open**: a writing transaction with a put `txnPlain` does not admit (`txnKeepW`: Gen's
IgnoreLease puts in a transaction), for which `call` cannot be given an update (`txn.Commit.spec` has no
arm for it). It is `txnKeepWrite_pending`, proved by `sorry` until P5 is decided (kvscw srv-status
"## p5").
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Apply
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.call
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.isWrite
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.ApplySteps
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Proph
public import Perennial.Proof.github_com.goose_lang.primitive.Link

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.anishathalye.porcupine go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork client
open Classical

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- **The case left open** (see the file header): `Apply` of a writing transaction with a keep-lease
put. -/
theorem txnKeepWrite_pending (wp_call : call.spec (GF := GF) (hG := hG))
    (wp_isWrite : isWrite.spec (GF := GF) (hG := hG)) :
    txnKeepWrite_pending.law (GF := GF) (hG := hG) := by
  sorry

theorem Apply.wp_proof (wp_call : call.spec (GF := GF) (hG := hG))
    (wp_isWrite : isWrite.spec (GF := GF) (hG := hG)) :
    Apply.spec (GF := GF) (hG := hG) := by
  intro γ cl api γk hAs
  iintro #Hpkg #Pcli #Hcl #Hsn #Hinv
  iintro %i
  imodintro
  iintro %Φ ⟨Hin, Hlt⟩ HAU
  iunfold genInOk at Hin
  icases Hin with ⟨%x, %m, ⟨%hi, %hg⟩, #Hx⟩
  subst hi
  by_cases hK : txnKeepW m
  · iapply (txnKeepWrite_pending wp_call wp_isWrite γ cl api γk x m Φ hAs hg hK)
      $$ Hpkg Pcli Hcl Hsn Hinv Hx Hlt
    unfold linU linK
    iexact HAU
  have hw4 := genIn_workIn m hg
  wp_func_call
  wp_call
  wp_auto_lc 2
  wp_apply (linkv.wp_NewProph_typed (τ := Bool) github_com.goose_lang.primitive.wp_NewProph)
    as %p %xs Hp
  wp_apply (linkv.wp_NewProph_typed (τ := w64) github_com.goose_lang.primitive.wp_NewProph)
    as %rp %rs Hrp
  by_cases Hok : xs.head? = some true
  rotate_left
  · ---------------------------------------------------------------------------------------------
    -- the prophecy says error: commit now
    iapply fupd_wp
    imod (err_commit γ γk (boxIn x) m hg hK Φ) $$ [HAU] with ⟨HE, Hau⟩
    · iframe Hinv
      unfold linU linK
      iexact HAU
    imodintro
    (try wp_auto)
    wp_apply (wp_call cl api γk x m (fun _ => iprop(True)) hAs hg) $$ [$Hlt Hau]
      as %y ⟨Hlt, Hy⟩
    · iframe #
      iexact Hau
    ihave Hy2 : iprop(∃ ym : OutM, outOwn y ym) $$ [Hy]
    · icases Hy with (#Hy | ⟨%ym, #Hym, -⟩)
      · iexists errOutM
        iexact Hy
      · iexists ym
        iexact Hym
    icases Hy2 with ⟨%ym, #Hym⟩
    ihave %hye := outOwn_fields y ym $$ Hym
    cases he : y.Err'
    · simp only [Bool.not_false]
      wp_pures
      (try wp_auto)
      wp_apply (wp_isWrite x m)
      · iexact Hx
      cases isWriteL m
      all_goals
        wp_auto
        wp_apply (linkv.wp_ptr_ResolveBool_typed
          github_com.goose_lang.primitive.ProphId.wp_ResolveBool p_ptr _ p xs _) $$ [p Hp]
          as %xs' ⟨%Hxs, -, -⟩
        · iframe
        simp [Hxs, he] at Hok
    · wp_auto
      wp_apply (linkv.wp_ptr_ResolveBool_typed github_com.goose_lang.primitive.ProphId.wp_ResolveBool
        p_ptr _ p xs _) $$ [p Hp] as %xs' ⟨%Hxs, -, -⟩
      · iframe
      wp_apply (linkv.wp_ptr_ResolveU64_typed github_com.goose_lang.primitive.ProphId.wp_ResolveU64
        rp_ptr _ rp rs _) $$ [rp Hrp] as %rs' ⟨%Hrs, -, -⟩
      · iframe
      ihave #Hd : txnDOk (boxIn x) (boxOut y) (m, .err) $$ []
      · iapply txnDOk_intro x y m ym _ (ansOf_errT ym (by rw [← hye.1, he])) hw4
        isplitl []
        · iexact Hx
        · iexact Hym
      iunfold contErr at HE
      iapply HE $$ %(boxOut y) Hd Hlt
  by_cases hs : staticRef m
  · -------------------------------------------------------------------------------------------
    -- a transaction the handler's check refuses, prophecy `ok`: commit now
    obtain ⟨hk3, hd⟩ := hs
    obtain ⟨hchk, -, -, -, hser, htm⟩ := genIn_txn m hg hk3
    have hall : ∀ st, (mrunL m st).1 = st := fun st => by
      rw [mrunL_txn_dup m hchk hk3 st htm hd]
    iapply fupd_wp
    imod (okNow_commit γ γk (boxIn x) m hall Φ) $$ [HAU] with ⟨%st0, HK⟩
    · iframe Hinv
      unfold linU linK
      iexact HAU
    imodintro
    ihave Hau := callUpd_ref (GF := GF) γk m (fun _ => iprop(False)) ⟨hk3, hd⟩
    (try wp_auto)
    wp_apply (wp_call cl api γk x m (fun _ => iprop(False)) hAs hg) $$ [$Hlt Hau]
      as %y ⟨Hlt, Hy⟩
    · iframe #
    icases Hy with (#Hy | ⟨%ym, #Hym, Hy⟩)
    · -- an unknown outcome: contradicts the prophecy
      ihave %hye := outOwn_fields y errOutM $$ Hy
      have he : y.Err' = true := hye.1
      simp only [he]
      wp_auto
      wp_apply (linkv.wp_ptr_ResolveBool_typed github_com.goose_lang.primitive.ProphId.wp_ResolveBool
        p_ptr _ p xs _) $$ [p Hp] as %xs' ⟨%Hxs, -, -⟩
      · iframe
      simp [Hxs, he] at Hok
    ihave %hye := outOwn_fields y ym $$ Hym
    icases Hy with (%Hst | ⟨%σ, HQ, -⟩)
    rotate_left
    · iexfalso
      iapply callRes_false m σ ⟨hk3, hd⟩ hser
      iexact HQ
    have ho := (Hst.2 st0).2
    cases he : y.Err'
    · simp only [Bool.not_false]
      wp_pures
      (try wp_auto)
      wp_apply (wp_isWrite x m)
      · iexact Hx
      cases isWriteL m
      all_goals
        wp_auto
        wp_apply (linkv.wp_ptr_ResolveBool_typed
          github_com.goose_lang.primitive.ProphId.wp_ResolveBool p_ptr _ p xs _) $$ [p Hp]
          as %xs' ⟨%Hxs, -, -⟩
        · iframe
        wp_apply (linkv.wp_ptr_ResolveU64_typed
          github_com.goose_lang.primitive.ProphId.wp_ResolveU64 rp_ptr _ rp rs _) $$ [rp Hrp]
          as %rs' ⟨%Hrs, -, -⟩
        · iframe
        ihave #Hd : txnDOk (boxIn x) (boxOut y) (m, .ok ym) $$ []
        · iapply txnDOk_intro x y m ym _ (ansOf_okT ym (by rw [← hye.1, he])) hw4
          isplitl []
          · iexact Hx
          · iexact Hym
        iunfold contOk at HK
        iapply HK $$ %(boxOut y) %ym Hd %ho Hlt
    · wp_auto
      wp_apply (linkv.wp_ptr_ResolveBool_typed github_com.goose_lang.primitive.ProphId.wp_ResolveBool
        p_ptr _ p xs _) $$ [p Hp] as %xs' ⟨%Hxs, -, -⟩
      · iframe
      simp [Hxs, he] at Hok
  by_cases hrd : m.kind = W64 0 ∨ (m.kind = W64 3 ∧ txn.txnReadonly (txW m) = true)
  · -------------------------------------------------------------------------------------------
    -- a read, prophecies `ok` at revision `R`: commit at the first firing at revision `R`
    have hro_all : ∀ st, (mrunL m st).1 = st := fun st => (mrunL_read m hg hs hrd st).1
    have hrd' : m.kind = W64 0 ∨
        (m.kind = W64 3 ∧ txn.txnReadonly (txW m) = true ∧ txn.txnSerializable (txW m) = false) := by
      rcases hrd with h | ⟨hk, hro⟩
      · exact Or.inl h
      · exact Or.inr ⟨hk, hro, (genIn_txn m hg hk).2.2.2.2.1⟩
    have hwr : isWriteL m = false := by
      rcases hrd with h | ⟨hk, hro⟩
      · exact isWriteL_k0 m h
      · exact genIn_readonly_imp m (genIn_chk m hg hk).1 hk hro
    imod dghostVar_alloc (GF := GF) (none : Option KVState) with ⟨%γc, Hγc⟩
    imod dghostVar_alloc (GF := GF) () with ⟨%γt, Htok⟩
    imod inv_alloc callN ⊤ (iprop(
        (linU γ (boxIn x) Φ ∗ £ 1 ∗ dghostVar γc (DFrac.own 1) (none : Option KVState)) ∨
        (∃ σ : KVState, dghostVar γc DFrac.discard (some σ) ∗
          ghostMapElem γ.r (uint.nat (rs.headD (W64 0))) DFrac.discard σ ∗
          (contOk (boxIn x) m Φ (gstOf σ) ∨ dghostVar γt (DFrac.own 1) ())))) $$ [HAU Hlc1 Hγc]
      with #Hci
    · inext
      ileft
      iframe Hlc1 Hγc
      unfold linU linK
      iexact HAU
    ihave #Hc : callInv γ γc γt (boxIn x) m (rs.headD (W64 0)) Φ $$ []
    · iunfold callInv
      iexact Hci
    ihave Hau := callUpd_read γk m (readQ γc (rs.headD (W64 0))) hrd' $$ []
    · iapply read_ok_au γ γk γc γt (boxIn x) m hro_all (rs.headD (W64 0)) Φ
      isplitl []
      · iexact Hinv
      · iexact Hc
    (try wp_auto)
    wp_apply (wp_call cl api γk x m (readQ γc (rs.headD (W64 0))) hAs hg) $$ [$Hlt Hau]
      as %y ⟨Hlt, Hy⟩
    · iframe #
      iexact Hau
    icases Hy with (#Hy | ⟨%ym, #Hym, Hy⟩)
    · -- an unknown outcome: contradicts the prophecy
      ihave %hye := outOwn_fields y errOutM $$ Hy
      have he : y.Err' = true := hye.1
      simp only [he]
      wp_auto
      wp_apply (linkv.wp_ptr_ResolveBool_typed github_com.goose_lang.primitive.ProphId.wp_ResolveBool
        p_ptr _ p xs _) $$ [p Hp] as %xs' ⟨%Hxs, -, -⟩
      · iframe
      simp [Hxs, he] at Hok
    ihave %hye := outOwn_fields y ym $$ Hym
    icases Hy with (%Hst | ⟨%σ, HQ, %Hσ⟩)
    · exact absurd Hst.1 hs
    ihave #HQ := callRes_read m _ σ hrd' $$ HQ
    iunfold readQ at HQ
    icases HQ with ⟨⟨%hgood, %hroom⟩, #Hbit⟩
    have ho := Hσ hs hgood
    obtain ⟨-, hf, hrv⟩ := mrunL_read m hg hs hrd (gstOf σ)
    have hyrev : ym.rev = W64 (σ.rev : Int) := by rw [outOkAt_rev m _ ym ho hf, hrv]; rfl
    cases he : y.Err'
    · simp only [Bool.not_false]
      wp_pures
      (try wp_auto)
      wp_apply (wp_isWrite x m)
      · iexact Hx
      rw [hwr]
      wp_auto
      wp_apply (linkv.wp_ptr_ResolveBool_typed github_com.goose_lang.primitive.ProphId.wp_ResolveBool
        p_ptr _ p xs _) $$ [p Hp] as %xs' ⟨%Hxs, -, -⟩
      · iframe
      by_cases HR : rs.headD (W64 0) = y.Rev'
      rotate_left
      · wp_apply (linkv.wp_ptr_ResolveU64_typed github_com.goose_lang.primitive.ProphId.wp_ResolveU64
          rp_ptr _ rp rs _) $$ [rp Hrp] as %rs' ⟨%Hrs, -, -⟩
        · iframe
        exact absurd (by rw [Hrs]; rfl) HR
      have Hσr : σ.rev = uint.nat (rs.headD (W64 0)) := by
        unfold kvRoom at hroom
        rw [HR, hye.2, hyrev]
        unfold uint.nat; word
      ihave #Hv := Hbit $$ %Hσr
      iapply fupd_wp
      imod (callInv_take γ γc γt (boxIn x) m (rs.headD (W64 0)) Φ σ) $$ [Htok Hlc2] with HK
      · iframe Hc Hv Htok Hlc2
      imodintro
      wp_apply (linkv.wp_ptr_ResolveU64_typed github_com.goose_lang.primitive.ProphId.wp_ResolveU64
        rp_ptr _ rp rs _) $$ [rp Hrp] as %rs' ⟨%Hrs, -, -⟩
      · iframe
      ihave #Hd : txnDOk (boxIn x) (boxOut y) (m, .ok ym) $$ []
      · iapply txnDOk_intro x y m ym _ (ansOf_okT ym (by rw [← hye.1, he])) hw4
        isplitl []
        · iexact Hx
        · iexact Hym
      iunfold contOk at HK
      iapply HK $$ %(boxOut y) %ym Hd %ho Hlt
    · wp_auto
      wp_apply (linkv.wp_ptr_ResolveBool_typed github_com.goose_lang.primitive.ProphId.wp_ResolveBool
        p_ptr _ p xs _) $$ [p Hp] as %xs' ⟨%Hxs, -, -⟩
      · iframe
      simp [Hxs, he] at Hok
  · -------------------------------------------------------------------------------------------
    -- a write, prophecy `ok`: the update the server fires commits
    have hk0 : m.kind ≠ W64 0 := fun h => hrd (Or.inl h)
    have h3 : m.kind = W64 3 → txnRefusal (txW m) = none ∧ txn.txnReadonly (txW m) = false ∧
        txn.txnPlain (txW m) := fun hk => by
      have hn : txnRefusal (txW m) = none := Classical.byContradiction fun h => hs ⟨hk, h⟩
      have hro : txn.txnReadonly (txW m) = false := by
        cases h : txn.txnReadonly (txW m)
        · rfl
        · exact absurd (Or.inr ⟨hk, h⟩) hrd
      exact ⟨hn, hro, Classical.byContradiction fun hp => hK ⟨hk, hn, hro, hp⟩⟩
    ihave Hau := (callUpd_write γk m (wQ (boxIn x) m Φ) hg hk0
      (fun hk => ⟨(h3 hk).2.1, (h3 hk).2.2⟩)) $$ [HAU]
    · iapply write_ok_au γ γk (boxIn x) m (opOfM m) (opOfM_isKV m) hw4
        (fun σ hσ => opOfM_state m hg hk0 (fun hk => (h3 hk).1) σ hσ) Φ
      iframe Hinv
      unfold linU linK
      iexact HAU
    (try wp_auto)
    wp_apply (wp_call cl api γk x m (wQ (boxIn x) m Φ) hAs hg) $$ [$Hlt Hau]
      as %y ⟨Hlt, Hy⟩
    · iframe #
      iexact Hau
    icases Hy with (#Hy | ⟨%ym, #Hym, Hy⟩)
    · -- an unknown outcome: contradicts the prophecy
      ihave %hye := outOwn_fields y errOutM $$ Hy
      have he : y.Err' = true := hye.1
      simp only [he]
      wp_auto
      wp_apply (linkv.wp_ptr_ResolveBool_typed github_com.goose_lang.primitive.ProphId.wp_ResolveBool
        p_ptr _ p xs _) $$ [p Hp] as %xs' ⟨%Hxs, -, -⟩
      · iframe
      simp [Hxs, he] at Hok
    ihave %hye := outOwn_fields y ym $$ Hym
    icases Hy with (%Hst | ⟨%σ, HQ, %Hσ⟩)
    · exact absurd Hst.1 hs
    ihave HQ := callRes_write m _ σ hg hk0 (fun hk => (h3 hk).2.1) $$ HQ
    iunfold wQ at HQ
    icases HQ with ⟨%hgood, HK⟩
    have ho := Hσ hs hgood
    cases he : y.Err'
    · simp only [Bool.not_false]
      wp_pures
      (try wp_auto)
      wp_apply (wp_isWrite x m)
      · iexact Hx
      cases isWriteL m
      all_goals
        wp_auto
        wp_apply (linkv.wp_ptr_ResolveBool_typed
          github_com.goose_lang.primitive.ProphId.wp_ResolveBool p_ptr _ p xs _) $$ [p Hp]
          as %xs' ⟨%Hxs, -, -⟩
        · iframe
        wp_apply (linkv.wp_ptr_ResolveU64_typed
          github_com.goose_lang.primitive.ProphId.wp_ResolveU64 rp_ptr _ rp rs _) $$ [rp Hrp]
          as %rs' ⟨%Hrs, -, -⟩
        · iframe
        ihave #Hd : txnDOk (boxIn x) (boxOut y) (m, .ok ym) $$ []
        · iapply txnDOk_intro x y m ym _ (ansOf_okT ym (by rw [← hye.1, he])) hw4
          isplitl []
          · iexact Hx
          · iexact Hym
        iunfold contOk at HK
        iapply HK $$ %(boxOut y) %ym Hd %ho Hlt
    · wp_auto
      wp_apply (linkv.wp_ptr_ResolveBool_typed github_com.goose_lang.primitive.ProphId.wp_ResolveBool
        p_ptr _ p xs _) $$ [p Hp] as %xs' ⟨%Hxs, -, -⟩
      · iframe
      simp [Hxs, he] at Hok

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
