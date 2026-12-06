/-
**Temporary local workaround** for a general Perennial change (`notes/perennial-changes.md`, "A
leveled wait-group join with the slot's level as a parameter"): a copy of Perennial's leveled
thread-token join `sync.tokJoinL` (`Perennial/Proof/sync/WaitGroupTokJoinL.lean`, at the pinned
revision) with the level the slot holds a parameter `s` (`sync.tokJoinLS`): `tokJoinL` is
`tokJoinLS` at `s = 0`. To be replaced by the Perennial lemma once that lands and the pin moves
(then this file goes, and its users name Perennial's). Lean-first (no Rocq counterpart).

Why: perclient's `History` (`perclient.go:52-58`) adds one goroutine per client to a `WaitGroup`
(`wg.Add(1)`, an `int32` counter) and the client goroutines' `apply` takes the levels `0` and `1` of
their thread token (`applySpecId`: the cache's `Get` takes level `0`, the cache workload's reader pool
level `1`). `tokJoinL`'s slot keeps the fresh token's level `0`, which those goroutines need; here it
keeps level `s` (History: `s = 2`), and the goroutine runs with every other level.

What changes from `tokJoinL` (the rest is its text, `0` replaced by `s` where it is the slot's
level): every definition takes `s`; the invariant holds the started goroutines' level-`s` tokens;
`start` takes a level-`s` token; `Done` gives one back. `start_threadTok` and `wp_fork` (which split
a whole token at level `0`) are not copied: the caller splits the fresh token (at the level it
chooses) and calls `start`. New: `pending_two` (a level-`p` token besides a pending one gives
`2 < threadBound GF`, so that a caller can split off levels up to `2`).

The counter is the `d` level-`s` tokens of the started goroutines plus the `q` pending level-`p`
tokens, each below `threadBound GF`, so the premise is `2 * threadBound GF ≤ 2 ^ 31`, as in
`tokJoinL`.
-/
module

public import Perennial.Proof.sync.Base
public import Perennial.Proof.sync.WaitGroupDefs
public import Perennial.Proof.sync.WaitGroupJoin
public import Perennial.Spec.sync.WaitGroup__Add
public import Perennial.Spec.sync.WaitGroup__Done
public import Perennial.Spec.sync.WaitGroup__Wait

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode

namespace sync

namespace tokJoinLS

structure TokJoinLNames where
  wgGn : WaitGroupNames
  /-- The propositions of the `Done`s (`ownAprop`). -/
  apGn : GName
  /-- The goroutines added and not done. -/
  ndGn : GName
  /-- The started goroutines, whose slot holds their level-`s` token. -/
  depGn : GName
  /-- The goroutines added and not yet started, whose slot holds a pending level-`p` token. -/
  pendGn : GName

section waitgroup_tok_join_level_idiom
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : sync.Assumptions]

/-- The body of the internal invariant: the counter is the goroutines added and not done
(`added - done`), the `d` started ones with their level-`s` token (tickets `depGn`) and the `q`
pending ones with a level-`p` token (tickets `pendGn`); the propositions of the `Done`s so far. -/
def tjInv (γ : TokJoinLNames) (p s : Nat) : IProp GF :=
  iprop(∃ (ctr : w32) (added done d q : Nat) (Pdone : IProp GF),
    ownWaitGroup γ.wgGn ctr ∗
    ownTokAuthDfrac γ.ndGn (DFrac.own (1 : Qp).half) added ∗ ownToks γ.ndGn done ∗
    ownApropFrag γ.apGn Pdone done ∗ Pdone ∗
    levelToks s d ∗ ownTokAuth γ.depGn d ∗ levelToks p q ∗ ownTokAuth γ.pendGn q ∗
    ⌜0 ≤ sint.Z ctr ∧ sint.Z ctr = (added : Int) - done ∧ (added : Int) - done = d + q⌝)

/-- The join's wait group and invariant (persistent), with pending level `p`. -/
def isTokJoin (N : Namespace) (p s : Nat) (wg : Loc) (γ : TokJoinLNames) : IProp GF :=
  iprop(isWaitGroup wg γ.wgGn (N.@"wg") ∗ inv (N.@"inv") (tjInv (GF := GF) γ p s) ∗
    ⌜2 * threadBound GF ≤ 2 ^ 31⌝)

instance isTokJoin_persistent (N : Namespace) (p s : Nat) (wg : Loc) (γ : TokJoinLNames) :
    Persistent (isTokJoin (GF := GF) N p s wg γ) := by
  unfold isTokJoin; infer_instance

/-- **Permission to call `Add` or `Wait`** (`n` added since the last `Wait`): `Add` extends `P`
with a caller-chosen proposition, `Wait` gives `P` and resets the permission. -/
def ownAdder (N : Namespace) (p s : Nat) (wg : Loc) (n : Nat) (P : IProp GF) : IProp GF :=
  iprop(∃ (γ : TokJoinLNames) (P' : IProp GF),
    ownWaitGroupWaiters γ.wgGn 0 ∗ ownApropAuth γ.apGn P' n ∗
    ownTokAuthDfrac γ.ndGn (DFrac.own (1 : Qp).half) n ∗ (P' -∗ P) ∗ isTokJoin N p s wg γ)

/-- **A goroutine added and not yet started**, its slot holding the adder's level-`p` token:
the `go` statement turns it into `ownDone` (`start`, `wp_fork`). -/
def ownPending (N : Namespace) (p s : Nat) (wg : Loc) (P : IProp GF) : IProp GF :=
  iprop(∃ γ : TokJoinLNames,
    ownAprop γ.apGn P ∗ ownToks γ.ndGn 1 ∗ ownToks γ.pendGn 1 ∗ isTokJoin N p s wg γ)

/-- **Permission to call `Done` with `P`**, the slot holding the goroutine's level-`s` token. -/
def ownDone (N : Namespace) (p s : Nat) (wg : Loc) (P : IProp GF) : IProp GF :=
  iprop(∃ γ : TokJoinLNames,
    ownAprop γ.apGn P ∗ ownToks γ.ndGn 1 ∗ ownToks γ.depGn 1 ∗ isTokJoin N p s wg γ)

theorem init (N : Namespace) (p s : Nat) (wg : Loc) (γwg : WaitGroupNames) (E : CoPset)
    (Hb : 2 * threadBound GF ≤ 2 ^ 31) :
    isWaitGroup (GF := GF) wg γwg (N.@"wg") ∗ ownWaitGroup γwg (W32 0) ∗
      ownWaitGroupWaiters γwg 0 ⊢ |={E}=> ownAdder N p s wg 0 iprop(True) := by
  iintro ⟨#His, Hctr, Hwait⟩
  imod ownApropAuth_alloc (GF := GF) with ⟨%γap, Hap⟩
  imod ownTokAuth_alloc (GF := GF) with ⟨%γnd, Hnd⟩
  icases (join.ownTokAuth_halves γnd 0).1 $$ Hnd with ⟨Hnd1, Hnd2⟩
  imod ownToks_0 (GF := GF) γnd with Hnd0
  ihave Hfrag := ownApropFrag_0 (GF := GF) γap
  imod ownTokAuth_alloc (GF := GF) with ⟨%γdep, Hdep⟩
  imod ownTokAuth_alloc (GF := GF) with ⟨%γpend, Hpend⟩
  let γ : TokJoinLNames := ⟨γwg, γap, γnd, γdep, γpend⟩
  imod inv_alloc (N.@"inv") E (tjInv (GF := GF) γ p s) $$ [Hctr Hnd1 Hnd0 Hfrag Hdep Hpend]
    with #Hinv
  · inext
    unfold tjInv
    iexists W32 0, 0, 0, 0, 0, iprop(True)
    simp only [γ]
    iframe
    isplitr
    · iexact Hfrag
    isplitr
    · iapply levelToks_zero
    isplitr
    · iapply levelToks_zero
    ipureintro
    exact ⟨by decide, by decide, by simp⟩
  imodintro
  unfold ownAdder
  iexists γ, iprop(True)
  simp only [γ]
  iframe Hwait Hap Hnd2
  isplitr
  · iintro _; itrivial
  unfold isTokJoin
  iframe #
  ipureintro; exact Hb

theorem ownAdder_wand (P' : IProp GF) (N : Namespace) (p s : Nat) (wg : Loc) (n : Nat)
    (P : IProp GF) :
    ⊢ (P -∗ P') -∗ ownAdder N p s wg n P -∗ ownAdder N p s wg n P' := by
  iintro Hw Ha
  unfold ownAdder
  icases Ha with ⟨%γ, %P0, Hwait, Hap, Hadded, Himp, #Hj⟩
  iexists γ, P0
  iframe Hwait Hap Hadded Hj
  iintro H
  iapply Hw
  iapply Himp $$ H

/-- **Starting a pending goroutine**: a level-`s` token (the fresh token's, at the `go`
statement) takes the place of the pending level-`p` token, which comes back. -/
theorem start (N : Namespace) (p s : Nat) (wg : Loc) (P : IProp GF) (E : CoPset)
    (HE : ↑(N.@"inv") ⊆ E) :
    ownPending N p s wg P ∗ levelTok s ⊢ |={E}=> ownDone N p s wg P ∗ levelTok p := by
  iintro ⟨Hpd, Htok0⟩
  unfold ownPending
  icases Hpd with ⟨%γ, Hap, Hnd, Hpend_tok, #Hj⟩
  ihave #Hj2 := Hj
  iunfold isTokJoin at Hj2
  icases Hj2 with ⟨-, #Hinv, -⟩
  imod inv_acc (E := E) HE $$ Hinv with ⟨Hi, Hclose⟩
  iunfold tjInv at Hi
  icases Hi with ⟨%ctr, %added, %done, %d, %q, %Pdone, Hwgo, Hadded, Hdone_toks, Hdone_ap,
    HPdone, >Hd0, >Hdep, >Hqp, >Hpend, >%Hctr⟩
  icombine Hpend Hpend_tok gives %Hq1
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  icases (levelToks_add p q' 1).1 $$ Hqp with ⟨Hqp, Htokp⟩
  imod ownTokAuth_delete_S γ.pendGn q' $$ Hpend Hpend_tok with Hpend
  imod ownTokAuth_S γ.depGn d $$ Hdep with ⟨Hdep, Hdep_tok⟩
  ihave Hd0 := (levelToks_add s d 1).2 $$ [Hd0 Htok0]
  · iframe
  imod Hclose $$ [Hwgo Hadded Hdone_toks Hdone_ap HPdone Hd0 Hdep Hqp Hpend] with -
  · inext
    unfold tjInv
    iexists ctr, added, done, d + 1, q', Pdone
    iframe
    ipureintro
    obtain ⟨h0, h1, h2⟩ := Hctr
    refine ⟨h0, h1, by push_cast at h2 ⊢; omega⟩
  imodintro
  iframe Htokp
  unfold ownDone
  iexists γ
  iframe Hap Hnd Hdep_tok Hj

/-- **A pending goroutine's level is not the last one**: a level-`p` token besides the pending one
makes two at level `p`, so `2 < threadBound GF` (each level has fewer than `threadBound GF`
tokens). Used at the `go` statement with the fresh token's level `p`, before splitting off its
level `s` for `start`. -/
theorem pending_two (N : Namespace) (p s : Nat) (wg : Loc) (P : IProp GF) (E : CoPset)
    (HE : ↑(N.@"inv") ⊆ E) :
    ownPending N p s wg P ∗ levelTok p ⊢
      |={E}=> ownPending N p s wg P ∗ levelTok p ∗ ⌜2 < threadBound GF⌝ := by
  iintro ⟨Hpd, Htokp⟩
  unfold ownPending
  icases Hpd with ⟨%γ, Hap, Hnd, Hpend_tok, #Hj⟩
  ihave #Hj2 := Hj
  iunfold isTokJoin at Hj2
  icases Hj2 with ⟨-, #Hinv, -⟩
  imod inv_acc (E := E) HE $$ Hinv with ⟨Hi, Hclose⟩
  iunfold tjInv at Hi
  icases Hi with ⟨%ctr, %added, %done, %d, %q, %Pdone, Hwgo, Hadded, Hdone_toks, Hdone_ap,
    HPdone, >Hd0, >Hdep, >Hqp, >Hpend, >%Hctr⟩
  icombine Hpend Hpend_tok gives %Hq1
  icases levelToks_add_one_lt p q $$ [Htokp Hqp] with ⟨%Hqlt, Hqp⟩
  · iframe
  icases (levelToks_add p q 1).1 $$ Hqp with ⟨Hqp, Htokp⟩
  imod Hclose $$ [Hwgo Hadded Hdone_toks Hdone_ap HPdone Hd0 Hdep Hqp Hpend] with -
  · inext
    unfold tjInv
    iexists ctr, added, done, d, q, Pdone
    iframe
    ipureintro; exact Hctr
  imodintro
  iframe Htokp
  isplitl [Hap Hnd Hpend_tok]
  · iexists γ
    iframe Hap Hnd Hpend_tok Hj
  ipureintro; omega

/-- The leveled join's `WaitGroup.Add(1)`, by the caller with a level-`p` token, which the new
slot holds as pending until the `go` statement (`wp_fork`, `start`). From `WaitGroup.Add`'s spec
(the result `sync.tokJoinL.WaitGroup.wp_Add` is this applied to `sync.WaitGroup.wp_Add`, in
`Results`). -/
theorem WaitGroup.wp_Add_of
    (wp_Add : sync.WaitGroup.Add.spec (GF := GF) (hG := hG))
    (P' : IProp GF) (N : Namespace) (p s : Nat) (wg : Loc) (n : Nat) (P : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ ownAdder N p s wg n P ∗ levelTok p }}
      (App (Val (wg @!! go.GoType.PointerType WaitGroup.ty @!! go!"Add")) (Val #(W64 1)))
    {{ RET #(); ownAdder N p s wg (n + 1) iprop(P ∗ P') ∗ ownPending N p s wg P' }} := by
  wp_start_folded as ⟨Had, Htok⟩
  unfold ownAdder
  icases Had with ⟨%γ, %P0, Hwait, Hap, Hadded, Himp, #Hj⟩
  ihave #Hj2 := Hj
  iunfold isTokJoin at Hj2
  icases Hj2 with ⟨#Hwg, #Hinv, %Hb⟩
  wp_apply_core wp_Add wg (W64 1) γ.wgGn (N.@"wg") $$ [] [-]
  · iframe #
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hi, Hclose⟩
  iunfold tjInv at Hi
  icases Hi with ⟨%ctr, %added, %done, %d, %q, %Pdone, Hwgo, >Hadded_inv, Hdone_toks, Hdone_ap,
    HPdone, >Hd0, >Hdep, >Hqp, >Hpend, >%Hctr⟩
  icases levelToks_add_one_lt p q $$ [Htok Hqp] with ⟨%Hqlt, Hqp⟩
  · iframe
  icases persistent_entails_left (levelToks_lt s d) $$ Hd0 with ⟨Hd0, %Hdlt⟩
  iapply fupd_mask_intro (wg_mask_ndot_ne N "wg" "inv" (by decide))
  iintro Hmask
  inext
  icombine Hadded Hadded_inv gives %Hc
  obtain ⟨-, Heq⟩ := Hc
  subst Heq
  obtain ⟨Hc0, Hc1, Hc2⟩ := Hctr
  have h1 : sint.Z (W32 (sint.Z (W64 1))) = 1 := by decide
  have h2 : W32 (sint.Z (W64 1)) = W32 1 := by decide
  have hz : sint.Z (ctr + W32 1) = sint.Z ctr + 1 := by word
  iexists ctr
  iframe Hwgo
  isplitr
  · ipureintro; rw [h1]; omega
  iright
  iframe Hwait
  iintro Hwait Hwgo
  imod Hmask with -
  imod ownApropAuth_add P' γ.apGn P0 n $$ Hap with ⟨Hap, Hdone_ap'⟩
  ihave Hadded := (join.ownTokAuth_halves γ.ndGn n).2 $$ [Hadded Hadded_inv]
  · iframe
  imod ownTokAuth_S γ.ndGn _ $$ Hadded with ⟨Hadded, Hnd_tok⟩
  icases (join.ownTokAuth_halves γ.ndGn _).1 $$ Hadded with ⟨Hadded, Hadded_inv⟩
  imod ownTokAuth_S γ.pendGn q $$ Hpend with ⟨Hpend, Hpend_tok⟩
  imod Hclose $$ [Hwgo Hadded_inv Hdone_toks Hdone_ap HPdone Hd0 Hdep Hqp Hpend] with -
  · inext
    unfold tjInv
    iexists ctr + W32 (sint.Z (W64 1)), n + 1, done, d, q + 1, Pdone
    iframe
    ipureintro
    rw [h2, hz]
    refine ⟨by omega, by push_cast; omega, by push_cast; omega⟩
  imodintro
  iapply HΦ
  isplitl [Hwait Hap Hadded Himp]
  · iexists γ, iprop(P0 ∗ P')
    iframe Hwait Hap Hadded Hj
    iintro ⟨H1, H2⟩
    iframe H2
    iapply Himp $$ H1
  unfold ownPending
  iexists γ
  iframe Hdone_ap' Hnd_tok Hpend_tok Hj

/-- The leveled join's `WaitGroup.Done()`, by a started goroutine: `P` passed to the `Wait`, the
slot's level-`s` token back (with the goroutine's levels from `1`, a whole thread token,
`threadTok_level0`). From `WaitGroup.Done`'s spec (the result `sync.tokJoinL.WaitGroup.wp_Done`
is this applied to `sync.WaitGroup.wp_Done`, in `Results`). -/
theorem WaitGroup.wp_Done_of
    (wp_Done : sync.WaitGroup.Done.spec (GF := GF) (hG := hG))
    (N : Namespace) (p s : Nat) (wg : Loc) (P : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ ownDone N p s wg P ∗ P }}
      (App (Val (wg @!! go.GoType.PointerType WaitGroup.ty @!! go!"Done")) (Val #()))
    {{ RET #(); levelTok s }} := by
  wp_start_folded as ⟨Hd, HP⟩
  unfold ownDone
  icases Hd with ⟨%γ, Hap, Hnd_tok, Hdep_tok, #Hj⟩
  ihave #Hj2 := Hj
  iunfold isTokJoin at Hj2
  icases Hj2 with ⟨#Hwg, #Hinv, -⟩
  wp_apply_core wp_Done wg γ.wgGn (N.@"wg") $$ [] [-]
  · iframe #
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hi, Hclose⟩
  iapply fupd_mask_intro (wg_mask_ndot_ne N "wg" "inv" (by decide))
  iintro Hmask
  inext
  iunfold tjInv at Hi
  icases Hi with ⟨%ctr, %added, %done, %d, %q, %Pdone, Hwgo, Hadded_inv, Hdone_toks, Hdone_ap,
    HPdone, Hd0, Hdep, Hqp, Hpend, %Hctr⟩
  icombine Hdep Hdep_tok gives %Hd1
  icombine Hnd_tok Hdone_toks as Hdone_toks
  icombine Hadded_inv Hdone_toks gives %Hle
  icombine Hap Hdone_ap as Hdone_ap
  obtain ⟨Hc0, Hc1, Hc2⟩ := Hctr
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  icases (levelToks_add s d' 1).1 $$ Hd0 with ⟨Hd0, Htok⟩
  have hz : sint.Z (ctr - W32 1) = sint.Z ctr - 1 := by word
  iexists ctr
  iframe Hwgo
  isplitr
  · ipureintro; constructor <;> word
  iintro Hwgo
  imod Hmask with -
  imod ownTokAuth_delete_S γ.depGn d' $$ Hdep Hdep_tok with Hdep
  imod Hclose $$ [Hwgo Hadded_inv Hdone_toks Hdone_ap HP HPdone Hd0 Hdep Hqp Hpend] with -
  · inext
    unfold tjInv
    iexists ctr - W32 1, added, 1 + done, d', q, iprop(P ∗ Pdone)
    iframe Hwgo Hadded_inv Hdone_ap Hd0 Hdep Hqp Hpend
    rw [Nat.add_comm 1 done]
    iframe Hdone_toks
    isplitl [HP HPdone]
    · iframe
    ipureintro
    rw [hz]
    refine ⟨by omega, by push_cast; omega, by push_cast; omega⟩
  imodintro
  iapply HΦ
  iexact Htok

/-- The leveled join's `WaitGroup.Wait()`: the propositions of every `Done` since the last
`Wait`. From `WaitGroup.Wait`'s spec (the result `sync.tokJoinL.WaitGroup.wp_Wait` is this
applied to `sync.WaitGroup.wp_Wait`, in `Results`). -/
theorem WaitGroup.wp_Wait_of
    (wp_Wait : sync.WaitGroup.Wait.spec (GF := GF) (hG := hG))
    (N : Namespace) (p s : Nat) (wg : Loc) (n : Nat) (P : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ ownAdder N p s wg n P }}
      (App (Val (wg @!! go.GoType.PointerType WaitGroup.ty @!! go!"Wait")) (Val #()))
    {{ RET #(); ▷ P ∗ ownAdder N p s wg 0 iprop(True) }} := by
  wp_start_folded as Ha
  iapply wp_fupd
  unfold ownAdder
  icases Ha with ⟨%γ, %P0, Hwait, Hap, Hadded, Himp, #Hj⟩
  ihave #Hj2 := Hj
  iunfold isTokJoin at Hj2
  icases Hj2 with ⟨#Hwg, #Hinv, -⟩
  iapply fupd_wp
  imod fupd_mask_subseteq (E1 := ⊤) (E2 := ↑(N.@"wg")) (fun _ _ => CoPset.mem_full) with Hmask
  imod alloc_wait_token wg γ.wgGn (N.@"wg") 0 (by decide) $$ Hwg Hwait with ⟨Hwaiter, Htok⟩
  imod Hmask with -
  imodintro
  wp_apply_core wp_Wait wg γ.wgGn (N.@"wg") $$ [Htok] [-]
  · iframe #; iframe
  imod inv_acc (E := ⊤ \ ↑(N.@"wg")) (wg_mask_ndot_ne N "inv" "wg" (by decide)) $$ Hinv
    with ⟨Hi, Hclose⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iunfold tjInv at Hi
  icases Hi with ⟨%ctr, %added, %done, %d, %q, %Pdone, Hwgo, Hadded_inv, Hdone_toks, Hdone_ap,
    HPdone, Hd0, Hdep, Hqp, Hpend, %Hctr⟩
  iexists ctr
  iframe Hwgo
  iintro %Hctr_zero Hwgo
  have hctr : ctr = W32 0 := by
    apply BitVec.eq_of_toInt_eq; simpa [sint.Z] using Hctr_zero
  subst hctr
  obtain ⟨-, Hc1, Hc2⟩ := Hctr
  have hdone : added = done := by simp only [show sint.Z (W32 0) = 0 from rfl] at Hc1; omega
  have hd : d = 0 := by omega
  have hq : q = 0 := by omega
  subst hdone hd hq
  icombine Hadded Hadded_inv gives %Hc
  obtain ⟨-, Heq⟩ := Hc
  rw [← Heq]
  icombine Hdone_ap Hap gives #HPeq
  imod ownApropAuth_reset γ.apGn P0 Pdone _ $$ Hap Hdone_ap with Hap
  ihave Hadded := (join.ownTokAuth_halves γ.ndGn _).2 $$ [Hadded Hadded_inv]
  · iframe
  imod ownTokAuth_sub _ γ.ndGn _ $$ Hadded Hdone_toks with Hadded
  rw [Nat.sub_self]
  icases (join.ownTokAuth_halves γ.ndGn 0).1 $$ Hadded with ⟨Hadded, Hadded_inv⟩
  imod Hmask with -
  ihave Hfrag := ownApropFrag_0 (GF := GF) γ.apGn
  imod ownToks_0 (GF := GF) γ.ndGn with Hdone_toks
  imod Hclose $$ [Hwgo Hadded_inv Hdone_toks Hfrag Hd0 Hdep Hqp Hpend] with -
  · inext
    unfold tjInv
    iexists W32 0, 0, 0, 0, 0, iprop(True)
    iframe
    isplitr
    · itrivial
    ipureintro
    exact ⟨by decide, by decide, by simp⟩
  imodintro
  iintro Hwt
  imod fupd_mask_subseteq (E1 := ⊤) (E2 := ↑(N.@"wg")) (fun _ _ => CoPset.mem_full) with Hmask
  imod dealloc_wait_token wg γ.wgGn (N.@"wg") (0 + 1) (by decide) $$ Hwg Hwaiter Hwt with H
  imod Hmask with -
  imodintro
  iapply HΦ
  isplitl [HPdone Himp]
  · icases HPeq with ⟨HPa, HPb⟩
    ihave H : (▷ P0 : IProp GF) $$ [HPdone]
    · iapply HPa
      inext
      iexact HPdone
    inext
    iapply Himp $$ H
  iexists γ, iprop(True)
  rw [show (0 : Int) + 1 - 1 = 0 from rfl]
  iframe
  isplitr
  · iintro _; itrivial
  iexact Hj

end waitgroup_tok_join_level_idiom

end tokJoinLS

end sync

end Perennial
