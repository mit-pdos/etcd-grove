/- Lean-first (no Rocq counterpart); #102 item 15, 2026-12-24.

# The kube workload's `kubeTally`: who may touch it when

In a round, the `kubeStep`s write the tally's four counts under its mutex; after the round's `Wait` the orchestrator
reads them without it. The mutex protects only a token (`isKubeLock`); the counts are in a round's own invariant
(`isKubeRound`), which is in one of three states:
- the counts, and what the clients recorded, which they hold (`kubeFull`);
- lent to the step that holds the mutex, which left the mutex's token and half of its share;
- the round is over: the round's whole share, for which the orchestrator took the counts.
Each step has a quarter of the round's share, returned through the wait group. `lists`, `pages` and `counts` are the
orchestrator's alone.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KubeAu
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Std.Qextra

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

/-- A round's ghost names: the mutex's token, the counts' token, the round's share. -/
structure KubeRound where
  lk : GName
  fl : GName
  sh : GName

section tally
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- The tally's counts. -/
def kubeCounts (t : Loc) (tl : KTally) : IProp GF :=
  iprop(∃ rf : w64,
    structFieldRef client.kubeTally go!"up" t ↦ W64 (tl.1 : Int) ∗
    structFieldRef client.kubeTally go!"maybeUp" t ↦ W64 (tl.2.1 : Int) ∗
    structFieldRef client.kubeTally go!"down" t ↦ W64 (tl.2.2.1 : Int) ∗
    structFieldRef client.kubeTally go!"maybeDown" t ↦ W64 (tl.2.2.2.1 : Int) ∗
    structFieldRef client.kubeTally go!"refused" t ↦ rf)

/-- The tally's counts are what the clients recorded. -/
def kubeFull (t : Loc) (γ : KubeNames) (tl : KTally) : IProp GF :=
  iprop(kubeCounts t tl ∗ kubeRec (Gg := hG.goose_globalGS) γ tl)

instance kubeFull_timeless (t : Loc) (γ : KubeNames) (tl : KTally) : Timeless (kubeFull (GF := GF) t γ tl) := by
  unfold kubeFull kubeCounts kubeRec; infer_instance

/-- A part of a round's share. -/
def kubeSh (ρ : KubeRound) (q : Qp) : IProp GF := ghostVar ρ.sh q ()

/-- A step's part. -/
abbrev kubeQ : Qp := (1 : Qp).half.half

abbrev kubeRoundN : Namespace := nroot.@"kubeRound"

/-- **A round's hold on the tally** (see the file header). -/
def isKubeRound (t : Loc) (γ : KubeNames) (ρ : KubeRound) : IProp GF :=
  inv kubeRoundN iprop((token ρ.fl ∗ ∃ tl, kubeFull t γ tl) ∨ (token ρ.lk ∗ kubeSh ρ kubeQ.half) ∨ kubeSh ρ 1)

instance isKubeRound_persistent (t : Loc) (γ : KubeNames) (ρ : KubeRound) :
    Persistent (isKubeRound (GF := GF) t γ ρ) := by
  unfold isKubeRound; infer_instance

instance kubeRound_timeless (t : Loc) (γ : KubeNames) (ρ : KubeRound) :
    Timeless (iprop((token ρ.fl ∗ ∃ tl, kubeFull (GF := GF) t γ tl) ∨ (token ρ.lk ∗ kubeSh ρ kubeQ.half) ∨
      kubeSh ρ 1)) := by
  unfold kubeSh; infer_instance

/-- **The tally's mutex**, which protects the token `lk`. -/
def isKubeLock (t : Loc) (lk : GName) : IProp GF :=
  iprop(∃ γm, sync.isMutex γm (structFieldRef client.kubeTally go!"mu" t) (token lk))

instance isKubeLock_persistent (t : Loc) (lk : GName) : Persistent (isKubeLock (GF := GF) t lk) := by
  unfold isKubeLock; infer_instance

theorem kubeSh_too_much (ρ : KubeRound) (q : Qp) : kubeSh (GF := GF) ρ 1 ∗ kubeSh ρ q ⊢ False := by
  iintro ⟨H1, H2⟩
  iunfold kubeSh at H1
  iunfold kubeSh at H2
  ihave %h := ghostVar_valid_2 ρ.sh () 1 () q $$ H1 H2
  exact absurd h.1 (Qp_one_add_not_le q)

/-- **A round begins.** -/
theorem isKubeRound_alloc (t : Loc) (γ : KubeNames) (lk : GName) (tl : KTally) (E : CoPset) :
    kubeFull (GF := GF) t γ tl ⊢ |={E}=> ∃ ρ : KubeRound, ⌜ρ.lk = lk⌝ ∗ isKubeRound t γ ρ ∗ kubeSh ρ kubeQ ∗
      kubeSh ρ kubeQ ∗ kubeSh ρ kubeQ ∗ kubeSh ρ kubeQ := by
  iintro H
  imod (token_alloc (GF := GF)) with ⟨%fl, Hfl⟩
  imod (ghostVar_alloc (GF := GF) ()) with ⟨%sh, Hsh⟩
  imod (inv_alloc kubeRoundN E iprop((token (KubeRound.mk lk fl sh).fl ∗ ∃ tl, kubeFull (GF := GF) t γ tl) ∨
      (token (KubeRound.mk lk fl sh).lk ∗ kubeSh (KubeRound.mk lk fl sh) kubeQ.half) ∨ kubeSh (KubeRound.mk lk fl sh) 1))
      $$ [H Hfl] with #Hi
  · inext; ileft; iframe Hfl; iexists tl; iexact H
  imodintro
  iexists ⟨lk, fl, sh⟩
  isplitr
  · ipureintro; rfl
  isplitr
  · iunfold isKubeRound; iexact Hi
  icases (ghostVar_split_half sh 1 ()).1 $$ Hsh with ⟨H1, H2⟩
  icases (ghostVar_split_half sh _ ()).1 $$ H1 with ⟨H1, H3⟩
  icases (ghostVar_split_half sh _ ()).1 $$ H2 with ⟨H2, H4⟩
  iunfold kubeSh
  iframe H1 H2 H3 H4

/-- A step's part, in halves. -/
theorem kubeSh_half (ρ : KubeRound) : kubeSh (GF := GF) ρ kubeQ ⊣⊢ kubeSh ρ kubeQ.half ∗ kubeSh ρ kubeQ.half := by
  unfold kubeSh; exact ghostVar_split_half ρ.sh kubeQ ()

/-- **The step that holds the mutex borrows the counts.** -/
theorem isKubeRound_take (t : Loc) (γ : KubeNames) (ρ : KubeRound) :
    isKubeRound (GF := GF) t γ ρ ∗ token ρ.lk ∗ kubeSh ρ kubeQ ⊢
      |={⊤}=> (∃ tl, kubeFull t γ tl) ∗ token ρ.fl ∗ kubeSh ρ kubeQ.half := by
  iintro ⟨#Hi, Hlk, Hsh⟩
  iunfold isKubeRound at Hi
  imod inv_acc (E := ⊤) CoPset.subseteq_top $$ Hi with ⟨H, Hclose⟩
  icases H with >H
  icases H with (⟨Hfl, Hf⟩ | ⟨Hlk', -⟩ | H1)
  · icases (kubeSh_half ρ).1 $$ Hsh with ⟨Ha, Hb⟩
    imod Hclose $$ [Hlk Ha] with -
    · inext; iright; ileft; iframe
    imodintro
    iframe
  · iexfalso; iapply token_exclusive ρ.lk $$ Hlk Hlk'
  · iexfalso; iapply kubeSh_too_much ρ kubeQ; iframe

/-- **and gives them back.** -/
theorem isKubeRound_put (t : Loc) (γ : KubeNames) (ρ : KubeRound) (tl : KTally) :
    isKubeRound (GF := GF) t γ ρ ∗ kubeFull t γ tl ∗ token ρ.fl ∗ kubeSh ρ kubeQ.half ⊢
      |={⊤}=> token ρ.lk ∗ kubeSh ρ kubeQ := by
  iintro ⟨#Hi, Hf, Hfl, Hsh⟩
  iunfold isKubeRound at Hi
  imod inv_acc (E := ⊤) CoPset.subseteq_top $$ Hi with ⟨H, Hclose⟩
  icases H with >H
  icases H with (⟨Hfl', -⟩ | ⟨Hlk, Ha⟩ | H1)
  · iexfalso; iapply token_exclusive ρ.fl $$ Hfl Hfl'
  · imod Hclose $$ [Hf Hfl] with -
    · inext; ileft; iframe Hfl; iexists tl; iexact Hf
    imodintro
    iframe Hlk
    iapply (kubeSh_half ρ).2
    iframe
  · iexfalso; iapply kubeSh_too_much ρ kubeQ.half; iframe

/-- **The round is over**: every step's share is back, the orchestrator has the counts. -/
theorem isKubeRound_end (t : Loc) (γ : KubeNames) (ρ : KubeRound) :
    isKubeRound (GF := GF) t γ ρ ∗ kubeSh ρ kubeQ ∗ kubeSh ρ kubeQ ∗ kubeSh ρ kubeQ ∗ kubeSh ρ kubeQ ⊢
      |={⊤}=> ∃ tl, kubeFull t γ tl := by
  iintro ⟨#Hi, H1, H2, H3, H4⟩
  ihave Hsh : kubeSh ρ 1 $$ [H1 H2 H3 H4]
  · iunfold kubeSh at H1
    iunfold kubeSh at H2
    iunfold kubeSh at H3
    iunfold kubeSh at H4
    iunfold kubeSh
    iapply (ghostVar_split_half ρ.sh 1 ()).2
    isplitl [H1 H2]
    · iapply (ghostVar_split_half ρ.sh _ ()).2; iframe H1 H2
    · iapply (ghostVar_split_half ρ.sh _ ()).2; iframe H3 H4
  iunfold isKubeRound at Hi
  imod inv_acc (E := ⊤) CoPset.subseteq_top $$ Hi with ⟨H, Hclose⟩
  icases H with >H
  icases H with (⟨-, Hf⟩ | ⟨-, Ha⟩ | Ha)
  · imod Hclose $$ [Hsh] with -
    · inext; iright; iright; iexact Hsh
    imodintro; iexact Hf
  · iexfalso; iapply kubeSh_too_much ρ kubeQ.half; iframe
  · iexfalso; iapply kubeSh_too_much ρ 1; iframe

/-- `kubeCheck`'s own numbers, which only the final note reads. -/
def kubeSeen (t : Loc) : IProp GF :=
  iprop(∃ a b c : w64, structFieldRef client.kubeTally go!"lists" t ↦ a ∗
    structFieldRef client.kubeTally go!"pages" t ↦ b ∗ structFieldRef client.kubeTally go!"counts" t ↦ c)

/-- **The tally at its start.** -/
theorem kubeTally_alloc (t : Loc) (γ : KubeNames) (E : CoPset) :
    t ↦ zero_val client.kubeTally ∗ kubeRec (Gg := hG.goose_globalGS) γ (0, 0, 0, 0, []) ⊢
      |={E}=> ∃ lk, isKubeLock (GF := GF) t lk ∗ kubeFull t γ (0, 0, 0, 0, []) ∗ kubeSeen t := by
  iintro ⟨H, Hr⟩
  iStructNamed H
  imod (token_alloc (GF := GF)) with ⟨%lk, Hlk⟩
  imod (sync.init_Mutex (token lk) E _) $$ mu [Hlk] with ⟨%γm, #Hm⟩
  · inext; iexact Hlk
  imodintro
  iexists lk
  isplitr
  · iunfold isKubeLock; iexists γm; iexact Hm
  isplitl [up maybeUp down maybeDown refused Hr]
  · iunfold kubeFull
    iframe Hr
    iunfold kubeCounts
    iexists _
    iframe
  · iunfold kubeSeen
    iexists _, _, _
    iframe

/-! ## How a request ends -/

/-- The change of a request to move a counter from `o` to `w` (`0`: a delete). -/
def kubeD (o w : Nat) : Int := if 0 < w then 1 else -(o : Int)

/-- How `record`'s caller says a request ended. -/
def kubeEnd (s : Bool) (err : GoInterface) : KSt :=
  match err with
  | .nil => if s then .ok else .no
  | _ => .bad

theorem kubeEnd_ne (s : Bool) (err : GoInterface) : kubeEnd s err ≠ .fly := by
  unfold kubeEnd; split
  · cases s <;> simp
  · simp

/-- What the client knows of its ended request `i`: applied, or (refused) it never will be. -/
def kubeKnow (γ : KubeNames) (i : Nat) (d : Int) (t : KSt) : IProp GF :=
  match t with
  | .ok => kubeDone (Gg := hG.goose_globalGS) γ i
  | .no => kubeTok (Gg := hG.goose_globalGS) γ i d
  | _ => iprop(emp)

/-- **A request begins.** -/
theorem kubeInv_start (γ : KubeNames) (γv : GName) (c k : Nat) (hc : c < 4) (hk : k < 40) (d : Int)
    (hd : -160 ≤ d ∧ d ≤ 1) :
    kubeInv (GF := GF) (Gg := hG.goose_globalGS) γ γv ∗ kubeSlot (Gg := hG.goose_globalGS) γ c (k, none) ⊢
      |={⊤}=> ∃ i : Nat, kubeSlot (Gg := hG.goose_globalGS) γ c (k + 1, some i) ∗ kubeTok (Gg := hG.goose_globalGS) γ i d :=
  kubeInv_upd γ γv _ _ fun v => kubeW_start (Gg := hG.goose_globalGS) γ v c k hc hk d hd

/-- **A request ends**, and its client records it. -/
theorem kubeInv_finish (γ : KubeNames) (γv : GName) (c k i : Nat) (hc : c < 4) (d : Int) (tl : KTally) (t : KSt)
    (ht : t ≠ .fly) :
    kubeInv (Gg := hG.goose_globalGS) γ γv ∗ kubeSlot (Gg := hG.goose_globalGS) γ c (k, some i) ∗ kubeRec (Gg := hG.goose_globalGS) γ tl ∗ kubeIs (Gg := hG.goose_globalGS) γ i d ∗
        kubeKnow (GF := GF) γ i d t ⊢
      |={⊤}=> kubeSlot (Gg := hG.goose_globalGS) γ c (k, none) ∗ kubeRec (Gg := hG.goose_globalGS) γ (recorded t d i tl) := by
  apply kubeInv_upd
  intro v
  have h := kubeW_finish (Gg := hG.goose_globalGS) γ v c k i hc d tl t ht
  cases t <;> exact h

/-- A request's counts, one step on. -/
theorem w64_add (a b : Nat) : (W64 (a : Int) : w64) + W64 (b : Int) = W64 ((a + b : Nat) : Int) := by word

end tally

end etcd_dist_client
end EtcdGrove
end Perennial
