/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper rb): sd's finding 2, route B.
-/
/-
`gprot` — **a follower's own leader commits of earlier terms, below the leader's `nextIndex`**
(`notes/hraft-antithesis-h2-refinement.md` §8, "Helper rr", "Helper rb").

An AppendEntries of term `T` to `j` with previous entry `prev` is sent from the leader's `nextIndex` for
`j` (`prev + 1`). What the Antithesis binding needs (its `LateCommit`, sd's finding 2) is that a commit index
`c` that `j` set as the leader of an earlier term, within its durable prefix, is not past `prev` when the
request's commit index covers it. The fact (`lcW`, rr's design) is time-stamped with a snapshot, so that it
is stable: `c` was within `j`'s durable prefix at a snapshot where `j`'s term was below `T`, and `c` is
covered by a recorded commit of a term below `T`. The leader keeps `lcBelow` of its `nextIndex` (every such
`c` is below it):
* at its start (`nextIndex = lastIndex + 1`), from leader completeness: a recorded commit of an earlier term
  is within the new leader's election-time log (`lcW_le_len0`, `lcBelow_init`);
* at a failed AppendEntries, from the follower's answer (`failW`: a snapshot where `j` was in `T` with its
  durable prefix below `prev`), by comparing snapshots (`failW_lcW`, `lcBelow_of_failW`);
* when it raises `nextIndex` (`lcBelow_mono`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.gprot.Install

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace github_com.hashicorp.raft
namespace gprot

open proto

section lcPure
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]
variable (γ : GNames)

/-- **`c` is an own leader commit of `j` from before `T`** (persistent; rr's `lcW`): at some snapshot `s`,
`j`'s term was below `T` and `c` within its durable prefix, and `c` is covered by a recorded commit of a
term below `T`. -/
def lcW (j : SID) (T c : Nat) : IProp GF :=
  iprop(∃ (s : Snap) (T' k p : Nat), histLb γ s ∗ ⌜s.term j < T ∧ c ≤ s.dur j ∧ T' < T ∧ c ≤ k⌝ ∗
    commitIs γ T' k p)

instance lcW_persistent j T c : Persistent (lcW (GF := GF) γ j T c) := by
  unfold lcW; infer_instance

/-- **Every own leader commit of `j` from before `T` is below `v`** (persistent): what the leader of `T`
keeps of its `nextIndex` `v` for `j`. -/
def lcBelow (j : SID) (T v : Nat) : IProp GF :=
  iprop(□ ∀ c : Nat, lcW γ j T c -∗ |={↑gprotN}=> ⌜c < v⌝)

instance lcBelow_persistent j T v : Persistent (lcBelow (GF := GF) γ j T v) := by
  unfold lcBelow; infer_instance

/-- **A failed AppendEntries' witness** (persistent; rr's `failW`): at a snapshot `sf` where the follower `j`
was in the request's term `T`, its durable prefix was below the request's previous entry `prev` and at most
its answer's last index `ll` (below `2^63`). -/
def failW (j : SID) (T prev ll : Nat) : IProp GF :=
  iprop(∃ sf : Snap, histLb γ sf ∗ ⌜sf.term j = T ∧ sf.dur j < prev ∧ sf.dur j ≤ ll ∧ ll < 2 ^ 63⌝)

instance failW_persistent j T prev ll : Persistent (failW (GF := GF) γ j T prev ll) := by
  unfold failW; infer_instance

/-- An own leader commit from its snapshot and its recorded commit. -/
theorem lcW_intro (j : SID) (T T' c k p : Nat) (s : Snap)
    (h : s.term j < T ∧ c ≤ s.dur j ∧ T' < T ∧ c ≤ k) :
    histLb (GF := GF) γ s ∗ commitIs γ T' k p ⊢ lcW γ j T c := by
  unfold lcW
  iintro ⟨#Hs, #Hc⟩
  iexists s, T', k, p
  iframe #
  ipureintro; exact h

/-- **A failure's witness bounds every own leader commit** (no invariant: the two snapshots are ordered,
and the commit's, where `j`'s term was below `T`, cannot follow the failure's, where it was `T`). -/
theorem failW_lcW (j : SID) (T prev ll c : Nat) :
    failW (GF := GF) γ j T prev ll ∗ lcW γ j T c ⊢ ⌜c < prev ∧ c ≤ ll ∧ ll < 2 ^ 63⌝ := by
  unfold failW lcW
  iintro ⟨⟨%sf, #Hf, %hf⟩, ⟨%s, %T', %k, %p, #Hs, %hs, -⟩⟩
  ihave %ho := histLb_order γ s sf $$ [Hs Hf]
  · isplitr
    · iexact Hs
    · iexact Hf
  ipureintro
  rcases ho with ho | ho
  · have := ho.2.2.1 j; omega
  · have := ho.2.1 j; omega

/-- `lcBelow` is upward closed. -/
theorem lcBelow_mono (j : SID) (T v v' : Nat) (h : v ≤ v') :
    lcBelow (GF := GF) γ j T v ⊢ lcBelow γ j T v' := by
  unfold lcBelow
  iintro #H
  imodintro
  iintro %c Hw
  ihave Hx := H $$ %c Hw
  imod Hx with %hc
  imodintro
  ipureintro; omega

/-- **`lcBelow` after a failure**: every value above what the failure's witness bounds. -/
theorem lcBelow_of_failW (j : SID) (T prev ll v : Nat) (h : ∀ c, c < prev → c ≤ ll → ll < 2 ^ 63 → c < v) :
    failW (GF := GF) γ j T prev ll ⊢ lcBelow γ j T v := by
  iintro #Hf
  unfold lcBelow
  imodintro
  iintro %c Hw
  ihave %hc := failW_lcW γ j T prev ll c $$ [Hw]
  · isplitr
    · iexact Hf
    · iexact Hw
  imodintro
  ipureintro; exact h c hc.1 hc.2.1 hc.2.2

/-- **The discharge of sd's finding 2, at the protocol level**: a commit index `c` that `i` set as the leader
of `T' ≤ T` (its recorded commit `(T', k ≥ c, p)`, with the snapshot of its setting, where `i` was in `T'` and
`c` within its durable prefix) is an own leader commit from before `T` when another server `src` leads `T`;
so it is below every `nextIndex` for `i` the leader of `T` keeps. -/
theorem lead_lcW (i src : SID) (T T' c k p : Nat) (s : Snap) (hT : T' ≤ T) (hne : src ≠ i)
    (hs : s.term i = T' ∧ c ≤ s.dur i ∧ c ≤ k) :
    leaderIs (GF := GF) γ T' i ∗ leaderIs γ T src ∗ histLb γ s ∗ commitIs γ T' k p ⊢ lcW γ i T c := by
  iintro ⟨#Hl', #Hl, #Hs, #Hc⟩
  rcases Nat.lt_or_eq_of_le hT with hlt | heq
  · iapply lcW_intro γ i T T' c k p s ⟨by omega, hs.2.1, hlt, hs.2.2⟩
    iframe #
  · subst heq
    ihave %he := leaderIs_agree γ T' i src $$ [Hl' Hl]
    · isplitr
      · iexact Hl'
      · iexact Hl
    exfalso; exact hne he.symm

end lcPure

section lc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]
variable (γ : GNames)

/-- **Leader completeness, for an own leader commit**: a recorded commit of a term `T' < T` is within the
election-time log of `T`'s leader (`ILC`). -/
theorem commit_le_len0 (E : CoPset) (hE : ↑gprotN ⊆ E) (ℓ : SID) (T n0 T' k p : Nat) (hT : T' < T) :
    Inv (GF := GF) γ ∗ (leaderIs γ T ℓ ∗ len0Is γ T n0 ∗ commitIs γ T' k p) ⊢ |={E}=> ⌜k ≤ n0⌝ := by
  apply Inv_read γ E hE
  intro σ
  unfold InvBody
  iintro ⟨⟨%hg, Hh, Hs, Hr⟩, #Hl, #Hn, #Hc⟩
  ihave ⟨Hh, %hl⟩ := H_leader_lookup γ σ T ℓ $$ [Hh]
  · isplitl [Hh]; iexact Hh; iexact Hl
  ihave ⟨Hh, %hn⟩ := H_len0_lookup γ σ T n0 $$ [Hh]
  · isplitl [Hh]; iexact Hh; iexact Hn
  ihave ⟨Hh, %hc⟩ := H_commit_lookup γ σ T' k p $$ [Hh]
  · isplitl [Hh]; iexact Hh; iexact Hc
  isplitl [Hh Hs Hr]
  · iframe; ipureintro; exact hg
  ipureintro
  have hlT : σ.leader T ≠ none := by rw [hl]; simp
  have hn0 : σ.len0 T = n0 := by
    unfold len0F at hn; rw [if_pos (Or.inl hlT)] at hn; cases hn; rfl
  obtain ⟨hcm, hadm, -⟩ := (PInv.commits hg.1).1 T' k p hc
  have hlc := hg.1.2.2.2.2.2.2.2.1 T' k p hcm hadm T hT hlT
  unfold lacks at hlc
  have := (Classical.not_not.mp hlc).1
  omega

/-- An own leader commit of `j` from before `T` is within `T`'s election-time log. -/
theorem lcW_le_len0 (E : CoPset) (hE : ↑gprotN ⊆ E) (j ℓ : SID) (T n0 c : Nat) :
    Inv (GF := GF) γ ∗ leaderIs γ T ℓ ∗ len0Is γ T n0 ∗ lcW γ j T c ⊢ |={E}=> ⌜c ≤ n0⌝ := by
  iintro ⟨#HI, #Hl, #Hn, Hw⟩
  unfold lcW
  icases Hw with ⟨%s, %T', %k, %p, -, %h, #Hc⟩
  imod commit_le_len0 γ E hE ℓ T n0 T' k p h.2.2.1 $$ [HI Hl Hn Hc] with %hk
  · iframe #
  imodintro
  ipureintro; omega

/-- **`lcBelow` at the leader's start**: any value past its election-time log. -/
theorem lcBelow_init (j ℓ : SID) (T n0 v : Nat) (h : n0 < v) :
    Inv (GF := GF) γ ∗ leaderIs γ T ℓ ∗ len0Is γ T n0 ⊢ lcBelow γ j T v := by
  iintro ⟨#HI, #Hl, #Hn⟩
  unfold lcBelow
  imodintro
  iintro %c Hw
  imod lcW_le_len0 γ (↑gprotN) (fun _ h => h) j ℓ T n0 c $$ [HI Hl Hn Hw] with %hc
  · iframe; iframe #
  imodintro
  ipureintro; omega

/-- **A leader's election-time log is within its log.** -/
theorem len0_le_log (E : CoPset) (hE : ↑gprotN ⊆ E) (i : SID) (s : SState) (n0 : Nat) :
    Inv (GF := GF) γ ∗ srvOwn γ i s ∗ leaderIs γ s.term i ∗ len0Is γ s.term n0 ⊢ |={E}=>
      srvOwn γ i s ∗ ⌜n0 ≤ s.log.length⌝ := by
  apply Inv_read γ E hE
  intro σ
  unfold InvBody
  iintro ⟨⟨%hg, Hh, Hs, Hr⟩, Ho, #Hl, #Hn⟩
  ihave ⟨Hh, %hl⟩ := H_leader_lookup γ σ s.term i $$ [Hh]
  · isplitl [Hh]; iexact Hh; iexact Hl
  ihave ⟨Hh, %hn⟩ := H_len0_lookup γ σ s.term n0 $$ [Hh]
  · isplitl [Hh]; iexact Hh; iexact Hn
  ihave ⟨Hh, Hi, Hcl, Ho, %hh⟩ := srvOwn_peek γ σ hg i s $$ [Hh Hs Ho]
  · iframe
  obtain ⟨hi, hs⟩ := hh
  subst hs
  ihave Hs := Hcl $$ Hi
  have hi' : i ∈ σ.srvs := by rw [hg.2.1]; exact hi
  have hLL : σ.log i = σ.llog (σ.term i) := leader_log σ i hg.1 hi' hl
  have hlT : σ.leader (σ.srv i).term ≠ none := by rw [hl]; simp
  have hn0 : σ.len0 (σ.srv i).term = n0 := by
    unfold len0F at hn; rw [if_pos (Or.inl hlT)] at hn; cases hn; rfl
  have hle := ((PInv.leaders hg.1).1 _ i hl).2.2.2.1
  isplitl [Hh Hs Hr]
  · iframe; ipureintro; exact hg
  isplitl [Ho]; · iexact Ho
  ipureintro
  show n0 ≤ (σ.log i).length
  rw [hLL, ← hn0]; exact hle

/-- **A leader-log index is below the bound on log lengths** (`IBounds`, the receipts): `nextIndex` set past
an entry does not overflow. -/
theorem llogIdx_lt (E : CoPset) (hE : ↑gprotN ⊆ E) (T k : Nat) (e : Entry) :
    Inv (GF := GF) γ ∗ llogIdx γ T k e ⊢ |={E}=> ⌜k < 2 ^ 62⌝ := by
  apply Inv_read γ E hE
  intro σ
  unfold InvBody
  iintro ⟨⟨%hg, Hh, Hs, Hr⟩, #Hl⟩
  ihave ⟨Hh, %hl⟩ := H_llog_lookup γ σ T k e $$ [Hh]
  · isplitl [Hh]; iexact Hh; iexact Hl
  ihave ⟨Hr, Hcc⟩ := Hr
  ihave ⟨Hr, %hb⟩ := receipt_bound _ $$ Hr
  isplitl [Hh Hs Hr Hcc]
  · iframe; ipureintro; exact hg
  ipureintro
  have h1 : k ≤ (σ.llog T).length := by
    unfold ent at hl
    by_cases hk : k = 0
    · omega
    · rw [if_neg hk] at hl
      obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hl
      omega
  have h2 := (PInv.bounds hg.1).2.1 T
  omega

/-- **An acknowledged index is below the bound on log lengths** (`IAcks`, `IBounds`). -/
theorem ackIs_lt (E : CoPset) (hE : ↑gprotN ⊆ E) (j : SID) (T m : Nat) :
    Inv (GF := GF) γ ∗ ackIs γ j T m ⊢ |={E}=> ⌜m < 2 ^ 62⌝ := by
  apply Inv_read γ E hE
  intro σ
  unfold InvBody
  iintro ⟨⟨%hg, Hh, Hs, Hr⟩, #Ha⟩
  ihave ⟨Hh, %ha⟩ := H_ack_lookup γ σ j T m $$ [Hh]
  · isplitl [Hh]; iexact Hh; iexact Ha
  ihave ⟨Hr, Hcc⟩ := Hr
  ihave ⟨Hr, %hb⟩ := receipt_bound _ $$ Hr
  isplitl [Hh Hs Hr Hcc]
  · iframe; ipureintro; exact hg
  ipureintro
  have h1 := ((PInv.acks hg.1) j T m ha).2.2.1
  have h2 := (PInv.bounds hg.1).2.1 T
  omega

end lc

end gprot
end github_com.hashicorp.raft

end Perennial
