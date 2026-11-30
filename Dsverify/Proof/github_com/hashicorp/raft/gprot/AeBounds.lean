/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ae).
-/
/-
`gprot` — **a valid AppendEntries, read against the protocol state** (`notes/hraft-antithesis-h2-refinement.md`
§8, "Helper ae"): from `aeValid`, a lower bound `σ` of the protocol state (`psLb`, with `GInv`) of which the
request is valid (`AEok`), and the request's numbers below `2^62` (its term a leader's, at most `maxT`; its
indexes within the leader log, at most `maxI`; its terms at most its term): what a report of the request (whose
fields are Go `int`s) needs to equal the checker's values. With a durable lower bound of the sender, the same
`σ` has it.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.gprot.Lc
public import Dsverify.Proof.github_com.hashicorp.raft.gprot.Lb

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace github_com.hashicorp.raft
namespace gprot

open proto

/-! ## Pure facts -/

/-- **An entry of a leader log has a term at most the leader's** (`ILeaders`: the election part's terms are
below `T`, the rest are `T`). -/
theorem llog_term_le (σ : PState) (hP : PInv σ) (T : Nat) (hl : σ.leader T ≠ none) (k : Nat) (e : Entry)
    (he : ent (σ.llog T) k = some e) : e.term ≤ T := by
  obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.mp hl
  obtain ⟨_, _, _, _, _, hlt, heq, _⟩ := hP.2.1.1 T ℓ hℓ
  by_cases hk : σ.len0 T < k
  · exact Nat.le_of_eq (heq k e hk he)
  · have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp [ent] at he
      · exact h0
    have := hlt k hk1 (by omega)
    simp only [termAt, he] at this
    omega

theorem llog_termAt_le (σ : PState) (hP : PInv σ) (T : Nat) (hl : σ.leader T ≠ none) (k : Nat) :
    termAt (σ.llog T) k ≤ T := by
  unfold termAt
  split
  · rename_i e he; exact llog_term_le σ hP T hl k e he
  · exact Nat.zero_le _

/-- **A valid request's numbers** (`AEok`): its term at most `maxT`, its indexes at most `maxI`, its terms at
most its term. -/
theorem AEok_bounds (σ : PState) (hP : PInv σ) (T prev pt : Nat) (ents : RLog) (lci : Nat)
    (h : AEok σ T prev pt ents lci) :
    T ≤ σ.maxT ∧ prev + ents.length ≤ σ.maxI ∧ pt ≤ T ∧ lci ≤ σ.maxI ∧ ∀ e ∈ ents, e.term ≤ T := by
  obtain ⟨hl, hlen, hp0, hp1, hents, hc⟩ := h
  have hmax := hP.2.2.2.2.2.2.2.2.2.2.1.2.1 T
  refine ⟨leader_le_maxT σ T hP hl, by omega, ?_, ?_, ?_⟩
  · by_cases h0 : prev = 0
    · rw [hp0 h0]; exact Nat.zero_le _
    · rw [← hp1 (by omega)]; exact llog_termAt_le σ hP T hl prev
  · rcases hc with h0 | ⟨⟨T', k', p', -, -, -, hag⟩, -⟩
    · omega
    · exact Nat.le_trans hag.1 hmax
  · intro e he
    rw [hents] at he
    have he' : e ∈ σ.llog T := List.mem_of_mem_drop (List.mem_of_mem_take he)
    obtain ⟨n, hn, hne⟩ := List.getElem_of_mem he'
    apply llog_term_le σ hP T hl (n + 1) e
    simp only [ent, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem hn, hne]

/-- The numbers of a valid request, below `2^62` (given `maxT + maxI` below it, the receipts). -/
def AeBnd (T prev pt : Nat) (ents : RLog) (lci : Nat) : Prop :=
  T < 2 ^ 62 ∧ prev < 2 ^ 62 ∧ pt < 2 ^ 62 ∧ lci < 2 ^ 62 ∧ ∀ e ∈ ents, e.term < 2 ^ 62

section ae
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]
variable (γ : GNames)

/-- **A valid request, against the protocol state**: a lower bound `σ` (with `GInv`) of which the request is
valid, and its numbers below `2^62`. -/
theorem aeValid_get (E : CoPset) (hE : ↑gprotN ⊆ E) (T prev pt : Nat) (ents : RLog) (lci : Nat) :
    Inv (GF := GF) γ ∗ aeValid γ T prev pt ents lci ⊢
      |={E}=> ∃ σ : PState, ⌜GInv γ σ ∧ AEok σ T prev pt ents lci ∧ AeBnd T prev pt ents lci⌝ ∗ psLb γ σ := by
  apply Inv_read γ E hE
  intro σ
  iintro ⟨Hb, #Hv⟩
  ihave ⟨Hb, #Hlb⟩ := InvBody_psLb γ σ $$ Hb
  unfold InvBody
  icases Hb with ⟨%hg, Hh, Hs, Hr, Hcc⟩
  ihave ⟨Hh, %hae⟩ := H_AEok γ σ T prev pt ents lci $$ [Hh Hv]
  · iframe Hh Hv
  ihave ⟨Hr, %hb⟩ := receipt_bound _ $$ Hr
  isplitl [Hh Hs Hr Hcc]
  · iframe; ipureintro; exact hg
  iexists σ
  iframe Hlb
  ipureintro
  obtain ⟨h1, h2, h3, h4, h5⟩ := AEok_bounds σ hg.1 T prev pt ents lci hae
  refine ⟨hg, hae, by omega, by omega, by omega, by omega, fun e he => ?_⟩
  have := h5 e he
  omega

/-- **The same, at the request's sender's send** (`i` the leader of `T`, sending to the server `j`, with a
durable lower bound `d` of `i`, or `d = 0`): the lower bound `σ` has `i` as the leader of `T` (a server), `j` among
its servers and `d` within `i`'s durable prefix. -/
theorem aeValid_get_send (E : CoPset) (hE : ↑gprotN ⊆ E) (T prev pt : Nat) (ents : RLog) (lci : Nat)
    (i j : SID) (d : Nat) :
    Inv (GF := GF) γ ∗ aeValid γ T prev pt ents lci ∗ leaderIs γ T i ∗ isSrv γ j ∗ (⌜d = 0⌝ ∨ durLb γ i d) ⊢
      |={E}=> ∃ σ : PState, ⌜GInv γ σ ∧ AEok σ T prev pt ents lci ∧ AeBnd T prev pt ents lci ∧
        σ.leader T = some i ∧ i ∈ σ.srvs ∧ j ∈ σ.srvs ∧ d ≤ (σ.srv i).dur.1⌝ ∗ psLb γ σ := by
  apply Inv_read γ E hE
  intro σ
  iintro ⟨Hb, #Hv, #Hl, #Hj, #Hd⟩
  ihave ⟨Hb, #Hlb⟩ := InvBody_psLb γ σ $$ Hb
  unfold InvBody
  icases Hb with ⟨%hg, Hh, Hs, Hr, Hcc⟩
  ihave ⟨Hh, %hae⟩ := H_AEok γ σ T prev pt ents lci $$ [Hh Hv]
  · iframe Hh Hv
  ihave ⟨Hh, %hl⟩ := H_leader_lookup γ σ T i $$ [Hh]
  · isplitl [Hh]; iexact Hh; iexact Hl
  unfold isSrv
  ihave ⟨Hh, %hvj⟩ := H_voter_lookup γ σ j $$ [Hh]
  · isplitl [Hh]; iexact Hh; iexact Hj
  have hv : i ∈ σ.srvs := (hg.1.2.1.1 T i hl).1
  have hi : i ∈ γ.srvs := by rw [← hg.2.1]; exact hv
  ihave ⟨Hs, %hx⟩ : iprop(([∗list] i ∈ γ.srvs, srvG γ i (σ.srv i)) ∗ ⌜d ≤ (σ.srv i).dur.1⌝) $$ [Hs]
  · icases Hd with (%h0 | #Hd)
    · iframe Hs; ipureintro; omega
    ihave ⟨Hi, Hcl⟩ := srvs_peek γ σ i hi $$ Hs
    ihave ⟨Hi, %hx⟩ := srvG_dur_lb γ i (σ.srv i) d $$ [Hi]
    · isplitl [Hi]; iexact Hi; iexact Hd
    ihave Hs := Hcl $$ Hi
    iframe Hs; ipureintro; exact hx
  ihave ⟨Hr, %hb⟩ := receipt_bound _ $$ Hr
  isplitl [Hh Hs Hr Hcc]
  · iframe; ipureintro; exact hg
  iexists σ
  iframe Hlb
  ipureintro
  obtain ⟨h1, h2, h3, h4, h5⟩ := AEok_bounds σ hg.1 T prev pt ents lci hae
  refine ⟨hg, hae, ⟨by omega, by omega, by omega, by omega, fun e he => ?_⟩, hl, hv, hvj, hx⟩
  have := h5 e he
  omega

end ae

end gprot
end github_com.hashicorp.raft

end Perennial
