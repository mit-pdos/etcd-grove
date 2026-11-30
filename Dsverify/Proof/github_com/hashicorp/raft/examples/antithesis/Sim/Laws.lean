/-
Lean-first (no Rocq counterpart).

# H2's refinement (#68): the committing laws, final statements (helper se, 2026-11-30)

Helper sd proved the laws of the reports that commit (`Sim/Commit.lean`, `C.sim_<kind>`) over `Sim` and
its separate commit invariants `SimC`; `SimC` is now `Sim.com`, so the final statements
(`Sim/Defs.lean`'s `sim_<kind>.law`) take `Sim` alone. Each is its `C.` version with `hS.com` passed and
the `SimC` conclusion dropped (it is in the `Sim` concluded). Defs tier.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Commit
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Sync

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftSim

open HraftCheck
open github_com.hashicorp.raft.proto

/-- **`sim_sendAppend.law` holds.** -/
theorem sim_sendAppend : sim_sendAppend.law := by
  intro cfg S σ V i j kind T prev pt ents lci hS hP h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  obtain ⟨S', a, b, -, d⟩ :=
    C.sim_sendAppend cfg S σ V i j kind T prev pt ents lci hS hS.com hP h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨S', a, b, d⟩

/-- **`sim_replyAppendOk.law` holds.** -/
theorem sim_replyAppendOk : sim_replyAppendOk.law := by
  intro cfg S σ V i src prev pt ents lci c k hS hP h1 h2 h3 h4 h5 hL h7 h8 h9 h10 h11 h12
  have h6 : aeFact src i (V i).dur.term prev pt ents lci ∈ S.msgs :=
    hS.flight_msgs h1 h5 (by rw [NodeV.cur_none h3]; exact Int.le_refl _)
  obtain ⟨S', a, b, -, d, e⟩ :=
    C.sim_replyAppendOk cfg S σ V i src prev pt ents lci c k hS hS.com hP h1 h2 h3 h4 h5 h6 hL h7 h8 h9 h10 h11 h12
  exact ⟨S', a, b, d, e⟩

/-- **`sim_fsmApply.law` holds.** -/
theorem sim_fsmApply : sim_fsmApply.law := by
  intro cfg S σ V i idx c k e hS hP h1 h2 h3 h4 h5 h6 h7 h8 h9 h10'
  have h10 : (c : Int) ≤ S.commitIndex[k]! ∨ (∃ T', T' ≤ (V i).cur.term ∧ LedOk S σ i T' c) ∨
      (S.ledCommit k c = .ok false ∧ ∃ src prev pt ents lci,
        (V i).flight = some (aeFact src i (V i).cur.term prev pt ents lci) ∧
        aeFact src i (V i).cur.term prev pt ents lci ∈ S.msgs ∧ c ≤ lci ∧ c ≤ prev + ents.length ∧
        σ.leader (V i).cur.term = some src ∧ σ.acked i (V i).cur.term (prev + ents.length) ∧
        AEok σ (V i).cur.term prev pt ents lci ∧
        agree (V i).cur.log (σ.llog (V i).cur.term) (prev + ents.length)) := by
    rcases h10' with h | h | ⟨hl, src, prev, pt, ents, lci, hf, hrest⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hl, src, prev, pt, ents, lci, hf, hS.flight_msgs h1 hf (Int.le_refl _), hrest⟩)
  obtain ⟨S', a, b, -, d⟩ :=
    C.sim_fsmApply cfg S σ V i idx c k e hS hS.com hP h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨S', a, b, d⟩

/-- **`sim_replyVoteMoved.law` holds.** -/
theorem sim_replyVoteMoved : sim_replyVoteMoved.law := by
  intro cfg S σ V i c kind T li lt rt cm k g hS hP h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  obtain ⟨S', a, b, -, d, e, f⟩ :=
    C.sim_replyVoteMoved cfg S σ V i c kind T li lt rt cm k g hS hS.com hP h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact ⟨S', a, b, d, e, f⟩

/-- **`sim_replyAppendFail.law` holds.** -/
theorem sim_replyAppendFail : sim_replyAppendFail.law := by
  intro cfg S σ V i src T prev pt ents lci rt cm k hS hP h1 h2 h3 h4 h5
  obtain ⟨S', a, b, -⟩ :=
    C.sim_replyAppendFail cfg S σ V i src T prev pt ents lci rt cm k hS hS.com hP h1 h2 h3 h4 h5
  exact ⟨S', a, b⟩

/-- **`sim_replyPrevote.law` holds.** -/
theorem sim_replyPrevote : sim_replyPrevote.law := by
  intro cfg S σ V i c T li lt rt cm k g hS hP h1 h2 h3 h4 h5 h6
  obtain ⟨S', a, b, -, d⟩ :=
    C.sim_replyPrevote cfg S σ V i c T li lt rt cm k g hS hS.com hP h1 h2 h3 h4 h5 h6
  exact ⟨S', a, b, d⟩

end HraftSim
end EtcdGrove
end Perennial
