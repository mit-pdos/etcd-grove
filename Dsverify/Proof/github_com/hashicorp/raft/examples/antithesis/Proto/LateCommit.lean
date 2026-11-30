/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper rb): sd's finding 2, discharged.
-/
/-
# A leader commit at a follower's reply (sd's finding 2, `notes/hraft-antithesis-h2-refinement.md` §8)

`sim_replyAppendOk.law`'s leader-commit case asks `lci < c` (the binding's `LateCommit`); otherwise the commit
must be covered by the request (`c ≤ lci ∧ c ≤ prev + |ents|`, the follower case). `lateCommit_or_covered`
gives one of the two for a leader commit `c` of the replying node `i` at `T' ≤ T` (raft's `cidxLead`, from
the commit index's provenance `cidxProv`), with the request's sender `src ≠ i` the leader of `T` and the
request's `aePrev` (which the tracer's `aeLaw` receives at the send, under the hook `noSnap`, set by H2's
hooks: `tracerHooks_noSnap`). The Report proof then picks `CommitWhy.leader` or `CommitWhy.follower`
(`accOk_replyAppendOk`'s `hwL`, `hwF`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Proto.Hooks
public import Dsverify.Proof.github_com.hashicorp.raft.core.Defs

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open Iris Iris.BI
open github_com.hashicorp.raft github_com.hashicorp.raft.proto github_com.hashicorp.raft.gprot

section late
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- **sd's finding 2, discharged**: a leader commit `c` of `i` at `T' ≤ T`, replying to an AppendEntries of
`T` from another server `src` (the leader of `T`) with the hook `noSnap` set, is past the request's commit
index or covered by the request. -/
theorem lateCommit_or_covered (γ : GNames) (rc : RCtx GF) (i src : SID) (T T' c prev : Nat) (ents : RLog)
    (lci : Nat) (hns : rc.hk.noSnap = true) (hT : T' ≤ T) (hne : src ≠ i) :
    cidxLead (GF := GF) γ rc i c T' ∗ leaderIs γ T src ∗ aePrev γ rc.hk.noSnap i T prev ents lci ⊢
      |={↑gprotN}=> ⌜lci < c ∨ (c ≤ lci ∧ c ≤ prev + ents.length)⌝ := by
  rw [hns]
  iintro H
  imod (cidxLead_lci γ rc i src T T' c prev ents lci hT hne) $$ H with %h
  imodintro
  ipureintro
  by_cases hc : c ≤ lci
  · exact Or.inr ⟨hc, h hc⟩
  · exact Or.inl (by omega)

end late

end HraftAnt
end EtcdGrove
end Perennial
