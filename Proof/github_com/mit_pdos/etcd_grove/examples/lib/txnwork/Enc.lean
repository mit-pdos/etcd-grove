/-
Lean-first (no Rocq counterpart).

# txnwork: a server step's revision (what is left of the old model's encoding)

Until the kv scw rework (2026-12-05) this module held the old abstract model's encoding (`outOf`,
`decOut_outOf`, `GoodKV`, ...), which the Go mirror (`ModelLemmas.lean`, `Steps.lean`) replaced: the
call path relates etcd's state to the mirror's store directly (`Refine.lean`). Left here, for k8s's
`etcd3/Steps.lean`: **`kvOpStep_cases`**, a key-value operation's step keeps the state or moves to the
next revision.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxnModelKV

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Classical

section enc
variable [GooseExts]

/-- A step's revision: the same state, or the next revision (a key-value operation's: a lease's
grant changes the state at the same revision). -/
theorem kvOpStep_cases (op : KVOp) (σ : KVState) (hop : op.isKV) :
    kvOpStep op σ = σ ∨ (kvOpStep op σ).rev = σ.rev + 1 := by
  have hc : ∀ cs, σ.commit cs = σ ∨ (σ.commit cs).rev = σ.rev + 1 := by
    intro cs
    by_cases h : cs = []
    · subst h; exact Or.inl (KVState.commit_nil σ)
    · exact Or.inr (KVState.commit_rev σ cs h)
  cases op with
  | put o =>
    simp only [kvOpStep]
    split
    · exact Or.inl rfl
    split
    · exact Or.inl rfl
    · exact hc _
  | range o => exact Or.inl rfl
  | deleteRange o => exact hc _
  | txn t =>
    simp only [kvOpStep]
    split
    · exact hc _
    · exact Or.inl rfl
  | leaseGrant _ _ => exact hop.elim
  | leaseRevoke _ => exact hop.elim

end enc

end etcd_txnlin
end EtcdGrove
end Perennial
