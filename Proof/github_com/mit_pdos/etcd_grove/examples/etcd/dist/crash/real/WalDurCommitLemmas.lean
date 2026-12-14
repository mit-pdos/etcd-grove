/- Lean-first (no Rocq counterpart).

**`walDurCommitGe`'s laws** (raftcrash, 2026-12-11; the definition is `skel/Model/WalDurCommit.lean`, for kveq's
`WDOk`): a crash keeps it (`walDurCommitGe_crash`: the crash keeps a prefix at least the synced one, synced, so the
reads it constrains are among the ones constrained before), and it weakens in its bound (`walDurCommitGe_mono`).

Defs tier: pure lemmas. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.WalDurCommit

@[expose] public section

set_option autoImplicit false

namespace Perennial.EtcdGrove.Skel.Model

section durCommitLaws
variable {P : Params}

/-- **A crash keeps the durable commit's lower bound** (`walAbsCrashG`: a prefix `k` at least the synced mark `m`
survives, synced at `k`; a read at or after `k` is at or after `m`). -/
theorem walDurCommitGe_crash {w w' : WalAbsG P.Md (RS P)} {j : Nat} (hc : walAbsCrashG w w')
    (hw : walDurCommitGe w j) : walDurCommitGe w' j := by
  cases w with
  | none =>
    intro md H m e
    simp only [walAbsCrashG] at hc
    subst hc; cases e
  | made md H m =>
    obtain ⟨k, hmk, hkH, rfl⟩ := hc
    intro md' H' m' e i hi hki
    cases e
    have hi' : i < H.length := by simp at hi; omega
    have he : (H.take k)[i]'hi = H[i]'hi' := List.getElem_take
    rw [he]
    exact hw md H m rfl i hi' (by omega)

/-- **The bound weakens**. -/
theorem walDurCommitGe_mono {w : WalAbsG P.Md (RS P)} {j j' : Nat} (hj : j' ≤ j) (hw : walDurCommitGe w j) :
    walDurCommitGe w j' := fun md H m e i hi hm => Nat.le_trans hj (hw md H m e i hi hm)

end durCommitLaws

end Perennial.EtcdGrove.Skel.Model
