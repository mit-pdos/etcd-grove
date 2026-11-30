/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): pure laws for the proofs of the
binding's writes and `Boot` (helper "ops").
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.RaftActLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Tla.Binding

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

namespace State.Bounded
variable {s : State}

theorem junk {k : Nat} (h : s.Bounded) (hw : s.Wf) (hk : k < s.cfg.server.length) :
    -2 ^ 62 < s.junk[k]! ∧ s.junk[k]! < 2 ^ 62 := by
  obtain ⟨b, hb, hW⟩ := h
  exact numIn.lt hb (hW.junk _ (getElem!_mem (by rw [hw.len_junk]; exact hk)))

end State.Bounded

end HraftCheck
end EtcdGrove
end Perennial
