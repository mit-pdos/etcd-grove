/-
The protocol facts the execution proofs use (notes/epaxos-optimized-quorum-plan.md §12.4): decided
values only accumulate along protocol runs (`committedVal_mono`), are unique under Agreement
(`committedVal_unique`), a committed record holds the decided value (`committedVal_of_rec`), and a
committed record keeps it along a code-level step (`CStep.ck`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.InvExec
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.ComKeep

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable [EpN]

theorem commitIssued_mono {S S' : Sys WCmd} (h : Reach S S') {x : InstId} {b : Int} {v : Val WCmd}
    (hc : commitIssued S x b v) : commitIssued S' x b v := by
  have hg := h.grows
  rcases hc with ⟨l, fr, to, hm⟩ | ⟨p, he⟩
  · exact Or.inl ⟨l, fr, to, hg.sent.subset hm⟩
  · exact Or.inr ⟨p, hg.evs.subset he⟩

theorem committedVal_mono {S S' : CSys} (h : Reach S.core S'.core) {x : InstId} {v : Val WCmd}
    (hc : S.committedVal x v) : S'.committedVal x v := by
  obtain ⟨b, hb⟩ := hc
  exact ⟨b, commitIssued_mono h hb⟩

theorem committedVal_unique {S : CSys} (hA : agreement S.core) {x : InstId} {v v' : Val WCmd}
    (h : S.committedVal x v) (h' : S.committedVal x v') : v = v' := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨b', hb'⟩ := h'
  exact hA x b b' v v' hb hb'

theorem committedVal_of_rec {S : CSys} (hR : Reachable S.core) {p : Nat} {x : InstId}
    {r : InstRec WCmd} (hr : (S.core.rs p).inst x = some r) (hs : stCOMMITTED ≤ r.status) :
    S.committedVal x (valOf r) :=
  ⟨r.vbal, Or.inr ⟨p, (commitEv_reachable S.core hR p x r hr).2 hs⟩⟩

/-- A code-level step keeps every committed record committed with its value. -/
theorem CStep.ck {S S' : CSys} (hR : Reachable S.core) (h : CStep S S') (p : Nat) :
    CK (S.core.rs p) (S'.core.rs p) :=
  reach_ck hR h.core p

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
