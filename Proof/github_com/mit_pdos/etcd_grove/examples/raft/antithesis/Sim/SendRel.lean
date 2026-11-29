/-
Lean-first (no Rocq counterpart).

# The refinement to Antithesis's binding: the relation after a `send` (#33 S4, the invariant phase)

What `Send` (B 510-593) leaves is the state with the announced write taken back and, for a grant or
an acknowledgement, one more fact in `msgs` and possibly the node's `confirmed` moved (`sendS`).
`send_rel`: under side conditions on the new facts and confirmation (`SendOk`, which `Send.lean`
proves per message type), the relation holds of it, with the message on the network and the
node's unreported messages one fewer.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.Logs

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace AntSim

open AntCheck

/-- What `Send` leaves (and `Step`'s `i`): the announced write taken back, the facts `M`, the
confirmations `C` (B 529, 541, 568-575, 580). -/
def sendS (S : State) (n : Nat) (M : List Fact) (C : List Confirmed) : State :=
  { S with undo := S.undo.set n none, msgs := M, confirmed := C, i := S.i + 1 }

theorem mem_lset_add {α : Type} [DecidableEq α] {s : List α} {x y : α} :
    y ∈ lset.add s x ↔ y ∈ s ∨ y = x := by
  unfold lset.add
  split
  · rename_i h
    have hx : x ∈ s := List.contains_iff_mem.mp h
    exact ⟨.inl, fun h' => h'.elim id (fun e => e ▸ hx)⟩
  · simp

theorem server_has {N : Nat} (j : Fin N) : SSet.has (namesL N) (nameOf (nodeId j)) = true := by
  unfold SSet.has
  rw [List.contains_iff_mem, ← server_get j]
  rw [getElem!_pos (namesL N) j.val (by rw [namesL_length]; exact j.isLt)]
  exact List.getElem_mem _

section rel
variable [GooseExts]

theorem nameOf_ne_nil {R : RunCfg} (j : Fin R.N) : nameOf (nodeId j) ≠ [] := by
  intro h
  exact nodeId_ne_zero j (nameOf_inj (h.trans nameOf_zero.symm))

theorem AckIn.mono {S S' : State} (h : ∀ f ∈ S.msgs, f ∈ S'.msgs) {src dst : Str} {t k : Int}
    (ha : AckIn S src dst t k) : AckIn S' src dst t k := by
  obtain ⟨a, ha, h1⟩ := ha; exact ⟨a, h _ ha, h1⟩

/-- The side conditions of a `send` of `q` at node `n` leaving the facts `M` and the confirmations
`C`: `M` only adds grants and acks of the node to a server, at most at its term, `C` moves only the
node's confirmation, which stays a prefix of its leader log and above the node's acks at its term
(C3), and either stays or moves to the node's term, in `ledLog`, not below it at the same term; the
message is between servers, of a type in scope and a term the node has; what C4 needs of it holds
after. -/
structure SendOk (R : RunCfg) (S : State) (n : Fin R.N) (q : Msg) (M : List Fact) (C : List Confirmed) :
    Prop where
  sub : ∀ f ∈ S.msgs, f ∈ M
  new : ∀ f ∈ M, f ∉ S.msgs → f.type ≠ go!"vote" ∧ f.src = nameOf (nodeId n) ∧
    ∃ j : Fin R.N, f.dst = nameOf (nodeId j)
  clen : C.length = R.N
  cother : ∀ k : Fin R.N, k ≠ n → C[k.val]! = S.confirmed[k.val]!
  conf : ∀ l, S.ledLog.get (C[n.val]!).term = .ok l →
    (C[n.val]!).index ≤ (S.log[n.val]!).length ∧ (C[n.val]!).index ≤ l.length ∧
    (S.log[n.val]!).take (C[n.val]!).index.toNat = l.take (C[n.val]!).index.toNat
  acks : ∀ a ∈ M, a.type = go!"ack" → a.src = nameOf (nodeId n) → a.term = S.currentTerm[n.val]! →
    ((C[n.val]!).term = a.term ∧ a.index ≤ (C[n.val]!).index) ∨ a.index ≤ S.commitIndex[n.val]!
  ty : q.ty = .vote ∨ q.ty = .voteResp ∨ q.ty = .app ∨ q.ty = .appResp ∨ q.ty = .heartbeat ∨
    q.ty = .heartbeatResp ∨ q.ty = .propose ∨ q.ty = .preVote ∨ q.ty = .preVoteResp ∨
    q.ty = .readIndex ∨ q.ty = .readIndexResp
  src : q.ty ≠ .readIndex → q.ty ≠ .propose → q.src = nodeId n ∧
    (PreTermKeep q ∨ uint.Z q.term ≤ S.currentTerm[n.val]!)
  /-- a forwarded read request or (#44, antithesis forwarding) proposal: at term `0`, from its source, a
  node -/
  fwd : (q.ty = .readIndex ∨ q.ty = .propose) → q.term = W64 0 ∧ ∃ i : Fin R.N, q.src = nodeId i
  pvo : PreVoterOk R q
  dst : ∃ j : Fin R.N, q.dst = nodeId j
  req : (q.ty = .app ∨ q.ty = .heartbeat) → (toAppendFact (msgOf q q.dst) >>= S.sendable) = .ok true
  vote : q.ty = .vote → ∃ f, voteFact (msgOf q q.dst) = .ok f ∧ f ∈ M
  grant : (q.ty = .voteResp ∧ q.reject = false) →
    ({ type := go!"grant", src := nameOf q.src, dst := nameOf q.dst, term := uint.Z q.term } : Fact) ∈ M
  ack : (q.ty = .appResp ∧ q.reject = false ∧ q.index ≠ W64 0) →
    AckIn (sendS S n.val M C) (nameOf q.src) (nameOf q.dst) (uint.Z q.term) (uint.Z q.index)
  ackt : ∀ a ∈ M, a ∉ S.msgs → a.type = go!"ack" → a.term ≤ S.currentTerm[n.val]!
  cmono : C[n.val]! = S.confirmed[n.val]! ∨
    ((C[n.val]!).term = S.currentTerm[n.val]! ∧ S.ledLog.has (C[n.val]!).term = true ∧
      ((S.confirmed[n.val]!).term = (C[n.val]!).term →
        (S.confirmed[n.val]!).index ≤ (C[n.val]!).index))
  hb : q.ty = .heartbeat → ∀ j : Fin R.N, q.dst = nodeId j → S.currentTerm[j.val]! ≤ uint.Z q.term →
    ((C[j.val]!).term = uint.Z q.term ∧ uint.Z q.commit ≤ (C[j.val]!).index) ∨
      uint.Z q.commit ≤ S.commitIndex[j.val]!
  lcm : (q.ty = .app ∨ q.ty = .heartbeat) → S.role[n.val]! ≠ follower →
    S.currentTerm[n.val]! = uint.Z q.term → uint.Z q.commit ≤ S.commitIndex[n.val]!
  /-- a new grant fact's vote is recorded (B 540; #33 parity B2, Sim round 27: the grants' `EffTerm`
  bound, `UndoRevD`) -/
  grantV : ∀ f ∈ M, f ∉ S.msgs → f.type = go!"grant" →
    ({ voter := f.src, term := f.term, cand := f.dst } : VoteRec) ∈ S.votes

end rel

end AntSim
end EtcdGrove
end Perennial
