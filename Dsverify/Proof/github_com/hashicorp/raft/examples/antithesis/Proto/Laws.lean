/-
Lean-first (no Rocq counterpart).

# #68 H2: the refinement's laws, bundled (helper se, 2026-11-30)

`simLaws`: the bundle `SimLaws` (`Proto/Defs.lean`) the report protocol takes, from the laws proved in
`Sim/` (each field names its theorem). Defs tier (pure). No hypothesis left (helper sf).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Proto.Defs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Laws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Mono

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open HraftSim HraftCheck
open github_com.hashicorp.raft.proto

/-- **The refinement's laws hold** (helper sf, 2026-11-30: with the tokens' stability, `Sim/Mono.lean`'s
`tok_stable_holds`). -/
theorem simLaws : SimLaws where
  tokStable := tok_stable_holds
  sync := sim_sync
  madeH := sim_madeH
  gc := sim_gc
  boot := sim_boot
  stableSetAdopt := sim_stableSetAdopt
  stableSetSame := sim_stableSetSame
  stableSetElect := sim_stableSetElect
  stableSetVoteCand := sim_stableSetVoteCand
  stableSetVoteTerm := sim_stableSetVoteTerm
  logStoreLeader := sim_logStoreLeader
  logStoreFollower := sim_logStoreFollower
  logDelete := sim_logDelete
  roleLeader := sim_roleLeader
  roleOther := sim_roleOther
  noStep := sim_noStep
  returnVote := sim_returnVote
  returnAppend := sim_returnAppend
  returnFree := sim_returnFree
  sendVote := sim_sendVote
  sendPrevote := sim_sendPrevote
  sendTimeoutNow := sim_sendTimeoutNow
  recvAppend := sim_recvAppend
  replyTimeoutNow := sim_replyTimeoutNow
  replyVote := sim_replyVote
  sendAppend := sim_sendAppend
  replyAppendOk := sim_replyAppendOk
  fsmApply := sim_fsmApply
  replyVoteMoved := sim_replyVoteMoved
  replyAppendFail := sim_replyAppendFail
  replyPrevote := sim_replyPrevote


/-! ## Acceptance of the committing reports, from the commit tokens (helper sf, 2026-11-30)

`Tok.cidx n c` (node `n`'s commit index at least `c`) discharges the laws' `c ≤ S.commitIndex[k]!`;
`Tok.recd T c` (`sendAppend`'s `RecOk`, or the term over) is what a send mints and the next send of the
same commit takes. -/

/-- The commit token at the node's position. -/
theorem cidx_of_tok {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {i : SID} (hi : i ∈ σ.srvs) {k : Nat} (hk : S.cfg.server[k]? = some (nameOf i)) {c : Nat}
    (ht : TokOk S (.cidx (nameOf i) c)) : (c : Int) ≤ S.commitIndex[k]! := by
  obtain ⟨k', hk', -, -, hpos⟩ := hS.node hi
  have hkk : k' = k := by
    have := (idx_of hS.nodup hk'.1).symm.trans (idx_of hS.nodup hk)
    exact Except.ok.inj this
  subst hkk
  have : S.commitIndex[posN S (nameOf i)]! ≥ c := ht
  rw [hpos] at this; exact this

/-- `RecOk` as the recorded commit of `RecI`. -/
theorem RecOk.recI {S : State} {T c : Nat} (h : RecOk S T c) : RecI S T c := by
  rcases h with h | ⟨h1, p, hp, h2, h3⟩
  · left; omega
  · right; exact ⟨by omega, p, hp, h2, h3⟩

/-- **rpc.reply, a vote, the commit not moved** (`sim_replyVote.law`): the node's commit token
(`Tok.cidx`), and for a grant its vote (`Tok.vote`); the grant's token minted. -/
theorem accOk_replyVote (h : sim_replyVote.law) (cfg : Config) (i c : SID) (v : NodeV) (T li lt rt cm : Nat)
    (g : Bool) (hg : g = false → v.ann = none ∧ rt ≤ v.dur.term) :
    AccOk cfg i v (atNode (nameOf i) (evReply go!"vote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)) v
      (.ready (nameOf i) :: .cidx (nameOf i) cm :: .vote (nameOf i) T (nameOf c) :: [])
      (if g then [.fact (grantFactOf i c T)] else [])
      (fun σ => g = true → ∃ L b, σ.votes i T = some (c, L, b)) := by
  intro S σ V hS hP hi hV htok hA
  subst hV
  obtain ⟨k, hk⟩ := hS.nodes i hi
  obtain ⟨S', hT, hS', hg'⟩ := h cfg S σ V i c T li lt rt cm k g hS hP hi (htok (.ready (nameOf i)) (by simp)) hk.1
    (cidx_of_tok hS hi hk.1 (htok (.cidx (nameOf i) cm) (by simp))) (fun e => ⟨htok (.vote (nameOf i) T (nameOf c)) (by simp), hA e⟩) hg
  refine ⟨S', hT, by rw [HraftAnt.upd_self]; exact hS', ?_⟩
  intro t ht
  cases g
  · simp at ht
  · simp only [if_true, List.mem_singleton] at ht; subst ht; exact hg' rfl

/-- **rpc.reply, an append's failure, the commit not moved** (`sim_replyAppendFail.law`). -/
theorem accOk_replyAppendFail (h : sim_replyAppendFail.law) (cfg : Config) (i src : SID) (v : NodeV)
    (T prev pt : Nat) (ents : RLog) (lci rt cm : Nat) (hrt : rt ≤ v.cur.term) :
    AccOk cfg i v (atNode (nameOf i) (evReply go!"append" (nameOf src) (aeReqOf T prev pt ents lci)
        (aeRespOf rt false) cm)) { v with flight := none }
      [.ready (nameOf i), .cidx (nameOf i) cm] [] (fun _ => True) := by
  intro S σ V hS hP hi hV htok _
  subst hV
  obtain ⟨k, hk⟩ := hS.nodes i hi
  obtain ⟨S', hT, hS'⟩ := h cfg S σ V i src T prev pt ents lci rt cm k hS hP hi (htok (.ready (nameOf i)) (by simp)) hk.1 hrt
    (cidx_of_tok hS hi hk.1 (htok (.cidx (nameOf i) cm) (by simp)))
  exact ⟨S', hT, hS', by simp⟩

/-- **rpc.reply, a pre-vote, the commit not moved** (`sim_replyPrevote.law`): the pre-grant's token is
minted given the request's (`PvTok`), which the caller holds when the request is a fact. -/
theorem accOk_replyPrevote (h : sim_replyPrevote.law) (cfg : Config) (i c : SID) (v : NodeV)
    (T li lt rt cm : Nat) (g : Bool)
    (hg : g = true → c ≠ i ∧ v.cur.term ≤ T ∧ upToDate li lt v.cur.log) :
    AccOk cfg i v (atNode (nameOf i) (evReply go!"prevote" (nameOf c) (rvReqOf T li lt) (rvRespOf rt g) cm)) v
      [.ready (nameOf i), .cidx (nameOf i) cm] [] (fun σ => c ∈ σ.srvs) := by
  intro S σ V hS hP hi hV htok hc
  subst hV
  obtain ⟨k, hk⟩ := hS.nodes i hi
  obtain ⟨S', hT, hS', -⟩ := h cfg S σ V i c T li lt rt cm k g hS hP hi (htok (.ready (nameOf i)) (by simp)) hc hk.1
    (cidx_of_tok hS hi hk.1 (htok (.cidx (nameOf i) cm) (by simp))) hg
  exact ⟨S', hT, by rw [HraftAnt.upd_self]; exact hS', by simp⟩

/-- **rpc.send, an append or heartbeat, its commit recorded** (`sim_sendAppend.law`): the node's
leadership (`Tok.leader`) and the commit's record (`Tok.recd`, minted by the previous send of it, or the
term over); the send's own `Tok.recd` minted. (A leader commit not yet recorded, `LedOk`, is the law's
third case: its acceptance takes the ack tokens of a quorum, not stated here.) -/
theorem accOk_sendAppend (h : sim_sendAppend.law) (cfg : Config) (i j : SID) (v : NodeV) (kind : Str)
    (T prev pt : Nat) (ents : RLog) (lci : Nat) (hji : j ≠ i)
    (hk : kind = go!"append" ∨ kind = go!"heartbeat") :
    AccOk cfg i v (atNode (nameOf i) (evSend kind (nameOf j) (aeReqOf T prev pt ents lci))) v
      [.ready (nameOf i), .leader (nameOf i) T, .recd T lci] [.recd T lci]
      (fun σ => j ∈ σ.srvs ∧ σ.leader T = some i ∧ AEok σ T prev pt ents lci ∧ lci ≤ (σ.srv i).dur.1) := by
  intro S σ V hS hP hi hV htok hA
  subst hV
  obtain ⟨hj, hl, hae, hcd⟩ := hA
  have hrec : S.over T = true ∨ RecI S T lci := htok (.recd T lci) (by simp)
  have hwhy : S.over T = true ∨ RecOk S T lci ∨ ∃ T', T' ≤ T ∧ LedOk S σ i T' lci := by
    rcases hrec with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl (RecI.recOk h1))
  obtain ⟨S', hT, hS', hpost⟩ := h cfg S σ V i j kind T prev pt ents lci hS hP hi (htok (.ready (nameOf i)) (by simp)) hj hji hk
    (htok (.leader (nameOf i) T) (by simp)) hl hae hcd hwhy
  refine ⟨S', hT, by rw [HraftAnt.upd_self]; exact hS', ?_⟩
  intro t ht
  simp only [List.mem_singleton] at ht
  subst ht
  rcases hpost with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (RecOk.recI h1)

end HraftAnt
end EtcdGrove
end Perennial
