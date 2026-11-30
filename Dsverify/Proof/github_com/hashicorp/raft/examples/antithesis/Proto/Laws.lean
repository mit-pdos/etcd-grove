/-
Lean-first (no Rocq counterpart).

# #68 H2: the refinement's laws, bundled (helper se, 2026-11-30)

`simLaws`: the bundle `SimLaws` (`Proto/Defs.lean`) the report protocol takes, from the laws proved in
`Sim/` (each field names its theorem). Defs tier (pure).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Proto.Defs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Laws

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open HraftSim

/-- **The refinement's laws hold**, but the tokens' stability (`tok_stable.law`, taken as a hypothesis:
not proved yet, `notes/hraft-antithesis-h2-refinement.md` §8). -/
theorem simLaws (hT : tok_stable.law) : SimLaws where
  tokStable := hT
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

end HraftAnt
end EtcdGrove
end Perennial
