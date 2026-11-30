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

open HraftSim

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

end HraftAnt
end EtcdGrove
end Perennial
