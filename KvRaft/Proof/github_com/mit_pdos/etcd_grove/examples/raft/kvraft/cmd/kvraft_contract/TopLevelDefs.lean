/-
# `raft/kvraft/cmd/kvraft-contract`: the definitions its top-level statement is written in (2026-11-29, #64 M5)

kvraft in contract mode (`kvraft.RunNodeContract`, `examples/raft/kvraft/nodecontract.go`): the program its
top-level theorem is about, here so that the statement
(`KvRaft/Spec/.../kvraft/cmd/kvraft_contract/TopLevelRobustness.lean`) imports no proof. Everything else it
names is kvraft's audited vocabulary (`kvraft.ClusterConfig`, `kvcheckProgram`, `fsOf`, kvraft's
`TopLevelDefs.lean`), reused unchanged: the extensions are kvraft's.

* `kvraftContractReplicaProgram cl addrs dir id`: replica `id`'s process, kvraft's package initialization,
  then `RunNodeContract` (as `kvraftReplicaProgram`, with `RunNodeContract` for `RunNode`).
-/
module

public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.TopLevelDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft_contract

open NetFs kvraft

section programs
attribute [local instance] kvraftExts
variable [go_gctx : GoGlobalContext]

/-- Replica `id`'s process in contract mode: kvraft's package initialization, then `RunNodeContract`;
`addrs` the replicas' addresses joined by commas (replica `i` at the `i`-th), `dir` the directory of its
durable state. -/
def kvraftContractReplicaProgram [GoSemanticsFunctions] (cl : ClusterConfig) (addrs dir : GoString)
    (id : w64) : Expr :=
  github_com.mit_pdos.etcd_grove.examples.raft.kvraft.initialize' #() ;;
  (@! github_com.mit_pdos.etcd_grove.examples.raft.kvraft.RunNodeContract) #id #addrs #dir #cl.voters
    #cl.preVote #cl.checkQuorum #cl.stepDownOnRemoval #cl.maxSizePerMsg
    #cl.maxCommittedSizePerReady #cl.maxInflightMsgs

end programs

end kvraft_contract
end EtcdGrove
end Perennial
