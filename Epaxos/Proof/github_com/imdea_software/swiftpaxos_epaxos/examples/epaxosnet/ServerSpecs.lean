/-
The server machines' resources: `serverRes γ W id`, what server machine `id` gets from the start
(`Start.lean`'s `ep_start`): `⌜W.SS = rpcSS γ⌝` (the rpc world's services; `ep_start` gives it once,
as a pure fact, for every machine) and, for the master (`id = 1`, `Master(d)`), `masterRes γ W`, for a
replica node (`id ∈ replicaNodes`, `Replica(d, id - 2)`), `replicaRes γ W id`. (Until 2026-12-01 also
the kit's `Server(id)`'s and `serve`'s specs; the entry points' are `Spec/.../epaxosnet/{Master,
Replica}.lean`.)
-/
module

public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.ServeDefs
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Start
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.master.Defs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net
open github_com.imdea_software.swiftpaxos_epaxos.netrpcw

namespace github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

open github_com.imdea_software.swiftpaxos_epaxos

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EpCfg]
variable [sem : go.Semantics]
variable [net.rpc.Assumptions] [π : NetProtoGS]
variable [examples.epaxosnet.Assumptions] [master.Assumptions] [epaxos.Assumptions]
variable [log.Assumptions] [net.http.Assumptions]

attribute [local instance] GooseGlobalGS.gooseInvGS

local notation "kpkg" => pkg_id.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

/-- Server machine `id`'s resources from the start (`ep_start`): the rpc world's services and the
master's (`id = 1`) or replica node `id`'s machine resources. -/
def serverRes [RpcHttpAddr GF] (γ : EpNames) (W : net.rpc.RpcWorld GF) (id : Nat) : IProp GF :=
  iprop(⌜W.SS = rpcSS γ⌝ ∗ if id = 1 then masterRes γ W else replicaRes γ W id)

end specs

end github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

end Perennial
