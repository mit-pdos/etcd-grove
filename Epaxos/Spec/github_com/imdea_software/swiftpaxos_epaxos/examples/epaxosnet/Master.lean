/- Lean-first (no Rocq counterpart).

`epaxosnet.Master(d)`'s specs: on the well-formed deployment the proof is about (`EpCfg.cfgD`), from
the machine's boot resources (net/rpc's fresh codec, the unclaimed `DefaultServeMux`, net/rpc's server
variables, the main thread's token, the bounds) and the master's share of the start (`serverRes γ W
1`), it runs SwiftPaxos's master (`master.New`, `Run`); it returns only on a registration, listen or
serve error. On a malformed deployment, from nothing, it returns at once (`WellFormed`).
-/
module

public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.ServerSpecs
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.DeployRepr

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
variable [sem : go.Semantics]
variable [net.rpc.Assumptions] [π : NetProtoGS]
variable [examples.epaxosnet.Assumptions] [master.Assumptions] [epaxos.Assumptions]
variable [log.Assumptions] [net.http.Assumptions]

attribute [local instance] GooseGlobalGS.gooseInvGS

local notation "kpkg" => pkg_id.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

/-- `Master(d)` on the well-formed deployment (`EpCfg.cfgD`). -/
abbrev Master.spec [EpCfg] [RpcHttpAddr GF] [RpcHttpHyp GF] : Prop :=
  ∀ (γ : EpNames) (W : net.rpc.RpcWorld GF) (v : examples.epaxosnet.Deployment),
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ epaxos_dist.deployRepr v EpCfg.cfgD ∗ codecFresh ∗
      muxOwner [] ∗ defaultSrvFresh ∗ threadTok ∗
      net.rpc.srvEnv ∗ dialEnv ∗ ⌜threadBound GF ≤ 2 ^ 31 ∧ receiptBound GF ≤ 2 ^ 64⌝ ∗
      serverRes γ W 1 }}
    (App (Val (@! examples.epaxosnet.Master)) (Val #v))
  {{ RET #(); True }}

/-- `Master(d)` on a malformed deployment `D` (`¬ D.WF`): it returns at once. -/
abbrev Master.specBad : Prop :=
  ∀ (v : examples.epaxosnet.Deployment) (D : epaxos_dist.Deployment), ¬ D.WF →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ epaxos_dist.deployRepr v D }}
    (App (Val (@! examples.epaxosnet.Master)) (Val #v))
  {{ RET #(); True }}

end specs

end github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

end Perennial
