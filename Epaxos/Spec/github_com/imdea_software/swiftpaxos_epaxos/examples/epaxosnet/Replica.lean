/- Lean-first (no Rocq counterpart).

`epaxosnet.Replica(d, i)`'s specs: on the well-formed deployment the proof is about (`EpCfg.cfgD`),
for replica `i < N` (replica node `i + 2`), from the machine's boot resources and its share of the
start (`serverRes γ W (i + 2)`), it registers with the master, makes its EPaxos replica and serves its
net/rpc methods over HTTP; it returns only if `rpc.Register` or `net.Listen` fails (`http.Serve`
returns only on a listener error). On a malformed deployment or an index that is no replica's, from
nothing, it returns at once.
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

/-- `Replica(d, i)` on the well-formed deployment (`EpCfg.cfgD`), `i` a replica's index. -/
abbrev Replica.spec [EpCfg] [RpcHttpAddr GF] [RpcHttpHyp GF] : Prop :=
  ∀ (γ : EpNames) (W : net.rpc.RpcWorld GF) (i : Nat) (v : examples.epaxosnet.Deployment), i < model.nR →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ epaxos_dist.deployRepr v EpCfg.cfgD ∗ codecFresh ∗
      muxOwner [] ∗ defaultSrvFresh ∗ threadTok ∗
      net.rpc.srvEnv ∗ dialEnv ∗ ⌜threadBound GF ≤ 2 ^ 31 ∧ receiptBound GF ≤ 2 ^ 64⌝ ∗
      serverRes γ W (i + 2) }}
    (App (App (Val (@! examples.epaxosnet.Replica)) (Val #v)) (Val #(W64 (i : Int))))
  {{ RET #(); True }}

/-- `Replica(d, i)` on a malformed deployment `D` or an index that is no replica's: it returns at
once. -/
abbrev Replica.specBad : Prop :=
  ∀ (v : examples.epaxosnet.Deployment) (D : epaxos_dist.Deployment) (i : w64),
  ¬ D.WF ∨ D.nr ≤ uint.nat i →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ epaxos_dist.deployRepr v D }}
    (App (App (Val (@! examples.epaxosnet.Replica)) (Val #v)) (Val #i))
  {{ RET #(); True }}

end specs

end github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

end Perennial
