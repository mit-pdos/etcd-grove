/- Lean-first (no Rocq counterpart).

`epaxosnet.Client(d, c)`'s specs: on the well-formed deployment the proof is about (`EpCfg.cfgD`),
client machine `c < len(d.Clients)`, from the replicas' shared facts its `Op` needs (`clientInvs γ`),
remote's protocol of its serve address (`remoteAddr (epR γ)`) and remote's map of inputs
(`mapCtx`), it never returns (remote's `ServeClient`). On a malformed deployment or an index that is
no client's, from nothing, it returns at once. (Until 2026-12-01 the kit's `Client(c)`,
`KitSpecs.lean`.)
-/
module

public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Kit
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.DeployRepr

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

namespace github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

open EtcdGrove EtcdGrove.linkv github_com.mit_pdos.etcd_grove.examples.lib.remote
  github_com.imdea_software.swiftpaxos_epaxos github_com.imdea_software.swiftpaxos_epaxos.kvs

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Assumptions]
variable [π : NetProtoGS]

local notation "kpkg" => pkg_id.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

/-- `Client(d, c)` on the well-formed deployment (`EpCfg.cfgD`), `c` a client's index. -/
abbrev Client.spec [EpCfg] [RemoteGS] : Prop :=
  ∀ (γ : EpNames) (c : Nat) (v : examples.epaxosnet.Deployment), c < EpCfg.cfgD.nc →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ epaxos_dist.deployRepr v EpCfg.cfgD ∗ clientInvs γ ∗
      remoteAddr (Gg := hG.goose_globalGS) (epR γ) (clientAddrs.getD c []) ∗
      mapCtx (Gg := hG.goose_globalGS) (I := EIn) }}
    (App (App (Val (@! github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Client)) (Val #v))
      (Val #(W64 (c : Int))))
  {{ RET #(); False }}

/-- `Client(d, c)` on a malformed deployment `D` or an index that is no client's: it returns at
once. -/
abbrev Client.specBad : Prop :=
  ∀ (v : examples.epaxosnet.Deployment) (D : epaxos_dist.Deployment) (c : w64),
  ¬ D.WF ∨ D.nc ≤ uint.nat c →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ epaxos_dist.deployRepr v D }}
    (App (App (Val (@! github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Client)) (Val #v))
      (Val #c))
  {{ RET #(); True }}

end specs

end github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet
end Perennial
