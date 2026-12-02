/- Lean-first (no Rocq counterpart).

`epaxosnet.Orch(d)`'s specs: on the well-formed deployment the proof is about (`EpCfg.cfgD`), from
remote's protocols of the client machines' serve addresses (`clientAddrs`, `d.Clients`), the map of
inputs and the pending library's invariant over porcupine's model `epS0` of the store `epR γ`, and
the serve addresses' call units, it returns (porcupine accepted the history: `remote.Check` panics
otherwise). On a malformed deployment, from nothing, it returns at once (`WellFormed`). (Until
2026-12-01 the kit's `Orch()`, `KitSpecs.lean`.)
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

/-- `Orch(d)` on the well-formed deployment (`EpCfg.cfgD`). -/
abbrev Orch.spec [EpCfg] [RemoteGS] : Prop :=
  ∀ (γ : EpNames) (γp : PendNames) (v : examples.epaxosnet.Deployment), receiptBound GF ≤ 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ epaxos_dist.deployRepr v EpCfg.cfgD ∗
      ([∗list] a ∈ clientAddrs, remoteAddr (Gg := hG.goose_globalGS) (epR γ) a) ∗
      mapCtx (Gg := hG.goose_globalGS) (I := EIn) ∗
      pendCtx (Gg := hG.goose_globalGS) (epR γ) (epS0 (GF := GF)) γp ∗
      pendLib (Gg := hG.goose_globalGS) (epS0 (GF := GF)) γp (epS0 (GF := GF)).M.init ∗
      [∗list] a ∈ clientAddrs, budUnits (Gg := hG.goose_globalGS) a 6 }}
    (App (Val (@! github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Orch)) (Val #v))
  {{ RET #(); True }}

/-- `Orch(d)` on a malformed deployment `D` (`¬ D.WF`): it returns at once. -/
abbrev Orch.specBad : Prop :=
  ∀ (v : examples.epaxosnet.Deployment) (D : epaxos_dist.Deployment), ¬ D.WF →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ epaxos_dist.deployRepr v D }}
    (App (Val (@! github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Orch)) (Val #v))
  {{ RET #(); True }}

end specs

end github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet
end Perennial
