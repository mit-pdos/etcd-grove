/- Lean-first (no Rocq counterpart).

`swiftnet.Orch(d)`'s specs: on the well-formed deployment the proof is about (`SwCfg.cfgD`), from the
orchestrator's share of the start, it returns (porcupine accepted the history: `remote.Check`
panics otherwise); on a malformed deployment, from nothing, it returns at once (`WellFormed`).
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.ClientNodeDefs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net Dsv
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.imdea_software.swiftpaxos.examples.swiftnet (KIn swS0)

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256 netShaExts_hasClock

local notation "swiftnetPkg" => pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet

section spec
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF]
variable [net.Assumptions] [net.rpc.Assumptions] [log.Assumptions]
  [net.http.Assumptions] [client.Assumptions] [examples.swiftnet.Assumptions]
variable [RpcHttpAddr netDistGF] [H : RpcHttpHyp netDistGF]

section good
variable [SwCfg] [ρ : RemoteGS]

open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory in
/-- `Orch(d)` on the well-formed deployment `d` holds (`SwCfg.cfgD`): from the configuration's
writer token, the run's facts (`common`), remote's protocols of the client machines' serve
addresses, the map of inputs and the pending library over porcupine's model `swS0` of the store
`swRK γk`, and the serve addresses' call units; it returns (porcupine accepts the history). -/
abbrev examples.swiftnet.Orch.spec : Prop :=
  ∀ (γ : SwiftNames netDistGF) (γk : GName) (γp : PendNames) (v : examples.swiftnet.Deployment),
  receiptBound netDistGF ≤ 2 ^ 63 →
  {{ isPkgInit (PROP := IProp netDistGF) swiftnetPkg ∗ swiftpaxos_dist.deployRepr v SwCfg.cfgD ∗
      conf.writer γ ∗ common γ ∗
      ([∗list] a ∈ clientAddrs,
        remoteAddr (Gg := hG.goose_globalGS) (cnode.swRK (G := hG.goose_globalGS) γk) a) ∗
      mapCtx (Gg := hG.goose_globalGS) (I := KIn) ∗
      pendCtx (Gg := hG.goose_globalGS) (cnode.swRK (G := hG.goose_globalGS) γk)
        (swS0 (GF := netDistGF)) γp ∗
      pendLib (Gg := hG.goose_globalGS) (swS0 (GF := netDistGF)) γp (swS0 (GF := netDistGF)).M.init ∗
      [∗list] a ∈ clientAddrs, budUnits (Gg := hG.goose_globalGS) a 24 }}
    (App (Val (@! examples.swiftnet.Orch)) (Val #v))
  {{ RET #(); True }}

end good

/-- `Orch(d)` on a malformed deployment `D` (`¬ D.WF`): it returns at once. -/
abbrev examples.swiftnet.Orch.specBad : Prop :=
  ∀ (v : examples.swiftnet.Deployment) (D : swiftpaxos_dist.Deployment), ¬ D.WF →
  {{ isPkgInit (PROP := IProp netDistGF) swiftnetPkg ∗ swiftpaxos_dist.deployRepr v D }}
    (App (Val (@! examples.swiftnet.Orch)) (Val #v))
  {{ RET #(); True }}

end spec

end Perennial.github_com.imdea_software.swiftpaxos
