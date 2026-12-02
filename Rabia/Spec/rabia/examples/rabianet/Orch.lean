/- Lean-first (no Rocq counterpart).

`rabianet.Orch(d)`'s specs: on the well-formed deployment the proof is about (`RbCfg.cfgD`), from the
orchestrator's share of the start (`orchCore`) and remote's, it returns (porcupine accepted the
history: `remote.Check` panics otherwise); on a malformed deployment, from nothing, it returns at
once (`WellFormed`).
-/
module

public import Rabia.Proof.rabia.examples.rabianet.Specs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.rabia.examples.rabianet

open Iris Iris.BI Iris.ProgramLogic Iris.Std model Net rabia
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory
open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote

local notation "kpkg" => pkg_id.rabia.examples.rabianet

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : rabia.examples.rabianet.Assumptions]

attribute [local instance] GooseGlobalGS.gooseInvGS

section good
variable [RbCfg] [π : NetProtoGS] [ρ : RemoteGS]

/-- `Orch(d)` on the well-formed deployment `d` (`RbCfg.cfgD`): from the orchestrator's share
(`orchCore`), remote's protocols of the client machines' serve addresses, the map of inputs, the
pending library over the key-value map, and the serve addresses' call units (`K` operations of
`readTries` attempts each), it returns (porcupine accepts the history). -/
abbrev Orch.spec : Prop :=
  ∀ (γ : Names) (γp : PendNames) (v : rabia.examples.rabianet.Deployment),
  receiptBound GF ≤ 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ rabia_dist.deployRepr v RbCfg.cfgD ∗ orchCore γ ∗
      ([∗list] a ∈ RbCfg.cfgD.serveAddrs, remoteAddr (Gg := hG.goose_globalGS) (kvR γ) a) ∗
      mapCtx (Gg := hG.goose_globalGS) (I := KIn) ∗
      pendCtx (Gg := hG.goose_globalGS) (kvR γ) (kvS0 (GF := GF)) γp ∗
      pendLib (Gg := hG.goose_globalGS) (kvS0 (GF := GF)) γp (kvS0 (GF := GF)).M.init ∗
      [∗list] a ∈ RbCfg.cfgD.serveAddrs, budUnits (Gg := hG.goose_globalGS) a 24 }}
    (App (Val (@! rabia.examples.rabianet.Orch)) (Val #v))
  {{ RET #(); True }}

end good

/-- `Orch(d)` on a malformed deployment `D` (`¬ D.WF`): it returns at once. -/
abbrev Orch.specBad : Prop :=
  ∀ (v : rabia.examples.rabianet.Deployment) (D : rabia_dist.Deployment), ¬ D.WF →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ rabia_dist.deployRepr v D }}
    (App (Val (@! rabia.examples.rabianet.Orch)) (Val #v))
  {{ RET #(); True }}

end spec

end Perennial.rabia.examples.rabianet
