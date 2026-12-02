/- Lean-first (no Rocq counterpart).

`craqnet.Orch(d)`'s spec: on the well-formed deployment of the run (`DeployCfg`), the orchestrator
chooses and sends the configuration, then checks the clients' operations (porcupine accepts the
history); on a malformed one it returns at once (`specBad`).
-/
module

public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.KitSpecs
public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.DeployRepr
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.Check

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net

namespace github_com.despreston.go_craq.examples.craqnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.despreston.go_craq

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.despreston.go_craq.examples.craqnet.Assumptions]
variable [store.Assumptions] [store.kv.Assumptions] [transport.Assumptions]
variable [transport.netrpc.Assumptions] [node.Assumptions] [coordinator.Assumptions]
variable [net.rpc.Assumptions] [π : NetProtoGS]

local notation "kpkg" => pkg_id.github_com.despreston.go_craq.examples.craqnet

/-- `Orch(d)` on the run's deployment: it returns (porcupine accepts the history). -/
abbrev Orch.spec [RemoteGS] [craq_dist.DeployCfg] : Prop :=
  ∀ (γ : CraqNames) (γp : PendNames) (v : Deployment), receiptBound GF ≤ 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ craq_dist.deployRepr v craq_dist.DeployCfg.cfgD ∗
      ([∗list] a ∈ craq_dist.DeployCfg.cfgD.serveAddrs, remoteAddr (Gg := hG.goose_globalGS) (kvR γ) a) ∗
      mapCtx (Gg := hG.goose_globalGS) (I := KIn) ∗
      pendCtx (Gg := hG.goose_globalGS) (kvR γ) (kvS0 (GF := GF)) γp ∗
      pendLib (Gg := hG.goose_globalGS) (kvS0 (GF := GF)) γp (kvS0 (GF := GF)).M.init ∗
      ([∗list] a ∈ craq_dist.DeployCfg.cfgD.cfgAddrs, addrProto (Gg := hG.goose_globalGS) a confProto confProto) ∗
      [∗list] a ∈ craq_dist.DeployCfg.cfgD.serveAddrs, budUnits (Gg := hG.goose_globalGS) a 18 }}
    (App (Val (@! github_com.despreston.go_craq.examples.craqnet.Orch)) (Val #v))
  {{ RET #(); True }}

/-- `Orch(d)` on a malformed deployment: it returns at once. -/
abbrev Orch.specBad : Prop :=
  ∀ (v : Deployment) (D : craq_dist.Deployment), ¬ D.WF →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ craq_dist.deployRepr v D }}
    (App (Val (@! github_com.despreston.go_craq.examples.craqnet.Orch)) (Val #v))
  {{ RET #(); True }}

end spec

end github_com.despreston.go_craq.examples.craqnet
end Perennial
