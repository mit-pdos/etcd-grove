/- Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `hraftnet.RemoteCheck`'s spec (`export.go`: the exported
wrapper of `remoteCheck`, for the traced deployment `examples/antithesis`): `remoteCheck`'s. -/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.OrchDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]
variable [π : NetProtoGS] [rsem : github_com.hashicorp.raft.Assumptions]
variable [ρ : github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS]

open github_com.hashicorp.raft.examples.hraftnet

open github_com.mit_pdos.etcd_grove.examples.lib.remote

/-- `RemoteCheck(d, ops)`, `1 ≤ ops ≤ 2 ^ 20`: remote's `Check` of the operations of the deployment
`D`'s clients (1 to 8 of them), `ops` each (inputs from `newGen(len(d.Clients))`), against the list of appends' porcupine model (`Model()`, `regS`) of the far side's store
`regR g`; it returns (porcupine accepts the history). -/
abbrev github_com.hashicorp.raft.examples.hraftnet.RemoteCheck.spec : Prop :=
  ∀ (g : GName) (γp : PendNames) (dv : github_com.hashicorp.raft.examples.hraftnet.Deployment)
    (D : hraft_dist.Deployment) (ops : w64), 1 ≤ uint.Z ops → uint.Z ops ≤ 2 ^ 20 →
    1 ≤ D.nc → D.nc ≤ hraft_dist.maxClients → receiptBound GF ≤ 2 ^ 63 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet ∗
        hraft_dist.deployRepr dv D ∗
        ([∗list] a ∈ D.clients, remoteAddr (Gg := hG.goose_globalGS) (regR g) a) ∗
        mapCtx (Gg := hG.goose_globalGS) (I := HIn) ∗
        pendCtx (Gg := hG.goose_globalGS) (regR g) (regS (GF := GF)) γp ∗
        pendLib (Gg := hG.goose_globalGS) (regS (GF := GF)) γp (regS (GF := GF)).M.init ∗
        [∗list] a ∈ D.clients, budUnits (Gg := hG.goose_globalGS) a orchBud }}
      (App (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.RemoteCheck)) (Val #dv)) (Val #ops))
    {{ RET #(); True }}

end spec

end Perennial
