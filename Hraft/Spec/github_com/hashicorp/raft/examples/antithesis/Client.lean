/-
Lean-first (no Rocq counterpart). #68 H2b: `antithesis.Client`'s spec (the traced deployment's client
machines' program: `WellFormed(d)`, then the kit's `hraftnet.Client(d.Kit, c)`).
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.ClientDeps
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.Defs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.Assumptions]
variable [π : Net.NetProtoGS] [ρ : github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS]

open github_com.hashicorp.raft.examples.hraftnet github_com.mit_pdos.etcd_grove.examples.lib.remote

/-- `Client(d, c)`, `d` the Go value of a well-formed traced deployment `D` whose kit is the start's
`K.D`, `c` one of its clients: the kit's client (`hraftnet.Client.spec`'s share), after `WellFormed`. -/
abbrev github_com.hashicorp.raft.examples.antithesis.Client.spec : Prop :=
  ∀ (K : HCluster GF) (dv : github_com.hashicorp.raft.examples.antithesis.Deployment) (D : hraft_ant.Deployment)
    (c N : Nat),
    D.cluster = K.D → hraft_ant.wellFormed D → c < K.D.nc → N < 2 ^ 22 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet ∗
        isPkgInit (PROP := IProp GF) pkg_id.sync ∗
        (∃ γm, sync.isMutex γm (globalAddr net.rpc.codecMu) (net.rpc.codecInv (GF := GF))) ∗ net.rpc.codecUnset ∗
        hraft_ant.deployRepr dv D ∗
        ⌜clusterAPI K⌝ ∗ drawInv K ∗ idInv K.g ∗ seqOwn K.g c 1 ∗
        ([∗list] a ∈ K.D.srvA, net.rpc.rpcAddr (Gg := hG.goose_globalGS) K.W a) ∗
        remoteAddr (Gg := hG.goose_globalGS) (regR K.g.st) (K.D.clients.getD c go!"") ∗
        ⌜ρ.bud (K.D.clients.getD c go!"") = some N ∧ receiptBound GF ≤ 2 ^ 64⌝ }}
      (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.Client)) (Val #dv)) (Val #(W64 (c : Int))))
    {{ RET #(); False }}

end spec

end Perennial
