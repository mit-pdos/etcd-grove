/-
`hraftnet.client`'s spec (the hraft kit's client machines, in a well-formed deployment, notes/dsv-hraft.md, S5f).
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.ClientDeps
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]
variable [π : Net.NetProtoGS] [ρ : github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS]

open github_com.hashicorp.raft.examples.hraftnet github_com.mit_pdos.etcd_grove.examples.lib.remote

/-- `client(d, c)`, `c` a client of the deployment `D` the Go value `d` holds: client machine `c`'s
program (it never returns). Its share of the start: net/rpc's codec unregistered, the world's services
and the servers' addresses, the draw's invariant, the ids' invariant and client `c`'s counter at 1, its
address serving the far side's store `regR`, whose budget `N` keeps the operations' counts below
`2 ^ 22` (so that their ids, and with them the list's length, are bounded: `KitQ.lean`). -/
abbrev github_com.hashicorp.raft.examples.hraftnet.client.spec : Prop :=
  ∀ (K : HCluster GF) (dv : github_com.hashicorp.raft.examples.hraftnet.Deployment) (c N : Nat),
    c < K.D.nc → N < 2 ^ 22 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet ∗
        isPkgInit (PROP := IProp GF) pkg_id.sync ∗
        (∃ γm, sync.isMutex γm (globalAddr net.rpc.codecMu) (net.rpc.codecInv (GF := GF))) ∗ net.rpc.codecUnset ∗
        hraft_dist.deployRepr dv K.D ∗
        ⌜clusterAPI K⌝ ∗ drawInv K ∗ idInv K.g ∗ seqOwn K.g c 1 ∗
        ([∗list] a ∈ K.D.srvA, net.rpc.rpcAddr (Gg := hG.goose_globalGS) K.W a) ∗
        remoteAddr (Gg := hG.goose_globalGS) (regR K.g.st) (K.D.clients.getD c go!"") ∗
        ⌜ρ.bud (K.D.clients.getD c go!"") = some N ∧ receiptBound GF ≤ 2 ^ 64⌝ }}
      (App (App (Val (@! client)) (Val #dv)) (Val #(W64 (c : Int))))
    {{ RET #(); False }}

end spec

end Perennial
