/- Lean-first (no Rocq counterpart).

`SeedShared(cli)` (`export.go`; k8s-dist K9 §2.8, `SeededAt`'s cluster half): the two seeds `ns-1/pod-1` and
`ns-2/pod-2` put through `New`'s client of a cluster (`etcd_dist.kvClientAt`, auth off), each with its own update
of the put's step (`seedOp k`, a one-shot `Q k`: the caller's view of the shared cluster, where other writers
may take revisions between the seeds), each update given a time receipt `⧗ 1` (a step of the code pays
it: what an update that raises the shared KV's revision costs in its prefix invariant; ledger 2026-11-30, K12b-17). On success the two updates ran, at the states `σ1`, `σ2` the puts
followed, and the revisions they answered with, `r1 = σ1.rev + 1 < r2 = σ2.rev + 1` (checked by the code: a
revision not above the last fails), are the seeds' in the seeded store `SeededAt` makes (`seedSharedL r1 r2`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.SeedSharedDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Seed
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CompactCallsDist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI Net k8s client etcd_dist
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Seeded mstore)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- See the file header. -/
abbrev SeedShared.spec : Prop :=
  ∀ [NetProtoGS] (cl api : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView)
    (Q : GoString → KVState → IProp GF),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty → Γ.auth = false →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ kvClientAt cl api eps V Γ ∗
      [∗list] k ∈ [kA, kB], ⧗ 1 -∗ AU <{ ∃∃ (σ : KVState), etcdKV Γ.kv σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV Γ.kv (kvOpStep (seedOp k) σ) ∗ ⌜kvRoom σ⌝, COMM Q k σ }> }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.SeedShared)) (Val #cl))
  {{ (s : Seeded) (ok : Bool), RET (PairV #s #ok); levelTok 0 ∗ (⌜ok = false⌝ ∨ (⌜ok = true⌝ ∗
      ∃ (r1 r2 : w64) (σ1 σ2 : KVState), Q kA σ1 ∗ Q kB σ2 ∗
        ⌜uint.nat r1 = σ1.rev + 1 ∧ uint.nat r2 = σ2.rev + 1 ∧ 1 < uint.nat r1 ∧ uint.nat r1 < uint.nat r2 ∧
          uint.nat r2 < 2 ^ 63⌝ ∗
        storeOwn s.st0' (seedSharedL r1 r2).st ∗ ∃ hs : List mstore, s.h0' ↦* hs ∗
          [∗list] x;g ∈ hs;(seedSharedL r1 r2).hist, storeOwn x g)) }}

end spec

end k8s_etcd3
end EtcdGrove
end Perennial
