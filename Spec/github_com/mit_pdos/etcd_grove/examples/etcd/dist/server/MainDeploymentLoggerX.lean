/- Lean-first (no Rocq counterpart).

`MainDeploymentLogger.specX`: `MainDeploymentLogger.spec` (`MainDeploymentLogger.lean`) at a no-expiry condition `NX` and a
lessor cap `cap` (#90 D1 (a) P3b C2k): the auth row's and the lease premise's `lease.leasesNoExpiry` become `NX`,
with `NX → lease.noExpiryCondE cap`, and the share `memberShareD … i cap`. `MainDeploymentLogger.spec` is its instance at
`NX := lease.leasesNoExpiry`, `cap := false`. Its own file because `lease.noExpiryCondE`'s module imports
`NewServer`'s spec.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeploymentLogger
public import Proof.go_etcd_io.etcd.server.v3.lease.NoExpiryCond

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [ExtSemantics clockExt]

/-- `MainDeploymentLogger.spec` at `NX` and `cap` (see the file header). -/
abbrev MainDeploymentLogger.specX : Prop :=
  ∀ {NX : Prop} {cap : Bool} [go_etcd_io.etcd.cache.v3.Assumptions] [π : NetProtoGS]
    [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    (v : deployment.Deployment) (d : Deployment) (i : Nat) (m : Member) (lg : Loc)
    (ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry) (lm : lease.Mode),
  d.members[i]? = some m →
  -- the scope (option (a), `notes/specs-only/ledger.md` 2026-11-26): with auth on, in the revocable lease mode no
  -- lease expires (`NewServer_dist`'s `lease.bootCfg` auth row)
  (d.cfg.auth = true → lm = .revocable → NX) →
  -- the lessor's no-expiry condition at the start's cap
  (NX → lease.noExpiryCondE cap) →
  crypto.fips140.GodebugFips140Off →
  -- the launch's `httpmuxgo121` GODEBUG setting not `1` (#85 S4, 7436961410; `NewPeerHandler_dist`'s mux)
  net.http.godebugHttpmuxgo121 ≠ go!"1" →
  -- `bootstrap`'s results as Go computes them (`BootCore`, `BootGoD`)
  BootCore ps ctxs boot → BootGoD d ps ctxs →
  -- the lease mode `lm` the start chose, with the running server's lease premise at it
  lease.runCfg (GF := GF) lm lm NX →
  srvLevels (GF := GF) →
  apply.backendUnderQuota → grpcRepliesFit → storage.diskOk →
  v3rpc.ServerMethodSets →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
      zapLoggerOk lg ∗ threadTok ∗ deploymentRepr (GF := GF) v d ∗
      -- the machine's start
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ memberAreasFresh (GF := GF) (memberDataDir m.name) ∗
      -- its share of the cluster's start, if the deployment is well formed
      (⌜d.WellFormed⌝ -∗ ∃ c : ClusterNames,
        memberShareD (G := hG.goose_globalGS) c lm d ps ctxs boot i cap) }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeploymentLogger))
      (Val #v)) (Val #(W64 i))) (Val #lg))
  {{ RET #(); True }}

end spec

end server
end etcd_dist
end EtcdGrove
end Perennial

end
