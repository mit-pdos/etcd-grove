/- Lean-first (no Rocq counterpart).

`server.MainDeploymentLogger(d, i, lg)` (`examples/etcd/dist/server`): member `i`'s machine of the deployment held
by the Go value `v`. If `d` is well formed (`deployment.WellFormed`), member `i`'s share of the cluster's start
applies and the machine runs member `i`'s configuration (`ConfigOf`) by `MainLogger` or, by a random choice at every boot, by etcd's own main
(`EtcdMain`; proposal, `p2-realmain`). Neither gets stuck;
otherwise it returns at once (`BootBad.lean` covers that case at `serverProg`).
-/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ExpiryCap

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Repr
public import Proof.go_etcd_io.etcd.server.v3.storage.WalAreaFresh
public import Proof.go_etcd_io.etcd.client.pkg.v3.verify.Env
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvGrpcStart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx
public import Spec.go_uber_org.zap.Defs
public import Proof.runtime.StartCell
public import Perennial.TrustedCode.crypto.fips140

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

/-- See the file header. -/
abbrev MainDeploymentLogger.spec : Prop :=
  ∀ [go_etcd_io.etcd.cache.v3.Assumptions] [π : NetProtoGS]
    [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    (v : deployment.Deployment) (d : Deployment) (i : Nat) (m : Member) (lg : Loc)
    (ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry) (lm : lease.Mode)
    (g : GoString → IProp GF) (σ0 : GMap GoString Bool),
  d.members[i]? = some m →
  -- the members are given their cluster (`--initial-cluster`), not a discovery service; the other case is not specified yet
  d.discovery = [] →
  crypto.fips140.GodebugFips140Off →
  -- the launch's `httpmuxgo121` GODEBUG setting not `1` (#85 S4, 7436961410; `NewPeerHandler_dist`'s mux)
  net.http.godebugHttpmuxgo121 ≠ go!"1" →
  -- `bootstrap`'s results as Go computes them (`BootCore`, `BootGoD`)
  BootCore ps ctxs boot → BootGoD d ps ctxs →
  -- the lease mode `lm` the start chose, with the running server's lease premise at it
  lease.runCfg (GF := GF) lm lm →
  srvLevels (GF := GF) →
  grpcRepliesFit → storage.diskOk →
  v3rpc.ServerMethodSets →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
      zapLoggerOk lg ∗ threadTok ∗ deploymentRepr (GF := GF) v d ∗
      -- the machine's start, not over: the program may run etcd's own main, which still writes package variables (proposal, 2026-12-25)
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ ownInitLb g σ0 ∗ memberAreasFresh (GF := GF) (memberDataDir m.name) ∗
      -- its share of the cluster's start, if the deployment is well formed
      (⌜d.WellFormed⌝ -∗ ∃ c : ClusterNames,
        authExpiryCap d.cfg.auth c.γk ∗ memberShareD (G := hG.goose_globalGS) c lm d ps ctxs boot i) }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeploymentLogger))
      (Val #v)) (Val #(W64 i))) (Val #lg))
  {{ RET #(); True }}

end spec

end server
end etcd_dist
end EtcdGrove
end Perennial

end
