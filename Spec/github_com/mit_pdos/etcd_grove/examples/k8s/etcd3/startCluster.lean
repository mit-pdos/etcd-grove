/-
`startCluster(k, lg)` (`examples/k8s/etcd3/k8setcd3.go`; stage A of `notes/k8s-7f6-scope.md`):
txnlinfaultsN's `startCluster` with one kubernetes client of the bridges in place of `k` etcd
clients. The `k` members started (`etcdstart.Members`, `etcdstart.StartMembers` at cluster3's
snapshot settings), then each member's gRPC server on its client address (`etcdstart.Serve`, with a
`holdToken` goroutine whose thread token the member's serving takes) and a bridge to it
(`cluster3.StartBridge`), then `kubernetes.New` over the `k` bridges (`etcdstart`'s dial and
keepalive timeouts, the default retries). Lean-first (no Rocq counterpart).

**The triple:** from the package's `isPkgInit`, the logger a zap logger, the members' start bundles
(each its WAL directory fresh, its peer and client addresses free, the peer's HTTP protocol
unregistered), the bridges' addresses free and the thread token,
`startCluster(k, lg)` returns the members, the bridges, the client and
`ok`: `false` (a step failed, nothing else promised), or `true` with the thread token and the cluster
up (`k8s_etcd3N.clusterUp`).

**The pure premises:** txnlinfaultsN's `startCluster`'s (the member count, the cluster's boot facts, `etcdstart.ClusterBoot`, the
budgets), `fips140` off (`bootstrap`'s) and v3rpc's method sets (`etcdstart.Serve`'s). The bounds the adequacy theorem fixes
(`threadBound`, `receiptBound`) are instance binders (`ThreadBoundLe`, `ReceiptBoundLe`), the form
`notes/bounds-plan.md` prefers, as `MainCluster.spec`'s.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.StartRes
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.ClusterN

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver k8s_etcd3N

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- See the file header. -/
abbrev startCluster.spec : Prop :=
  ∀ (k N : Nat) (boot : List LogEntry)
    (lg : Loc)
    [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)] [ReceiptBoundLe GF (N + 1)],
  1 ≤ k → k ≤ 1000 →
  etcdstart.ClusterBoot (k8s_etcd3N.members k) k8s_etcd3N.token boot →
  -- (#34, 2026-12-28) `fips140`'s GODEBUG setting off: `bootstrap`'s SHA-1 member ids
  crypto.fips140.GodebugFips140Off →
  srvLevels (GF := GF) →
  N + 7 + bootWB ≤ backend.wbInit →
  apply.backendUnderQuota → grpcRepliesFit → storage.diskOk →
  -- (#85) the run's `httpmuxgo121` GODEBUG setting not `"1"` (`http.mux_handlerOk_spec`'s hypothesis)
  net.http.godebugHttpmuxgo121 ≠ go!"1" →
  v3rpc.ServerMethodSets →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 ∗
      zapLoggerOk lg ∗
      ([∗list] m ∈ startOf (members k), etcdstart.memberStartRes (GF := GF) m.1 ⟨some m.2.1, m.2.2⟩) ∗
      ([∗list] b ∈ bridges k, netAddrFree (GF := GF) b) ∗
      threadTok }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.startCluster))
      (Val #(W64 k))) (Val #lg))
  {{ (srvs brs : GoSlice) (kc : Loc) (ok : Bool), RET (PairV (PairV (PairV #srvs #brs) #kc) #ok);
      ⌜ok = false⌝ ∨
      (⌜ok = true⌝ ∗ threadTok ∗ clusterUp k (LogEntry.toEntries boot 0) srvs brs kc) }}

end spec

end k8s_etcd3
end EtcdGrove
end Perennial
