# `CheckClient` and its shared backoff (axiom review, 2026-12-28)

**Reviewed:** `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk`
(`Proof/k8s_io/apiserver/pkg/storage/feature/ImplOk.lean`), an author's reading of the Go code with a Go test.

**Claim.** On the default checker, for a client `checkClientOk` accepts (its context, `Maintenance` and endpoint mutex
read-only; its dials use no proxy and no TLS), `CheckClient(ctx, c, feature)` returns. The claim is about an `opaque`
body. `checkClientOk` does not limit how many endpoints the client has.

**Verdict: true of the code we pin, as far as this race goes, since the pin moved to `8d8e32e17ee4` (2026-12-28).** There each
endpoint's goroutine makes its own `DelayFunc`. The rest of this note is about the code pinned before, `ef23adaea1b3`, and
upstream's: *Go's body does not meet the claim for a client of two or more endpoints.* `checkClient` makes one
`wait.Backoff{...}.DelayFunc()` and starts one goroutine per endpoint, all calling it. Its closure writes `duration` and
`steps` without a lock (`wait/backoff.go:78-82`), so two endpoints that both fail their first `Status` race, and a racing
access is undefined behavior in GooseLang. The axiom is not inconsistent, since its body is opaque; for such a client it
assumes the race away. With one endpoint there is no race. In Go no crash is expected: the endpoints use up each other's
delays. Test, output and upstream state: `issues/k8s-featurechecker-shared-backoff-race.md`.

**Which theorems it reaches.** `etcd3.New` calls `CheckClient` unconditionally (`store.go:243`), so what matters is how
many endpoints its client has.

| theorem | more than one endpoint? | from |
|---|---|---|
| `k8s_robust`, `k8s_robust_nocrash` | yes, with 2 or more members | `d.Cluster.Members` (`WellFormed` allows 1 to 1000), through `Cluster.Endpoints()` and `newKubeClient` in `StoreNode` |
| `k8s_robust_single_process` | yes, with `k1` of 2 or more | `k1`, one bridge address per member in `startCluster` |
| `k8s_authz_robust` | no | its program has no etcd client |

The linked results below those (each program's `Main`), and the Kubernetes results that reach no top-level theorem:

| result | endpoints of its clients | calls `CheckClient`? |
|---|---|---|
| `k8setcd3_MainCluster`, `k8setcd3_MainPartition` | `k`, a bridge per member (`etcd3/k8setcd3.go`, `startCluster`) | yes: affected for `k` of 2 or more |
| `k8s_all_Main`, `k8s_all_MainChecked` | `k1` for the store, `k2` for the compactor | the store's: affected for `k1` of 2 or more |
| `k8setcd3_Main` | one | yes, with one goroutine: not affected |
| `k8s_compactor_Main` | one | no: the compactor's clients are plain `clientv3` clients, no `etcd3.New` |
| `k8s_compactor_MainPartition`, and the compactor workload of `k8s_robust` | `k` (or `d.Cluster.Members`) | no, for the same reason |
| `etcd3`'s and `client/v3/kubernetes`'s linked results | the caller's client, any number | `etcd3.New` does: affected through its callers above |
| `k8s_authz_Main`, `k8s_authz_safe` | none; the other fork branch, `goose-lean-authz-fmt2` (`5b30dab1b141`), has the shared backoff too, but nothing `examples/k8s/authz` builds imports `storage/feature` (`go list -deps`), so it needs no fix | no |
| the DaemonSet API model (`daemonset/apimodel`) | none | no |

So no other theorem was affected: only a store made by `etcd3.New` over several endpoints is.

**Fix** (approved by Frans, #102 8163153741; https://github.com/upamanyus/kubernetes/pull/1, nothing sent upstream). The `DelayFunc` is
made inside the goroutine. Under `-race`, the three-endpoint test fails before it, and passes at `8d8e32e17ee4`. The fix removes this race; it does not prove the axiom, whose body also polls `Status` over gRPC.
