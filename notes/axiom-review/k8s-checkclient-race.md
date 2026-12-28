# `CheckClient` and its shared backoff (axiom review, 2026-12-28)

**Reviewed:** `storagefeature.defaultFeatureSupportChecker.CheckClient.implOk`
(`Proof/k8s_io/apiserver/pkg/storage/feature/ImplOk.lean`), an author's reading of the Go code with a Go test.

**Claim.** On the default checker, for a client `checkClientOk` accepts (its context, `Maintenance` and endpoint mutex
read-only; its dials use no proxy and no TLS), `CheckClient(ctx, c, feature)` returns. The claim is about an `opaque`
body. `checkClientOk` does not limit how many endpoints the client has.

**Verdict: Go's body does not meet it for a client of two or more endpoints.** `checkClient` makes one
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

**Fix, pending approval.** Make the `DelayFunc` inside the goroutine: a local commit on the Kubernetes fork's
`goose-lean-fmt1`. Under `-race`, the three-endpoint test fails before it, and the whole `pkg/storage/feature` package
passes after it. The fix removes this race; it does not prove the axiom, whose body also polls `Status` over gRPC.
