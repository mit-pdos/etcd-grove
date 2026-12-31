---
upstream: none
checked: 2026-12-28
links: []
blocks-proof: no
---

# apiserver: the etcd feature check's per-endpoint goroutines race on one shared backoff

When an API server's etcd client has several endpoints, `CheckClient` starts one goroutine per
endpoint to ask for the endpoint's version, and all of them use the same backoff. Each retry writes
the backoff's state without a lock, so two endpoints that do not answer at once are a data race, and
the endpoints use up each other's delays.

**Expected:** each endpoint should be retried with its own backoff, "start with 10 ms, multiply by 2
each step, until 15 s", as the comment in
[`checkClient`](https://github.com/kubernetes/kubernetes/blob/61b3841fb8dc311affbbc448a5a98760ee44a363/staging/src/k8s.io/apiserver/pkg/storage/feature/feature_support_checker.go)
says.

**Impact:** an API server configured with two or more etcd endpoints (`--etcd-servers` with several
URLs), when at least two of them fail their first `Status` call, such as at a start before etcd is
up. The shared fields are two machine words, so no crash is expected: the retries of an endpoint
reach the 15 s delay after fewer attempts than intended, which delays `RequestWatchProgress`
support being detected. Programs tested with the race detector fail.

**Reproduction:** `TestThreeEndpoints` in
[`issues/k8s-featurechecker-shared-backoff-race/race_test.go`](k8s-featurechecker-shared-backoff-race/race_test.go),
copied into a new directory `zzrace` of a writable copy of
`k8s.io/apiserver@v0.0.0-20261021221356-9c4ec15b8038`, go1.27.0 linux/amd64 (2026-12-28;
`TestOneEndpoint`, the same with one endpoint, passes):

```
$ go test -race -count=1 -v ./zzrace
WARNING: DATA RACE
Read at 0x00c0000187b0 by goroutine 68:
  k8s.io/apimachinery/pkg/util/wait.Backoff.DelayFunc.func1()
      k8s.io/apimachinery@v0.0.0-20261021173754-0b7d352f711c/pkg/util/wait/backoff.go:80 +0x56
...
--- FAIL: TestThreeEndpoints (3.10s)
```

**Cause:** `checkClient` calls `wait.Backoff{...}.DelayFunc()` once, before its loop over
`c.Endpoints()`, and every goroutine runs `delayFunc.Until(ctx, ...)`. `Backoff.DelayFunc` returns a
closure that assigns its captured `duration` and `steps` on each call, with no synchronization
(`wait/backoff.go:78-82`). Upstream master at `61b3841fb8dc` (2026-12-28) still has the call before
the loop.

## Proof

no longer: the pinned fork has the fix (below) since 2026-12-28. Before it, a racing access was undefined behavior in
GooseLang, which the Kubernetes top-level theorems exclude for every thread. `k8s_robust` and `k8s_robust_nocrash` cover it: each store machine connects to the client address of every
member (`dist.Deployment`'s `Cluster.Members`, through `Endpoints()` and `newKubeClient`), and `etcd3.New` always calls
`CheckClient`. So does `k8s_robust_single_process` when its `k1` is at least 2. The proofs hide it behind the axiom
`defaultFeatureSupportChecker.CheckClient.implOk` (`Proof/k8s_io/apiserver/pkg/storage/feature/ImplOk.lean`: the call
returns), which the real body did not meet for such a client. Every theorem it reached:
`notes/axiom-review/k8s-checkclient-race.md`.

## Fix

Create the `delayFunc` inside the goroutine, so that each endpoint has its own. Fixed in our fork, not upstream:
https://github.com/upamanyus/kubernetes/pull/1 (`8d8e32e17ee4`, on
`goose-lean-fmt1`), which `examples/k8s`'s Go modules pin, with the test. Under `-race` (go1.27.3) `TestCheckClientThreeEndpoints` fails before it and passes at `8d8e32e17ee4`.
