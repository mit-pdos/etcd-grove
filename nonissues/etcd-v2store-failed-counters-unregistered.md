---
upstream: none
checked: 2026-12-24
links: []
blocks-proof: no
---

# v2store: the failed-read and failed-write counters are never registered

`server/etcdserver/api/v2store/metrics.go` defines `readFailedCounter` (`etcd_debugging_store_reads_failed_total`) and
`writeFailedCounter` (`etcd_debugging_store_writes_failed_total`), and `reportReadFailure` and `reportWriteFailure`
increment them. Its `init` registers the package's five other metrics and not these two, so `/metrics` never shows them.

**Why not an issue:** no test, found by code reading (debugging metrics only; upstream not searched).

## Proof

no: the package's initializer is not in the model (`etc/omitted-inits.txt`), and no spec speaks of what a registry exports.

## Notes

A test that makes `v2store.New().Get` fail and gathers `prometheus.DefaultGatherer` would promote it to `issues/`; the fix is
two more `prometheus.MustRegister` calls.
