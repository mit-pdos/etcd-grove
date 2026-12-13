---
upstream: none
checked: 2026-12-06
links: []
blocks-proof: no
---

# etcdserver (lease-timing fork): a `LeasePromoteExtension` of 1 or 2 ns panics `leasePrimaryLoop`

With `ServerConfig.LeasePromoteExtension` set to 1ns or 2ns, `Start` attaches `leasePrimaryLoop`, whose
`time.NewTicker(s.Cfg.LeaseLocalAckWindow() / 2)` panics ("non-positive interval for NewTicker"): the
window `δ = ⌊D·900000/1100000⌋` is 0 or 1ns there, and `δ/2` is 0.

**Why not an issue:** found by code reading while specifying the fork's lease-primary functions (lease
timing S5 stage B, #90, 2026-12-06), with no test; the code is this repository's fork (etcd `102a12b5d8`,
`server/etcdserver/lease_primary.go`, `server/config/config.go`), not upstream etcd. The field is new
(the fork's), only the integration tests set it (`tests/framework/integration/cluster.go`: an election
timeout, far above 2ns), and a slack of nanoseconds is absurd for a lessor handover. Every value `≤ 0`
(the default, one second) or `≥ 3ns` is safe.

## Proof

No: the configurations the proof covers exclude it. `NewServer.spec`'s `bootCfgOk cfg` asks
`config.leaseExtOk cfg.LeasePromoteExtension'` (`Proof/go_etcd_io/etcd/server/v3/config/LeaseWindow.lean`),
which `srvLeaseClaimInv` carries to `leasePrimaryLoop`'s ticker (`config.leaseDelta_half_pos`).

## Notes

A fix: clamp the period (`max(δ/2, 1)`), or validate `LeasePromoteExtension` in `ServerConfig`'s checks.
