---
upstream: none
checked: 2026-12-07
links:
blocks-proof: yes
---

# etcdserver: a lease granted without an ID can get the ID of an earlier, revoked lease after a member restart

`LeaseGrant` with ID 0 picks the lease ID itself, from the member's request-id generator:
`r.ID = int64(s.reqIDGen.Next() & ((1<<63)-1))` (`server/etcdserver/v3_server.go:435-440`). The
generator is `idutil.NewGenerator(uint16(nodeID), time.Now())` (`server/etcdserver/server.go:328`),
made again at every start of the member: its prefix is the member ID's 16 low bits, shifted to bits
48-63, and its counter is seeded from the wall clock (the milliseconds' 40 low bits, shifted by 8), then
incremented by every `Next` (`pkg/idutil/id.go`). So the IDs it generates are unique only under the
assumptions `pkg/idutil/id.go`'s doc comment states: the timestamp "is different when the machine is
restart after 1 ms and before 35 years", and the counter's overflow into the timestamp "doesn't break that
id generated after restart is unique because etcd throughput is << 256req/ms". In full: across a
restart, the wall clock is not set back, and the earlier generator, started at millisecond t0, issued at
most 256·(t1 − t0) IDs in all, t1 the restart's millisecond. If either fails, the restarted member can
generate an ID its previous run already granted.

A second condition comes from the mask: it clears bit 63, which is bit 15 of the member prefix, so lease
IDs keep only the member ID's 15 low bits. Two members whose IDs agree in their 15 low bits generate
overlapping lease IDs, even with distinct 16-bit prefixes (the separate finding
[`issues/etcd-lease-id-mask-member-prefix.md`](../issues/etcd-lease-id-mask-member-prefix.md)).

What a reused ID does: while the old lease is still live, the new grant fails with `lease already
exists` (`lessor.Grant`, `server/lease/lessor.go:297-298`). Once it has been revoked or has expired, the
grant succeeds and the ID now names another client's lease. A client still holding the old grant's ID
(for example, one that has not yet seen its lease expire) then acts on the new lease: its
`KeepAliveOnce` renews it, its `Revoke` revokes it and deletes the keys the other client attached.

**Why not an issue:** the assumptions are documented in `pkg/idutil/id.go`, and the 15-bit condition is
the deployment's (member IDs that agree in their 15 low bits are reported separately). There is no test:
nothing was reproduced on upstream (it needs a restart with the wall clock set back, or more than 256
IDs per millisecond sustained since the previous start).
Same generator as [`etcd-request-id-restart-reuse`](etcd-request-id-restart-reuse.md) (the same reuse,
for request IDs) and [`etcd-request-id-member-prefix`](etcd-request-id-member-prefix.md).

## Proof

yes, until it is covered as an assumption: the KV invariant's grant IDs
(`kvGrantIds`, `Proof/go_etcd_io/etcd/server/v3/etcdserver/InvRequest.lean`) need the unmasked IDs to be
distinct and the members' prefixes to be distinct after the mask (`kvPfxOk`, from the premise
`leaseIdsApart`, which `examples/etcd/dist`'s deployment check gives when a workload grants leases).
Distinctness across a member's restarts comes from the trusted model of `Generator.Next`
(`TrustedCode/go_etcd_io/etcd/pkg/v3/idutil.lean`: `assume` of the issue record's `"Issue"`,
`GooseLang/Ext/IdIssue/Impl.lean`, whose record survives a crash), which `#print axioms` does not show.
It is covered once the deployment check excludes the 15-bit clash (done where `leaseIdsApart` is checked)
and the restart condition is a named assumption on each boot's first wall-clock reading, beside the
clock's (`Clock.EnvAssumption`).

## Notes

A fix: seed the generator from `max(now, a persisted high-water mark)` (the highest ID the member issued,
kept in its WAL or backend), and mask lease IDs without losing a bit of the member prefix (or check the
member IDs' 15 low bits at member add).
