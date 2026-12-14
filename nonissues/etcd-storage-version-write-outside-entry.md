---
upstream: none
checked: 2026-12-12
links: []
blocks-proof: no
---

# etcdserver: the storage-version monitor writes the backend outside any raft entry

`monitorStorageVersion` (`server.go:2296-2308` at etcd-io/etcd@8b012706e4ed, the fork pin) calls
`UpdateStorageVersion` (`adapters.go:76-85`), which takes the batch lock with `LockOutsideApply` and migrates the
schema to the cluster version (`schema.UnsafeMigrate`). The write is committed later by whichever commit comes next, with
the consistent index the apply loop has reached, so it is durable or not independently of the entries around it.

**Why not an issue:** the migration writes only `meta`'s `storageVersion` key at this version (`schema.go:130-136`: the
3.6 change adds that field, 3.7 and 3.8 add nothing), a value derived from the cluster version, which the monitor
writes again after a restart (every `monitorVersionInterval`, and on each cluster-version change). Nothing reads it as
part of an entry's effect; a lost write is redone, a durable one is what the next run would write. By code reading.

## Proof

no: `meta`'s `storageVersion` is outside the rest buckets and is no hook key (`consistent_index`, `term`, `confState`),
so neither the batch lock's rest-bucket invariant (`restImg_congr`) nor the committed hook-key read (`MetaSnapProto.lean`)
sees the write; the monitor's `Unlock` keeps them with no counter raise.
