---
upstream: none
checked: 2026-12-05
links: []
blocks-proof: no
---

# schema: `UnsafeReadConsistentIndex` panics on a `consistent_index` or `term` value shorter than 8 bytes

`UnsafeReadConsistentIndex(tx)` (`server/storage/schema/cindex.go:39-51`) reads the `meta` bucket's
`consistent_index` and `term` values and decodes each with `binary.BigEndian.Uint64(vs[0])`. It
checks only that a value is present, not its length, so a value shorter than 8 bytes panics with an
index out of range. Its callers include `ReadConsistentIndex` (boot, `cindex`) and
`UnsafeDetectSchemaVersion` (`schema.go:103`, under `EtcdServer.StorageVersion` and the `/version`
handler on a v3.5 backend, one with no `storageVersion` key).

**Why not an issue:** found by code reading; no test. The precondition is one etcd meets: the only
writer of the two keys is `unsafeUpdateConsistentIndex` (`cindex.go`), which writes them with
`PutUint64` (8 bytes), and nothing else writes `meta`'s `consistent_index` or `term`. A database with
a short value is not one etcd wrote (a corrupted or hand-edited file); etcd's other `meta` readers
assume the same (`etcd-auth-corrupt-bucket-startup-panic.md` is the analogous finding for the auth
buckets, which upstream is fixing).

## Proof

no: the backend model keeps the precondition as an invariant (the backend-model predicate stage,
2026-12-05, `notes/specs-only/ledger.md`): `BParams.HV` (the server's `kbHV`: either key's value
is 8 bytes) holds of every hook key's value under the bit `hvV`, the hook's puts take it as a
premise (`ciKeys`). The server is to prove the bit at its opens from the data it opens (`metaIs`),
and `StorageVersion`'s proof to read the values under it (the stage's part 2, in progress).

## Notes

Found 2026-12-05 by the backend-model predicate stage's independent axiom review (#85), at etcd
`dd7ab1507`.
