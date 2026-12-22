---
upstream: none
checked: 2026-12-22
links:
blocks-proof: no
---
# client/v3/mirror: SyncBase appends to the last key of a response it has already sent

`(*syncer).SyncBase` (`client/v3/mirror/syncer.go`) sends each page on its channel, then computes the
next start key with `string(append(resp.Kvs[len(resp.Kvs)-1].Key, 0))`. When the key's slice has spare
capacity (the decoder's allocation is rounded up to a size class), the `append` writes a byte into the
array of a message the receiver already has.

**Why not an issue:** the write is beyond the key's length, so a receiver that reads the response sees
nothing of it. Only a receiver that itself appends to the last `Key` of a page (or reslices it past its
length) while `SyncBase` runs races with it; `etcdctl make-mirror`, its only caller in etcd outside tests, only reads them. Found
by code reading; no test.

## Proof

no: the spec (`Spec/go_etcd_io/etcd/client/v3/mirror/syncer__SyncBase.lean`) gives the receiver each page
read-only (`rangeRespMsg`), without its keys' spare capacity, which `SyncBase` keeps
(`rangeRespKeyCaps`, `Proof/go_etcd_io/etcd/client/v3/InvKVConn.lean`).

## Notes

- A fix: build the key before the send, or `slices.Concat(key, []byte{0})`.
- `SyncBase`'s goroutine also blocks for as long as the caller leaves 1024 pages unread: a caller must
  receive until the channel is closed. Its doc comment says neither this nor that both channels are closed,
  the error channel first.
