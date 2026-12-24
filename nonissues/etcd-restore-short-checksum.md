---
upstream: none
checked: 2026-12-24
links: []
blocks-proof: yes
---

# etcdutl can reject a valid snapshot after a short checksum read

[Restore in etcd](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/etcdutl/snapshot/v3_snapshot.go#L434-L498)
seeks to the last 32 bytes and reads once into a zeroed buffer. A successful
short read leaves zeros in the unread suffix. If any missing byte was
nonzero, verification reports a checksum mismatch on an intact snapshot.

**Why not an issue:** Reproducing the short read required an instrumented
Go runtime library. We have no test that induces it on a regular file with
the stock toolchain and filesystem.

## Proof

yes: The backup workload in #102 requires a successful Save to lead to a
checked restore. Even under FsNoErr, wp_osPReadNE permits any nonempty
prefix when data is available. A short read can give a mismatch without
an I/O error. The [fork fix](https://github.com/upamanyus/etcd/commit/4fdcfabf5d6ed92cdd49f5a96a8d52cfa1aea588)
uses io.ReadFull and keeps checksum verification enabled.

## Notes

With Go 1.27.3, a test overlay limited each 32-byte os.File.Read on paths
ending in /db to seven bytes. In the one-voter backup TestRoundTrip the
original snapshot code reported a mismatch with 25 trailing zero bytes.
The same test passed with the fork fix. The test used the fork's other
packages. The snapshot source matched the upstream file linked above.
