---
upstream: known
checked: 2026-12-24
links:
  - etcd-io/etcd#18853 issue closed: this panic, in a program that embeds etcd; closed as stale, a maintainer had asked for a PR
blocks-proof: no
---

# embed: closing an etcd twice panics with "close of closed channel"

A second call of `Close` on a running `embed.Etcd` panics: "close of closed channel".

**Why not an issue:** no guarantee is broken: `Close`'s documentation does not say that it may be called again, and no caller in etcd does so.
(In etcd-io/etcd#18853 the reporter's program called it twice, and the reporter took that for the program's bug.)

**How** (etcd-io/etcd@f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1): [`Close`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/embed/etcd.go#L432-L434) closes `stopc` in a `sync.Once`, "no matter how many times
the Close() method is called" ([the field's comment](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/embed/etcd.go#L83-L85)), but [`close(e.errc)`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/embed/etcd.go#L481-L484), added later (2021, `5da9cac19`),
runs at each call. `TestEtcdCloseTwice`
([`close_twice_test.go`](etcd-embed-close-twice/close_twice_test.go), in `server/embed`, etcd not modified) starts one member, waits until it is ready, and calls `Close`
twice, one call after the other: it failed in each of 3 runs, with go1.27.5.

## Proof

no: the verified programs close an `Etcd` at most once. The right to close `errc` is the whole of `embed.errSend`, which the first `Close` uses up.

## Notes

The comment shows that repeated calls were meant to work, so a maintainer may take a fix: `close(e.errc)` in a `sync.Once` too, after `wg.Wait()`.
