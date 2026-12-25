---
upstream: none
checked: 2026-12-24
links:
  - etcd-io/etcd#22389 issue open: different: peer connections, not listeners, that outlive `Close`
blocks-proof: no
---

# embed: StartEtcd leaves peer listeners open when a later peer URL cannot be listened on

With two or more peer URLs to listen on, if one of them cannot be opened (its address is in use, say),
`embed.StartEtcd` returns the error but keeps listening on the peer URLs before it. A program that frees the address
and calls `StartEtcd` again gets "address already in use" for its own first URL.

**Expected:** a failed `StartEtcd` should have closed every listener it opened, as
[the deferred loop of `configurePeerListeners`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/embed/etcd.go#L547-L563) ("closing peer listener") is there to do.

**Impact:** programs that embed etcd, listen on two or more peer URLs, and go on after `StartEtcd` failed. The caller has no
handle on the listener; the socket stays open until the garbage collector finalizes it. The etcd binary is not affected:
it exits on this error.

**Reproduction:** `TestStartEtcdFailedPeerListenerClosesOthers` in
[`issues/etcd-embed-peer-listener-leak/peer_listener_leak_test.go`](etcd-embed-peer-listener-leak/peer_listener_leak_test.go), copied into
`server/embed` at etcd-io/etcd@f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1 (2026-12-22), go1.27.5 (it failed in each of 3 runs):

```
$ go test ./embed -run TestStartEtcdFailedPeerListenerClosesOthers
--- FAIL: TestStartEtcdFailedPeerListenerClosesOthers (0.00s)
    peer_listener_leak_test.go:47:
        	Error:      	Received unexpected error:
        	            	listen tcp 127.0.0.1:40407: bind: address already in use
        	Messages:   	StartEtcd returned an error, but still listens on 127.0.0.1:40407
```

**Cause:** `configurePeerListeners` has a named result `peers`, and its deferred function closes the listeners in `peers` when
`err` is set. On a failed listen it does [`return nil, err`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/embed/etcd.go#L580-L583), which sets `peers`
to nil before the deferred function runs, so the loop has nothing to close. `StartEtcd` gets nil too, so its own `Close` closes nothing.

## Proof

no: the deployments verified have one peer URL to listen on, and a leaked listener breaks none of their properties.

## Fix

No branch. `return peers, err` at that place: with it the test passed in each of 3 runs.

## Notes

After one `runtime.GC()` the address could be listened on again (one run): the listener was unreachable and was finalized. The verified
fork's `etcd.go` is the same file as upstream's at this commit. Found by reading, while planning the proof of `StartEtcd`.
