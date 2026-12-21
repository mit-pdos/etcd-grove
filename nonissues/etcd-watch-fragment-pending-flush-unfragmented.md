---
upstream: none
checked: 2026-12-21
links: []
blocks-proof: no
---

# watch: a fragmenting watch's buffered responses are sent whole

`sendLoop` cuts a response of a watch created with `fragment` set into messages of at most `--max-request-bytes`
(`sendFragments`, `server/etcdserver/api/v3rpc/watch.go:488`), but only on the direct path. A response whose watch
id is not yet announced (its created response not yet sent) is buffered (`pending`, `:469-472`) and, once the
created response is sent, flushed with `sws.gRPCStream.Send(v)` whole (`:571-573`), whatever the watch's `fragment`.
So `WithFragment`, the answer to responses over the send limit
(`etcd-watch-prevkv-catchup-response-over-send-limit.md`), does not cover a large response that arrives in that
window: a watcher created with a past start revision whose catch-up batch is ready before the send loop has sent its
created response. The stream then fails as in the linked finding (a message over `math.MaxInt32`), or the client
receives one message over its receive limit.

**Why not an issue:** found by code reading while proving `sendLoop` over `sendFragments` (#101 item 11), not run;
it needs the same non-default limits and very large responses as the linked finding, plus the race between the
created response and the catch-up. No test.

## Proof

no: the proof admits either way of sending (the reply protocol's mvcc case is `mvccFragOk`, of which a whole message
is the case `j0 = j`); nothing proved depends on the size of a message.
