---
upstream: none
checked: 2026-12-28
links:
  - etcd-io/etcd#12156 issue closed: another panic of the same function (3.3.23): the redacted put did not format under a newer protobuf
blocks-proof: no
---

# etcd: `logUnaryRequestStats` panics on a KV request with malformed unknown fields or a nil transaction operation

The server's request-logging interceptor formats the request of a slow `Range`, `Put`, `DeleteRange` or `Txn`
(or of every one, at debug level) after the handler has returned (`v3rpc.logUnaryRequestStats`,
[`interceptor.go:91-176`](https://github.com/etcd-io/etcd/blob/main/server/etcdserver/api/v3rpc/interceptor.go)).
Two kinds of message make it panic, and nothing recovers the panic, so the server would exit:

- unknown fields that are not a sequence of wire records (one byte `0x80`): `RangeRequest.String()` panics in
  protobuf-go's `prototext` (`marshalUnknown`, `encode.go:310`: `slice bounds out of range [-1:]`);
- a nil element of a transaction's `Success` or `Failure`: `requestOpStringer.String`
  (`raft_internal_stringer.go:122`) dereferences it.

**Why not an issue:** no client can send either. The request comes from gRPC's codec, `proto.Unmarshal`,
which refuses a message whose unknown fields do not parse (the call fails with `Internal` before the interceptor
runs) and allocates every element of a repeated message field: a nil element marshalled by a sender arrives as an
empty, non-nil one. Only a test calling the interceptor with a message it built reaches the panics.

## Proof

no: `v3rpc.logUnaryRequestStats`'s spec takes the KV request frozen and well formed (`EtcdPb.reqLogOk`) and
the response nil or so (`EtcdPb.respLogOk`), `Proof/go_etcd_io/etcd/api/v3/etcdserverpb/LogResp.lean`; the log
interceptor has the first from the decoded request (`v3rpc.learnerReqOk`) and the second from the handler's
contract (`srvOutOk`). Until 2026-12-28 the spec, a trust-boundary axiom, had no premise on either message, and was
false of Go for this reason.

## Notes

Tests: [`logstats_test.go`](etcd-log-unary-stats-malformed-message/logstats_test.go) (package `v3rpc`), copied into
`server/etcdserver/api/v3rpc` at the proof's pin `3794a1f1f2c6` of the fork (go1.27.1 linux/amd64, protobuf-go
v1.36.12):

```
$ go test ./etcdserver/api/v3rpc -run TestLogStatsMalformedUnknown -count=1
panic: runtime error: slice bounds out of range [-1:] [recovered, repanicked]
$ go test ./etcdserver/api/v3rpc -run TestLogStatsTxnNilOp -count=1
panic: runtime error: invalid memory address or nil pointer dereference [recovered, repanicked]
$ go test ./etcdserver/api/v3rpc -run TestLogStatsDecoded -count=1
ok  	go.etcd.io/etcd/server/v3/etcdserver/api/v3rpc	0.026s
```

`TestLogStatsDecoded` is what the codec makes of the same two messages: the first is refused, the second is logged.
The transaction stringer and `RangeRequest.String` have the same premise at their other callers
(`notes/axiom-review/string-unknown-fields.md`).
