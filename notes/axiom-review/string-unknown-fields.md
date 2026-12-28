# Malformed unknown fields: `RangeRequest.String.implOk`, `txnRequestStringer.String.implOk`, and `proto.MarshalIRR.coreOk`

2026-12-22, zeldovich-proving-2. Author's review, with Go tests on the real code: etcd fork
`a6650bcb13a0` (the pin at the time), protobuf-go v1.36.12, zap v1.28.0, go1.27.3, `-race`. The verdicts are of the axioms as on `lean` that day.

**State, 2026-12-23** (branch `p2-as-stats-land/2026-12-23`):
- `txnRequestStringer.String.implOk`: **fixed on this branch**; approved by coordinator-E (#102, 8003388412). No exported theorem changes: since landing B1 (#91) the server's `Txn` takes the
  frozen request (`txnReqFrozen`, `txnReqHidden`), which gives the new premise.
- `RangeRequest.String.implOk`: **fixed** on `p2-as-rangestr/2026-12-23`. Eight exported theorems gain the premise; coordinator-E (#102, 8003457023):
  the B1 ruling (#91, 7988607820) covers them. The three rows are approved (#102 8004514291, 8005335195); the
  statements, old and new, and the walk: `string-unknown-fields-range.md`.
- `proto.MarshalIRR.coreOk`: gone (landing B1: a theorem, over well-formed unknown fields).

Tests: `string-unknown-fields-gotest/`. `strfix_test.go.txt` goes to `server/strfixtest/strfix_test.go` of an etcd checkout at the
pin, `trace_test.go.txt` with `trace-go.mod.txt` to a module beside it; output `out.txt`.

## Verdict

| Axiom | Verdict |
|---|---|
| `RangeRequest.String.implOk` | **false**: `txn.rangeRequestIs` says nothing of `unknownFields`; `marshalUnknown` panics on malformed bytes |
| `txnRequestStringer.String.implOk` | **false**: the same, in a non-value compare, a range or delete operation's request, or the `RequestOp` holding one, at any nesting |
| `proto.MarshalIRR.coreOk` | **false**: `apply.internalRaftRequestFullIs` owns every level's unknown fields but at any value, and the post says the bytes decode to the request |

**No program verified here is known to reach any of them.** `unknownFields` is unexported, the decoder leaves only well-formed bytes, and
`ProtoReflect().SetUnknown` is stuck in the model (`marshalirr-size.md`). In Go only an in-process caller that sets them does.

## The specs are false of Go too, not only the axioms

A request with `unknownFields = [0x80]`, passed in process to the real server (embed, one member):

- `EtcdServer.Range` (serializable or not) and a read-only `EtcdServer.Txn` panic at a warning threshold of 1ns. At the default 100ms a fast
  call returns: the panic needs a slow request.
- `EtcdServer.Put` needs no slow call: `proto.Marshal` copies the bytes into the entry, the entry commits, and the apply thread panics
  (`unmarshal should never fail`). The member panics again on every restart with that data directory.
- `EtcdServer.Put` of `k` with unknown bytes that hold field 1 = `z` returns success, and `k` is then absent.
- `WarnOfExpensiveReadOnlyRangeRequest`/`TxnRequest` with an old start time panic with `zap.NewNop()` too: `String()` is an argument.

Over gRPC the seven malformed forms tested (`malformed` in the test), in a range request, a transaction's operation and a compare, are refused
with `Internal` before any handler. Well-formed ones, groups up to 10001 deep included, arrive and are formatted; 10002 deep is refused.
So the premise `ufWire` is what a decoded request meets.

## Text-formatting paths checked with these

- `trace.Trace.LogIfLong.implOk` (`k8s.io/utils/trace`): no panic from a field's value. Fields are formatted by `fmt`'s `%v`, which recovers a
  panicking `String()` (`TestLogIfLong`). Its premise is only `t ≠ null`, and it owns no field, so a value another goroutine writes would race;
  the callers in client-go that were read pass strings, integers, an error and a resource name.
- `klog.Verbose.InfoS.implOk`: no gap. `klog.infoSArgOk` admits `string`, `int`, `time.Duration` and `schema.GroupResource` only.
- `zap.Stringer`: no over-claim. `zapLoggerOk` is a `zap.NewNop()` logger only, which writes no entry, so the field's `String()` never runs; and with
  a real core zap recovers the panic and logs `PANIC=...` (`TestZapStringer`).

## The fix

Each axiom takes one more premise, the frozen message: `∃ rc, EtcdPb.txnReqRoC r rc` (here), `∃ rc, EtcdPb.rangeReqRoC r rc` (the range). It has `ufWire`
of the unknown fields at every level, which is what the decoder leaves and what `marshalUnknown` needs. It asks a little more than the stringer
reads: a transaction's own unknown fields and a put's are not formatted. Each axiom claims less than before.

**The transaction's path.** `NewLoggableTxnRequest.spec` and `txn.WarnOfExpensiveReadOnlyTxnRequest.spec` take the premise; their only caller,
`EtcdServer.Txn`, has it from `txnReqFrozen`. Nothing above `EtcdServer.Txn.spec` changes.

**The range's path.** `EtcdServer.Range` and `kvServer.Range` take the premise beside the visible fields (`txn.rangeRequestIs`), and so do `kvRangeOk` and the
theorems that state it:
`v3rpc.{range_end_to_endM, range_end_to_endNR, range_handler, clientPortTable_ok, client_port_mediated, raftKV_serverM}` and
`CorruptionCheck.{wp_Server_maintenance, wp_ServeAt_maintenance}`. They were false of Go for the reason above, so no true axiom
leaves them as they were. The served handler has it from the received request (`pbRangeRequest`'s `recv`, which gives the frozen message as the
other KV requests' models do); `/health` and `/readyz` and the single-process examples prove it of the request they build.

## A fourth axiom: `v3rpc.logUnaryRequestStats.implOk` (2026-12-28, repaired the same day)

**It was false**, and not only for this reason. Its spec took any `req resp : GoInterface` with no premise on them, while Go
(`server/etcdserver/api/v3rpc/interceptor.go:91`) formats and sizes both by type once the call was slow or the logger is at debug level.
Tests at the etcd pin `3794a1f1f2c6` (`string-unknown-fields-gotest/stats_uf_test.go.txt`, to be put in the `v3rpc` package as a `_test.go`
file; `zap.NewNop()`, a start time an hour ago, threshold 0), both panicking:
- a `*RangeRequest` with unknown fields `[0x80]` and a `*RangeResponse`: `slice bounds out of range [-1:]` in prototext;
- a `*TxnRequest` with a nil element in `Success` and a succeeded `*TxnResponse`: a nil dereference.

It also claimed to read messages nobody lent it. A request decoded by gRPC meets neither case, so no served program is known to have reached it
(`nonissues/etcd-log-unary-stats-malformed-message.md`).

**The repair**: two premises, `EtcdPb.reqLogOk req` and `EtcdPb.respLogOk resp` (`LogResp.lean`), each a clause per type the switch names and nothing
for any other type: the request frozen, its unknown fields `ufWire` and its nested elements not nil at every level (`rangeReqRoC`, `txnReqRoC`, ...);
the response nil or the same (`rangeRespRoC`, ...), which `proto.Size` reads. The axiom claims less than before; it is not proved, as two of the
stringers its body calls (`DeleteRangeRequest.String`, `loggablePutRequest.String`) have no spec.

The log interceptor gets the request's from the decoded request (`v3rpc.learnerReqOk`'s last conjunct) and the response's from the handler:
the handler contracts and `srvInterceptorOk`/`NR`'s handler postcondition say `srvOutOk` (the error handled by grpc, the response `respLogOk`) where they
said `srvErrOk`. The KV handlers have it from the response they send, which is frozen by then, and their `nil` response on an error; the others from the
response's type. The interceptor's contract is therefore at the requests a decoder makes (`learnerReqOk`) and no longer at every predicate `Q`.
