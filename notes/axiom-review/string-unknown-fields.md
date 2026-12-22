# Malformed unknown fields: `RangeRequest.String.implOk`, `txnRequestStringer.String.implOk`, and `proto.MarshalIRR.coreOk`

2026-12-22, zeldovich-proving-2, branch `p2-as-strfix/2026-12-22`. Author's review, with Go tests on the real code: etcd fork
`a6650bcb13a0` (`etc/goose.py`'s pin), protobuf-go v1.36.12, zap v1.28.0, go1.27.3, `-race`. Nothing is changed yet: the fix
awaits Upamanyu's sign-off (it adds a premise to exported theorems; `notes/specs-only/ledger.md`, 2026-12-22).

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
