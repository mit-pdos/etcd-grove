# Malformed unknown fields: `RangeRequest.String.implOk`, `txnRequestStringer.String.implOk`, and `proto.MarshalIRR.coreOk`

2026-12-22, zeldovich-proving-2, branch `p2-as-strfix/2026-12-22`. Author's review, with Go tests on the real code: etcd fork
`a6650bcb13a0` (`etc/goose.py`'s pin), protobuf-go v1.36.12, zap v1.28.0, go1.27.3, `-race`. The verdicts are of the axioms as on `lean`.
The fix of the first two is prepared on this branch and must not land before Upamanyu's sign-off (it adds a premise to exported theorems;
`notes/specs-only/ledger.md`, 2026-12-22). `proto.MarshalIRR.coreOk` is not changed.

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

## The fix of the two `String` axioms

Both take one more premise, the frozen message: `∃ rc, EtcdPb.rangeReqRoC r rc`, `∃ rc, EtcdPb.txnReqRoC r rc`. It has `ufWire` of the unknown fields at every
level, which is what the decoder leaves and what `marshalUnknown` needs. It asks a little more than the stringer reads: a transaction's own unknown
fields and a put's are not formatted. Each axiom claims less than before.

## Which exported theorems the fix changes

Polarity walk (`p2-as-stats/2026-12-22` at `5d57dfbc1cd`, before any edit) of where each statement has `kvRangeOk`/`kvTxnOk`, the server's `Range` and `Txn`
contracts inside `raftKV`, which would gain the premise.

| Theorem | Position | With the fix |
|---|---|---|
| the eight of the ledger entry | their own caller supplies the request | ask more |
| `v3rpc.raftKV_serverM` | conclusion only | **claims less: the ninth**. It is false of Go today for the same reason, so no fix leaves it as it is |
| `CorruptionCheck.wp_Server_maintenance`, `CorruptionCheck.wp_ServeAt_maintenance` (linked, `examples/etcd/dist`) | conclusion only | **claim less**; found on the prepared branch, over all linked modules |
| `CorruptionCheck.new_hash_handler`, `constructMaintenance_of_hash` | hypothesis `hashSpec`, and `raftKV` as their own | ask more of `hashSpec`, less of `raftKV`; `wp_NewMaintenanceServer_hash_handler` proves `hashSpec` |
| `etcd_rsMethodOk`, `etcd_rs_served`, `etcd_rs_served_chain` | hypothesis only (`kvServerIs`) | assume less, so claim no less |
| `put_handler`, `deleteRange_handler`, `client.kvServerAt_of_is` | hypothesis only (`kvServerIs`) | assume less, so claim no less |
| `wp_NewMaintenanceServer_hash_handler` | hypothesis (`raftKV` in its precondition; read, not walked) | assumes less, so claims no less |

The first and last rows were walked before the edit, the `CorruptionCheck` ones after it. No `TopLevelRobustness` statement reaches these contracts. `raftKV_serverM` is used inside the four `*_end_to_endM{,L}` theorems, `client/v3`'s
`Results.lean` and `KvNRCompactLinked.lean`, and, as the hypothesis `raftKV_serverM.law`, by `examples/lib/{etcdstart,cluster3}`.
