# F10 class sweep: registered grpc models whose `send` leaves unknown fields unpinned (2026-12-05)

worker-b57933be, for coordinator-E (#85 7443916736; #81 7443744083, 7443754981). Notes only: no Lean
file changed. The classification was read off `lean` at `370c3a7eba` (helper survey, spot-checked:
`userOptsAt`, `ownPermW`, `putRespMsg`). The Go evidence is `f10-sweep-gotest/`, at the etcd fork's
pin of `examples/go.mod`, with go1.27.3. Output: `f10-sweep-gotest/test.out`.

## The class

A model's `send l m` holds the sender's `*T` field by field. If it does not constrain a level's
`unknownFields`, the Go message can carry, at that level, a well-formed record whose field number
is a field the level declares. Such bytes are set with `SetUnknown`/`ProtoReflect`, which are not
translated.

protobuf-go marshals unknown bytes after the known fields. The receiver's decoder then applies the
record as that field:
- a scalar takes the later value;
- a repeated field gains an element;
- a message field merges, or becomes present;
- a oneof switches case.

So the receiver decodes some `m' ≠ m`. The registration, read by `Server.Serve`'s and the client
`Invoke`/stream axioms, claims `recv l' m`. That claim is false.

The refutation is **Go-side**: translated code cannot set unknown fields. It is the request/reply
analogue of F7 and of the lease replies' F10 (`lease-reply-models.md`, grpc lead 11). A level is
**safe** when its send pins the bytes to none, or to `ufWire schema` bytes. Under `Routed`, such
bytes hold only undeclared field numbers or wrong wire types, which the decoder keeps unknown, as
`leasettl-uf.md` checked in Go.

## Go evidence (`f10-sweep-gotest/`)

`TestUnknownKnownField` covers every message type of the 34 registrations. It builds a representative
message and takes every populated level: outer, header, nested requests, list elements, oneof
payloads. For each level separately, it injects one record of a field that level declares:
- a populated scalar, with its value changed;
- else an absent field;
- else an element of a repeated message field;
- else a record of a present submessage, which the receiver merges.

It then encodes with the sender's codec and decodes with the receiver's:
- requests: grpc's default codec (protobuf-go v2), then etcd's `v3rpc/codec.go` (golang/protobuf v1);
- replies: the reverse.

**At all 80 non-empty levels, the decoded message differs from the sent one with its unknown fields
dropped**, which is the `m` a field-by-field send holds. Examples:
- a Txn's `RequestOp` switches from `request_put` to `request_range`;
- a `WatchRequest`'s create becomes a cancel;
- `RangeResponse.count 1 → 2`;
- a `LeaseStatus` ID changes;
- a header-only reply's `header.cluster_id` changes through a merged `header` record.

The three empty messages (`LeaseLeasesRequest`, `AuthEnableRequest`, `WatchProgressRequest`) have no
field to override. `TestTxnEndToEnd` runs one case through a real grpc server with etcd's codec: a
nested Txn's inner compare `version 1` arrives as `9`.

The Go fact is the same for every type. Which models are false depends only on which levels their
`send` leaves free, in the table below.

## The 34 registrations

Abbreviations:
- `IKV` = `client/v3/InvKVConn.lean`
- `IL`/`ILR` = `client/v3/InvLease{,Read}.lean`
- `IAC`/`ICA` = `client/v3/Inv{AuthConn,ClientAuth}.lean`
- `KAM` = `etcdserverpb/LeaseKeepAliveMsg.lean`
- `IWS` = `v3rpc/InvWatchStream.lean`

"`U`" is the restatement over the protobuf instance, `CodecOkE` proved (#81 K-a2/S6 prep), which
waits for the switch S6:
- an owned send takes `uf = []` at every level;
- a frozen reply send takes `roC`, whose every level is `ufWire` (`roC_ufValid`, `proto/InvProto.lean:141`).

Every `U` is F10-safe. None is registered yet.

| registration | send (file:line) | unpinned levels | verdict | `U` (file:line) | reached by (beyond `Serve`/`Invoke`/stream axioms) |
|---|---|---|---|---|---|
| `pbTxnRequestT_reg` | `txnReqAt` IKV:945 (`comparesAt`, `reqOpAt`, `rangeReqAt`, `putReqAt`, `deleteReqAt`) | outer pinned; **every nested level**: `Compare`, `RequestOp`, Range/Put/DeleteRange, nested `TxnRequest`, recursively | **false**; fixed 2026-12-05 (S6T: `send` over `txnReqFrozenAt`, in place; review survives, `s6t-txn-request-frozen-send.md`) | `pbTxnRequestU` TxnReqCodec:480 (`txnReqUfNil`) | `_KV_Txn_Handler`; `NewLoggableTxnRequest` (recv only) |
| `pbPutResponseT_reg` | `putRespMsg` IKV:679 | outer, header (`hdrFull`), `PrevKv` (`txn.kvIs`) | **false** | `pbPutResponseU` KVRespCodec:59 | **`KV_PutOn_dist`** |
| `pbRangeResponseT_reg` | `rangeRespMsg` IKV:692 | outer, header, `Kvs[i]` | **false** | `pbRangeResponseU` RangeRespCodec:71 | **`KV_GetOn_dist`** |
| `pbDeleteRangeResponseT_reg` | `delRespMsg` IKV:739 | outer, header, `PrevKvs[i]` | **false** | `pbDeleteRangeResponseU` KVRespCodec:212 | **`KV_DeleteOn_dist`** |
| `pbTxnResponseT_reg` | `txnRespMsg` IKV:824 (`opRespMsg`, `rangeResponseIs`, `putResponseIs`) | every level, recursively | **false** | `pbTxnResponseU` TxnRespCodec:166 | **`Txn_CommitOn_dist`** |
| `pbCompactionResponseT_reg` | `compactRespMsg` IKV:1635 | outer, header | **false** | `pbCompactionResponseU` KVRespCodec:355 | `_KV_Compact_Handler` |
| `pbLeaseGrantResponseT_reg` | `leaseGrantRespMsg` IL:85 | outer, header | **false** (#81 F10) | `pbLeaseGrantResponseU` LeaseRespCodec:66 | `Lease_GrantOn_dist`, `LeaseGrant(Live)Dist` |
| `pbLeaseRevokeResponseT_reg` | `leaseRevokeRespMsg` IL:97 | outer, header | **false** | `pbLeaseRevokeResponseU` LeaseRespCodec:354 | **`Lease_RevokeOn_dist`** |
| `pbLeaseTimeToLiveResponseT_reg` | `leaseTTLRespMsg` ILR:85 | outer, header | **false** (#81 F10; F9 too) | `pbLeaseTimeToLiveResponseU` LeaseRespCodec:210 | `Lease_TimeToLiveOn_dist`, `ClientLeaseTTLDist` |
| `pbLeaseLeasesResponseT_reg` | `leaseLeasesRespMsg` ILR:99 | outer, header, `LeaseStatus[i]` | **false** (#81 F10) | `pbLeaseLeasesResponseU` LeaseLeasesRespCodec:59 | `Lease_LeasesOn_dist`, `LeaseLeases{Live,Granted}Dist` |
| `pbLeaseKeepAliveResponseT_reg` | `keepAliveRespMsg` KAM:55 | outer (`ID`/`TTL`), header | **false** | `pbLeaseKeepAliveResponseU` LeaseKeepAliveRespCodec:61 | `lessor.recvKeepAliveLoop` |
| `v3rpc.pbWatchRequestT_reg` | `watchReqSend` IWS:311, `createReqSend` IWS:291 | outer, `WatchCreateRequest`, `WatchCancelRequest`, `WatchProgressRequest` | **false** | `pbWatchRequestU` WatchReqCodec:190 (`watchReqNoUf`) | `WatchOn_dist`, `Watch_dist`, `RequestProgress_dist` |
| `v3rpc.pbWatchResponseT_reg` | `watchRespMsg` IWS:249 (`mvcc.evIs`, `kvPtrFixed`: whole `↦□` with `unknownFields'` existential) | every level: outer, header, `Event`, `KeyValue` | **false** (also F3, audit.md) | `pbWatchResponseU` WatchRespCodec:106 | `Watch_dist`, `WatchOn_dist` |
| `pbPutRequestT_reg`, `pbRangeRequestT_reg`, `pbDeleteRangeRequestT_reg`, `pbCompactionRequestT_reg` | IKV:1494/1508/1548/1659: whole struct, `unknownFields' = slice.nil` | none (flat) | safe | `…U`, `uf = []` | |
| `pbLease{Grant,Revoke,TimeToLive,Leases}RequestT_reg` | IL:135/164, ILR:151/178: whole struct, uf nil | none | safe | `…U`, `uf = []` | |
| `pbLeaseKeepAliveRequestT_reg` | KAM:81: `l ↦ v ∧ v.unknownFields' = slice.nil` | none | safe | `…U` | |
| `pbAuthUserAddRequestT_reg` | IAC:135: outer uf nil; `Options` = `userOptsAt` (`auth/Buckets.lean:151`), `ufWire userOptsSchema` | none | safe | `…U` | |
| `pbAuthRoleGrantPermissionRequestT_reg` | IAC:183: outer uf nil; `Perm` = `ownPermW` (`Buckets.lean:182`), `ufWire permSchema` | none | safe | `…U` | |
| `pbAuth{UserGrantRole,RoleAdd,Enable}RequestT_reg`, `pbAuthenticateRequestT_reg` | IAC:154/168/197, ICA:81: uf nil | none | safe | `…U` | |
| `pbAuth{UserAdd,UserGrantRole,RoleAdd,RoleGrantPermission,Enable}ResponseT_reg` | IAC:213–261: `M = Unit`, `recv` is `True` | nothing pinned, nothing claimed | safe | `…U` | |
| `pbAuthenticateResponseT_reg` | ICA:101: `authenticateRespRoC ∧ c.uf = []`, header `hdrRoC` (`ufWire`) | none (R-W D10) | safe | `…U` | |

**15 false, 19 safe.**
- Outside the 34, the StringValue registrations (`wrapperspb/PerTypeStringValue.lean:299-314`, whole struct, uf nil, flat) and QuePaxa's six (`rep*` pins `unknownFields'.len = 0` at every level, `QuePaxa/Proof/raxos/Msg.lean`) are safe.
- No other part defines a `ProtoMsg`/`StreamMsg`.

### `ProtoMsg.wireLen`'s docstring is wrong as a list of this class

The docstring (`grpc/InvGrpcBase.lean:121-131`) lists the sends that leave unknown fields free, for
the size bound:
- It **omits** the five KV replies (outer, header, key-values).
- It gives only the headers and `LeaseStatus` for the Lease replies, but their outer levels are free too, as is the keep-alive reply's.
- It gives only "outer, cancel and progress" for the watch stream, but the Watch reply is free at every level.
- It **includes** `userOptsAt` and `ownPermW`, which are `ufWire`: free bytes for the size bound (uncounted), but F10-safe.

The docstring is trusted text, so its correction goes with the first fix commit, ledger first.

## Plan

Every false model's fix is the same: register its `U` at the switch S6 (#81 K-a2). The `U` send pins
every level: `uf = []` for an owned request, `roC` for a frozen reply. That is the route coordinator-E
named, "the instance-backed restatement (frozen `roC` with `uf`) where one exists", and one exists
for all 15. Pinning `uf = []` in the old sends is not proposed. The reply producers would then have to
prove a nil `uf` for messages they decode (mvcc's key-values, a follower's forwarded replies), which
is false of a decode with unknown fields. `roC` is the right statement.

What each depends on:

| family | false models | owner of the switch | what S6 still needs |
|---|---|---|---|
| Lease replies | Grant, TimeToLive, Leases | grpc lead, #81 (b) after D-W | `…ResponseU` done; with #84's TTL keys (7441792289), one trusted edit |
| Lease revoke, keep-alive | Revoke, KeepAlive reply | grpc lead (S6; K2 for KeepAlive's F4) | `U` done, S-B done |
| Watch | WatchRequest, WatchResponse | D-W | D-W must pin the **send** side too: `watchReqNoUf` on `createReqSend`'s level, `roC` events (`mvcc.evIs_roC`) |
| KV replies | Put, Range, DeleteRange, Compaction, Txn responses | grpc lead (S6); producers by R-W D5'/D6'/D7 | `U` done; Txn has no S-B interface laws yet (`KVIface{,U}.lean` have no Txn) |
| Txn request | TxnRequest (nested levels) | grpc lead (S6) | `pbTxnRequestU` only in `TxnReqCodecOkLinked`; no S-B laws; its proofs feed #84 part 2 (`txnReqAt` consumers: check with #84's part-2 worker) |

So no model needs a fix outside a planned switch. The only gap is the Txn S-B laws (request and reply),
which S6 needs for the two Txn models. Until each switch lands, every false model is recorded in
`notes/audit.md` as false (Go-side), open, pointing here.

## Addendum: the size bound (`wireLen`) and `Invoke` (2026-12-05, coordinator-E #81 7444155693 item 2, OK 7444218492)

The question was whether the size bound `ProtoMsg.wireLen`'s docstring justifies relies on the models it
omitted.

**The omitted models don't matter.** No etcd reply model sets a `wireLen`. The default `grpcMsgMax`
claims no bound, and `grpcRepliesBounded` refuses it; the server side rests on the workload premise
`grpcRepliesFit`. So the missing KV replies, the replies' outer levels and the watch reply carry no
claim.

**The bound is applied beyond its argument.** The docstring scoped it to "messages without" unknown
fields, but `grpcInvokerOk` and the stream `SendMsg`/`Send` take any
`Req.send l m ∗ ⌜Req.wireLen m < grpcMsgMax⌝`. Four bounded request sends leave a level's bytes free
and uncounted:
- `txnReqAt`'s nested levels;
- `userOptsAt` and `ownPermW` (`ufWire` bytes);
- the watch request's create, cancel and progress levels.

**At Txn this is a panic.** `txnReqAt`'s nested cells are persistent, so `RequestOp`s may share a
pointer, and protobuf-go's `Size` counts the shared submessage at each reference.
`TestTxnSizeAmplifiedByUnknownFields` builds 2^20 shared references to a put carrying a 2^28-byte
unknown record:
- every premise of `kVClient.Txn.spec` holds, with `txnWireLen` ≈ 2.7·10^8, within `txnSizeOk`;
- `proto.Size` ≈ 2^48;
- grpc's proto codec panics with `makeslice: len out of range`.

So `grpc.ClientConn.Invoke.wp_proof` is false again, Go-side. The other three free levels are one
slice in a message that is not repeated: past `2^32`, grpc returns its size error, which the axioms
admit.

**Recorded and fixed:**
- **The record:** the audit row `grpc.ClientConn.Invoke` (the size) is "false again"; ledger
  2026-12-05; both `wireLen` docstrings now state the scope.
- **The fix:** S6. `pbTxnRequestU` pins `txnReqUfNil`, owns frozen elements and proves the bound from
  the content (`txnReqSize_le_wire`); Auth's and Watch's `U` pin `uf = []`.
  **(2026-12-05, S6T, #81 lead 12 s12u)** At Txn, route (i) replaced the re-point: the registered
  `pbTxnRequest`'s `send` itself now holds `txnReqFrozenAt` (frozen elements, `txnReqUfNil`), the outer
  `uf` nil and the depth, so `pbTxnRequest_send_U` gives the `U` send and the bound
  (`pbTxnRequest_send_size`); `recv` unchanged (coordinator-E #81 7448567953; ledger "S6T"). Review
  pending.
- **S6's review must exclude, as regressions:** this test and the Txn cases of `TestUnknownKnownField`
  and `TestTxnEndToEnd`.
