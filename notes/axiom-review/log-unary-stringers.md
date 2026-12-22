# `DeleteRangeRequest.String.implOk`, `loggablePutRequest.String.implOk`, and `txnRequestStringer.String.implOk`'s premise (2026-12-22)

Author's review (branch `p2-as-stats/2026-12-22`), not an independent one. They replace the axiom
`v3rpc.logUnaryRequestStats.implOk`: `logUnaryRequestStats`, `logGenericRequestStats` and `logExpensiveRequestStats`
(etcd `server/etcdserver/api/v3rpc/interceptor.go`) are proved over their bodies, and these are the calls left at the
boundary. The old axiom gave the function no ownership of `req`/`resp`, which its body reads (ledger, 2026-12-22).

| axiom | pre | post | Go |
|---|---|---|---|
| `DeleteRangeRequest.String.implOk` (new) | `EtcdPb.delRangeReqRoC r c` | some string | `api/etcdserverpb/rpc.pb.go:937`, `protoimpl.X.MessageStringOf`: protobuf-go v1.36.12 `internal/impl/api_export.go:175-177`, `encoding/prototext/encode.go:92-101` |
| `loggablePutRequest.String.implOk` (new) | `p ↦□ v`, `v.Key' ↦*□ k` | some string | `api/etcdserverpb/raft_internal_stringer.go:182`, `proto.CompactTextString`: golang/protobuf v1.5.4 `proto/text_encode.go:43-46,106` |
| `txnRequestStringer.String.implOk` (weaker premise: claims MORE) | `txn.txnRequestIs0` for `txn.txnRequestIs` | unchanged | `raft_internal_stringer.go:85-113` |

Each has a model witness (`*_witness`: the body returning `""`), so each alone is consistent; what follows is about truth.
Verdict: the two new axioms survive the attacks below; `txnRequestStringer.String.implOk` keeps an older hole (last section).

## The two new axioms

```lean
abbrev DeleteRangeRequest.String.implSpec (impl : val) : Prop := ∀ (r : Loc) (c : EtcdPb.DelRangeReqC),
  {{ isPkgInit pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ EtcdPb.delRangeReqRoC r c }}
    (App (App (Val impl) (Val #r)) (Val #()))
  {{ (s : GoString), RET #s; True }}
axiom DeleteRangeRequest.String.implOk [etcdserverpb.Assumptions] :
  DeleteRangeRequest.String.implSpec etcdserverpb.DeleteRangeRequest.String.impl

abbrev loggablePutRequest.String.implSpec (impl : val) : Prop :=
  ∀ (p : Loc) (v : etcdserverpb.loggablePutRequest) (k : List w8),
  {{ isPkgInit pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ p ↦□ v ∗ v.Key' ↦*□ k }}
    (App (App (Val impl) (Val #p)) (Val #()))
  {{ (s : GoString), RET #s; True }}
axiom loggablePutRequest.String.implOk [etcdserverpb.Assumptions] :
  loggablePutRequest.String.implSpec etcdserverpb.loggablePutRequest.String.impl

-- both witnesses: the axiom's Prop at this body, proved
(λ: "r", λ: <>, #(go!"") : val)
```

`delRangeReqRoC r c` is: `r` not nil, every visible field and both byte slices `↦□` at `c`, `pbMsg` (`state` and
`sizeCache` in protobuf's invariant, the unknown fields `↦□`), and `ufWire delRangeReqSchema c.uf` (they are what the
decoder can leave).

```go
func (x *DeleteRangeRequest) String() string { return protoimpl.X.MessageStringOf(x) }
func (m *loggablePutRequest) String() string { return proto.CompactTextString(m) }   // golang/protobuf, v1 API
```

They run different code. `MessageStringOf` is prototext's `MarshalOptions{Multiline: false}.Format`. `CompactTextString`
does not reach prototext: `wrapTextMarshalV2` is false, so golang/protobuf's own `textWriter.writeMessage` runs.

Attacks. "Tested" is `log-unary-stringers-gotest/` (etcd `a6650bcb13a0`, go1.27.3, `-race`; all pass, `out.txt`).

| attack | `DeleteRangeRequest.String` | `loggablePutRequest.String` |
|---|---|---|
| nil receiver | excluded by the premise; harmless in Go (`"<nil>"`). Tested | the same. Tested |
| unknown fields | prototext's `marshalUnknown` is the only path to a panic: a truncated tag, wire type 6 and groups nested 10002 deep each panic, and `ufWire` excludes all three. What it allows is fine: every wire type, a declared number at another wire type, non-minimal varints in a group, groups 10001 deep (the decoder's own limit). Tested | the struct has no unknown-field storage and `NewLoggablePutRequest` copies only visible fields, so malformed ones in the source do no harm. Tested. (`writeUnknownFields` returns on malformed input anyway.) |
| invalid UTF-8 | the only non-scalar fields are `bytes`, escaped byte by byte; there is no `string` field, and `Format` sets `allowInvalidUTF8`. Tested, to 1 MiB | the same through `writeQuotedString`, which does not validate. Tested |
| concurrent write | see below | see below |
| legacy descriptor | not used (generated descriptor) | see below |

**Why read-only shares suffice.** Formatting reads the visible fields, their bytes and the unknown fields: all `↦□`, so
no proof can hold a writer of them at any time. It writes one thing of a generated message, `state` (the message-info
pointer, an atomic store), which is in `pbMsg`'s invariant, as `sizeCache` is for a concurrent `proto.Size` or `Marshal`.
Tested: 20 fresh processes of 64 goroutines each running `String`, `Size` and `Marshal` on one message, no race; and
with a goroutine writing the key's bytes, which the premise excludes, the detector reports a race for both functions.
`loggablePutRequest` shares its key's bytes with the `PutRequest`; that is why the premise asks for `v.Key' ↦*□ k`.

**The legacy path.** `protoimpl.X.MessageOf` wraps the struct, which has no `ProtoReflect` and no `Descriptor`
method, so `aberrantLoadMessageDesc` derives a descriptor from the `protobuf:"..."` tags by reflection.
- *Panics:* they depend on the type, never on the value, so running the type once settles them. The six tags parse
  (`varint` on `int64`/`bool`, `bytes` on `[]byte`), all `proto3`; no enum, message, map, oneof or extension range, so
  the lookups that can fail are never made. Every field at zero and nonzero was formatted. Tested
- *Races:* derivation is under `aberrantMessageDescLock`, the result cached in a `sync.Map`; the message info is
  initialized under its own mutex. The concurrent test starts each process with the type unused, so the 64 goroutines
  race to derive it. Tested, no race
- *State the proof does not see:* these caches are package variables of protobuf-go that nothing here owns or models.

**Not tried:** a caller replacing protobuf's global registry entries; out-of-memory. Formatting unknown groups takes time
quadratic in their depth (no panic).

## `txnRequestStringer.String.implOk` claims MORE than before

Its premise is weaker, `txnRequestIs0` where it was `txnRequestIs`, so the axiom now covers transactions it did not.
The two predicates are the same text but for one conjunct, at each put:

| | `txnRequestIs` (before) | `txnRequestIs0` (now) |
|---|---|---|
| the request, each `Compare`, each `RequestOp`, each operation's request | not nil | not nil |
| range, delete, compare | `rangeRequestIs`, `deleteRangeRequestIs`, `compareIs` | the same |
| put | `putRequestIs r o ∗ ⌜putWireOk o⌝` | `putRequestIs r o` |
| nested transaction | `requestOpsIs` on both branches | `requestOpsIs0` on both branches: the same, recursively |

`putWireOk o` is `o.ignoreLease = true → o.leaseID = 0`. **New in the claim:** a transaction with a put, at any depth, that
sets `IgnoreLease` and names a lease. `checkPutRequest` refuses such a request, but inside the handler that the log
interceptor wraps, so `logUnaryRequestStats` still formats it.

Go does not need the dropped fact. `String` (`raft_internal_stringer.go:85-113`) hands a put to `NewLoggablePutRequest`,
which copies `Lease` and `IgnoreLease` into two independent fields that are printed as an `int64` and a `bool`. No branch
in the stringers looks at either. A nested transaction goes through the same `String` recursively. Tested: such a put at
the top, and in both branches 50 transactions deep.

Nil slices and nil byte fields are fine, and the premise allows them (`TestNilFieldsAllowed`). Nil entries do panic: a nil request, a nil `Compare`, a nil `RequestOp`, a nil `RequestPut` and a nil nested transaction
each dereference nil (tested), as do typed-nil put, transaction and value-compare wrappers
(`TestExcludedTxnNilMembers`). Both predicates exclude all five at every depth, so nothing was dropped there. A
`RequestOp` whose oneof is unset is fine in Go (tested) and also outside both predicates.

## The fingerprints that only moved

43 axioms besides the one above. Compared constant by constant (`tcb-report.py`'s `dh` lines), `lean` `e574384a785` against
this branch merged with it (`5d57dfbc1cd`); the positions computed by a polarity walk of all 44. "Less" means the axiom asks more
of its user.

| changed definition | axioms | claims |
|---|---|---|
| `pbPutRequest`, `pbRangeRequest`, `pbDeleteRangeRequest`, `pbTxnRequest`: `recv` gains `∃ c, xReqRoC r c` | `pbPutRequestT_reg`, `pbRangeRequestT_reg`, `v3rpc.pbRangeRequestST_reg`, `pbDeleteRangeRequestT_reg`, `pbTxnRequestT_reg` (5) | **MORE** through grpc's handler contract (each is itself an equation): a decoded request comes frozen, with its hidden cells in protobuf's invariant and `ufWire` unknown fields. True: grpc decodes into a fresh message that only protobuf's runtime writes afterwards, atomically; the `*_reqSat` theorems build each `recv` from the fresh message's cells |
| `txn.putRequestIs`: the invariant on `sizeCache` alone becomes protobuf's `pbCacheInv` (`state`, `sizeCache`, the size flag) at the message's unknown fields, now `↦□` | in the premise: `proto.Size.wp_proof`, `proto.MarshalIRR.coreOk`, `txn.WarnOfExpensiveRequest.implOk`, `txn.WarnOfFailedRequest.implOk`, `EtcdServer.leaseTimeToLive.implOk`, `.implOk_peerProto` (at both signs, inside the premise `isServerReadM`). In the premise of a method the result carries: `storage.NewBackendQuota.wp_proof` (`isQuota`, `quotaReqOk`) (7) | **Neither implies the other** formally (another invariant name); in substance less, since it asks for `state` and the unknown fields too, which `Size` and `Marshal` touch and the old premise did not give. New duty of the callee: keep the flag, that is store the true size. It does, the fields being frozen. The two `pb{Put,Txn}RequestT_reg` above have it in their conclusion |
| `etcdserverpb.Assumptions` (six more translated functions, two of them the opaque bodies above) and its `isPkgInit` (`golang/protobuf/proto` is now imported) | `AlarmMember.String`, `RangeRequest.String`, `Client.Close`, `EtcdServer.monitorClusterVersions`, `EtcdServer.monitorStorageVersion`, `auth.authStore.AuthInfoFromTLS`, `auth.newTokenProviderJWT`, `auth.redactToken`, `auth.tokenSimple.genTokenPrefix`, `storagefeature...CheckClient`, `streamKeyFromCtx` (`.implOk`), `bootstrap.wp_proof{One,Restart,Unserved,_dist}`, `context.WithCancelValCtx.wp_core` (16) | **The same** about Go. Formally less: both are hypotheses, and each grew. Proved, no new initializer axiom |
| `grpc/peer.Assumptions` (`FromContext` translated) | `grpc.ClientConn.{Close,Invoke,NewStream}`, `grpc.Server.Serve`, `grpc.WithKeepaliveParams` (`.wp_proof`), `grpc_prometheus.{NewServerMetrics, ServerMetrics.InitializeMetrics, .StreamServerInterceptor, .UnaryServerInterceptor}.implOk`, the six `raxos.msg.pb*_{reqReg,repReg}` (15) | **The same**; formally less, one more hypothesis |

This review found one looseness of its own making. At `9be81392f63` `putRequestIs` held `pbCacheInv` at *some* unknown
fields, not the message's. `proto.Size.wp_proof` was then false as a triple: under an invariant whose flag is set at other
unknown fields, `Size` stores a size that breaks it. No Go client can reach that (the cells are unexported), but the
premise now ties the two.

## The older hole

**Open, and older than this branch: F7's hole in two axioms this function also reaches.** `RangeRequest.String.implOk`
(pre `txn.rangeRequestIs`) and `txnRequestStringer.String.implOk` (pre `txnRequestIs`, now `txnRequestIs0`) say nothing
of `unknownFields`: a `RangeRequest`, or a transaction's `Compare` or `RequestOp`, with the unknown bytes `{0x80}` meets
the premise, and prototext panics on it (tested at both entry points, `TestOpenUnknown`; first seen in
`nonissues/etcd-internal-raft-stringer-nil-nested/`). Not an etcd bug: the decoder
validates unknown fields. `logUnaryRequestStats` holds `rangeReqRoC`/`txnReqRoC`, which have `ufWire` at every level, but
the other callers (`txn.WarnOfExpensiveReadOnly{Range,Txn}Request`, from `EtcdServer.Range`/`Txn`) do not. Fix, not
done here: take the `RoC` form in both and carry it through the server's `Range`/`Txn` premises.
