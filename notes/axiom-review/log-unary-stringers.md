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
Verdict: the two new axioms survive the attacks below; `txnRequestStringer.String.implOk` is
was known false for malformed unknown fields, as was `RangeRequest.String.implOk` ("The older hole"); both were corrected on lean on
2026-12-23 (they take `txnReqRoC`/`rangeReqRoC`: `string-unknown-fields.md`), and this branch is on top of that.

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

## What changed in exported theorems

By a polarity walk of the 205 `Results`/`*Linked` theorems whose statement reaches a changed definition, at `5d57dfbc1cd`
against `lean` `e574384a785` (the dump has only the `MainLinked` files among `*Linked`). Redone on 2026-12-22 over every module named
`Results`, `*Linked`, `TopLevel*`, `Main*` or `Adequacy*` that imports a changed file, by hashing each statement with everything it unfolds to on
`lean` `0e53e738302` and on the branch with the `String` fix: the second list below is from that run and corrects the first.
No `TopLevel*` statement changed through a spec or predicate (221 theorems). Several name the etcd program, whose code did change:
`logUnaryRequestStats` was an opaque body and is now the translated one.

**`v3rpc.client_port_mediated` is weaker, in more than one way (awaiting Upamanyu's sign-off).** It is
`v3rpc.Server.spec ∧ (every registered method has a row of the table) ∧ (every proved row's specs hold)`. The second part's claim is the same.

| | Before | Now | Direction |
|---|---|---|---|
| 1. hypothesis | none on the network | `[HasExt Net.netExt]`: the program runs with the network extension | less |
| 2. log interceptor `il`, for which requests | `□ ∀ Q, srvInterceptorOk il (srvLgReader s) Q` and `□ ∀ Q, srvInterceptorNR il (srvLgReader s) Q`: transparent, and refusing nothing, on **any** request | the same two at `Q := v3rpc.learnerReqOk` only: a KV request must be frozen (`kvReqLogOk`) and a `*RangeRequest`'s `Serializable` readable; `nil` or a pointer of any other type meets it | less |
| 3. etcd's interceptor `iu`, for which requests | `srvInterceptorOk`/`NR iu (levelTok 0) learnerReqOk`, where `learnerReqOk` was only the `Serializable` read | the same text, but `learnerReqOk` now also has `kvReqLogOk` | less |
| 4. all three (`il`, `im`, `iu`), for which handlers | the wrapped handler returns `srvErrOk err` | it returns `srvOutOk resp err`: also `srvRespShow resp`, a KV response that is nil or frozen (any other type: a pointer or nil) | less |
| 5. the put and transaction contracts (table rows; `kvServerIs`) | `txn.putRequestIs`: an invariant on `sizeCache` alone | protobuf's `pbCacheInv` (`state`, `sizeCache`, the size flag) and the unknown fields read-only | no order; a caller must own more |

What it still promises: with 1, `Server` registers the same methods with the same chain, and for every request whose wire model is
here (its `recv` gives `learnerReqOk`) and every generated handler proved here (each returns `srvOutOk`), each interceptor behaves as
before. What it no longer promises: anything about the log interceptor on a KV request that someone
may still write, or about the chain around a handler that returns a KV response it keeps writing. The old promise 2 rested on
the retired axiom, which gave no ownership of what the function reads, so it was not provable of the Go code.

**The other exported theorems.**
- **Way 1** also reaches one other exported theorem, `CorruptionCheck.wp_Server_maintenance`, whose only user (`wp_ServeAt_maintenance`) had the instance
  before. Until the evening of 2026-12-22 it reached 57 others (the examples' `*_Main` triples, `authkv_startServer` and the linked triples under
  them); 56 have `lean`'s text again, since the proofs that listen and serve get the extension from the address (`etcdstart.Serve`, `ServeAt`, `cluster3.StartMember`).
- **Ways 2 to 4** weaken the interceptors that some other linked theorems conclude, all in `examples/etcd/dist`: `CorruptionCheck.wp_Server_maintenance`,
  `CorruptionCheck.wp_ServeAt_maintenance`. `Serve_dist.wp_Serve_maintenance` and `Serve_dist.spec{CanonOffNone,OffN,Off}_of_kvNR` have them inside a
  law they take as a hypothesis, which is proved (`leaseEntriesAtMember`, `Serve_dist.kvNRim_law_of`). In `Results`,
  `client_port_mediated` is the only one (this said "the only one" without the restriction until the run above). The
  `Serve_dist.servesOff_{maintenance,law_holds,law_holdsP,registered,with}` and `CorruptionCheck.{alarm,defrag,hash,moveLeader}Run_of_handler` have them on both sides. **`clientPortTable_ok` is not touched by them** (no row names an interceptor), nor by way 1; only way 5 reaches it.
- The handler's side of way 4 (`srvOutOk` in `grpcHandlerOk`, `OkMd`, `OwnOk`, `OwnOkMd`): the `*HandlerOk`/`*HandlerM` theorems conclude it and claim
  more. The 20 `etcd_*MethodOk`/`MethodMd`/`MethodOkMd` theorems and `wp__Maintenance_{MoveLeader,Status}_Handler` take the handler's contract as
  a hypothesis, so they ask more of the handler, and in exchange ask less of the interceptors. So do 25 more, most of them in `*Linked` files: the five
  `client.etcd_*MethodNRMd`, the quota wrappers, `CorruptionCheck`'s maintenance handlers and `grpcHandlerOwnOkMd_{frame,spec_mono}`. That is 47: for
  31 the response is not a KV one, so the old contract gives the new one (`api/v3/etcdserverpb/HandlerSrvErr.lean`, proved); for the other 16, etcd's proved KV handlers supply it.
- The four KV requests' `recv` now also has the frozen message, so the eight KV handler theorems (`client.etcd_{put,range,delete,txn}Handler{M,NR}`)
  ask that of the request they are called with; grpc's registrations give it.
- `putReq_learnerOk`, `rangeReq_learnerOk`, `deleteReq_learnerOk`, `txnReq_learnerOk` (`client/v3/Results.lean`) held for any pointer (the range one from
  `rangeRequestIs`); they now take the request's `recv`, and conclude the stronger `learnerReqOk`.
- **Way 5** (`putRequestIs`) reaches most of the 205. It has no order: a theorem whose caller supplies the put request asks more of it (`put_handler`,
  `put_end_to_endM`, `put_end_to_endML`, the transaction ones, `clientPortTable_ok`'s put and transaction rows, `raftKV_serverM`), as
  the seven axioms of cause `putRequestIs` above.

**Who supplies the stronger premises, and what needs a sign-off** (coordinator-E, #102, 7971790982: a reviewed, approved axiom counts as a supplier). A decoded request's
frozen message comes from `grpc.Server.Serve.wp_proof` and the four `pb{Put,Range,DeleteRange,Txn}RequestT_reg`; their rows must be approved at their final fingerprints when
this lands. What is left for Upamanyu is `client_port_mediated`, `CorruptionCheck.wp_Server_maintenance` and `CorruptionCheck.wp_ServeAt_maintenance`, which are among
the 11 theorems of the `String` fix he has been asked about (no answer yet).

Until this section was written, the ledger and the text sent to E named way 1 only. E found way 2 (#102, 7968664276); ways 3 to 5 were found when checking it.

## The older hole: two axioms known false

**`RangeRequest.String.implOk` and `txnRequestStringer.String.implOk` were known false for malformed unknown fields until 2026-12-23.** Coordinator-E approved
them for their change on this branch only (#102, 7968664276), not as true. They say nothing of `unknownFields` (pre `txn.rangeRequestIs`;
pre `txnRequestIs`, now `txnRequestIs0`): a `RangeRequest`, or a transaction's `Compare` or `RequestOp`, with the unknown bytes `{0x80}` meets
the premise, and prototext panics on it (tested at both entry points, `TestOpenUnknown`; first seen in
`nonissues/etcd-internal-raft-stringer-nil-nested/`). The hole is older than this branch. Not an etcd bug: the decoder
validates unknown fields.

**Fixed on lean, 2026-12-23** (e6c7296e67a and f63f25d0f8c). As planned here on 2026-12-22: both take the frozen form, `∃ c, rangeReqRoC r c` and `∃ c, txnReqRoC r c` (`ufWire` at every
level), which this branch's `recv` of `pbRangeRequest`/`pbTxnRequest` supplies. `logUnaryRequestStats` holds these forms already; the other callers
(`txn.WarnOfExpensiveReadOnly{Range,Txn}Request`, from `EtcdServer.Range`/`Txn`) do not yet, so the premise goes through the server's specs. The
review is `notes/axiom-review/string-unknown-fields.md` on that branch.

A third axiom, `proto.MarshalIRR.coreOk`, is false for the same reason (a request with malformed unknown fields is proposed, and its entry does not
decode at apply). Its fix is separate and not decided; the same note has it.

## The reviewer's tests

Coordinator-E's two test files are beside this note, in `log-unary-stringers-gotest/` (`go.mod`, `s_test.go`, `codec/c_test.go`; the only change is
the `go.mod`: its module path, and the etcd API taken from the fork at the pin). E ran them against etcd `8c28a42`. Rerun 2026-12-22 against
`7231ab3594cd`, the pin on `lean` that day (this branch's own is `a6650bcb13a0`), with `go test -race -count=1 -v ./...`: all pass.
- `TestNoAlias` (`codec/`): grpc v1.84's `CodecV2` decode of a nested `TxnRequest` copies: overwriting the wire buffer afterwards leaves the message
  unchanged, which is what the five registrations' frozen `recv` needs.
- `TestDelRangeUfWire`: `DeleteRangeRequest.String` returns on well-formed unknown fields of every kind, 32 calls at once, and panics on five malformed ones.
- `TestLoggablePut`: the loggable put's `String` returns, 32 calls at once.
