# Review r1-walk: what `proto.Marshal` reads of an `InternalRaftRequest`, and whether `proto.MarshalIRR`'s precondition owns it

Reviewer: independent, read-only. Branch `origin/kvscw-r1/2026-12-06`, head `fb34d98ff9`. Target:
`Spec/google_golang_org/protobuf/proto/MarshalIRR.lean` (`proto.MarshalIRR.spec`), precondition
`apply.internalRaftRequestFullIs` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/InvRequest.lean:636`).
Pins: etcd fork `a86c6b48653c` (`api/` checked out from github.com/upamanyus/etcd), protobuf-go v1.36.12
(module cache), Go 1.27.3. Go was run; Lean was not.

## Verdict

**The invariant holds for exported fields. It does not hold for `unknownFields`.** The docstring's claim is
that the precondition owns everything Marshal reads, or that nothing it leaves unowned has a writer a verified
program could use concurrently.

- **Exported fields, oneof wrappers, slices and strings.** Every exported field, oneof wrapper field, slice
  element and string that Marshal reads, at every level the model describes, is owned read-only.
- **`state` and `sizeCache`.** These cells are written only atomically, and the value written depends only on
  the message's content. A concurrent Marshal or Size of the same message is allowed by the specs, and it is
  benign in Go: the run under `-race` is clean.
- **`unknownFields`.** The unknown fields of every message with an owned exported field are left unowned (31
  message types, including the request itself). The argument for leaving them unowned assumes every writer of
  `unknownFields` writes the whole struct. **That assumption is false of protobuf-go.**
  - `proto.Merge(dst, src)`, with a `src` that has only unknown fields, writes only `dst.unknownFields`.
  - So `proto.Merge` into, for example, `irr.Range`, run concurrently with `proto.Marshal(irr)`, is a data race
    in Go. `-race` reports it, and without `-race` Marshal returns size-mismatch errors.
  - No spec in the repository exposes such a writer today. The only specs of the model's merge,
    `<T>.PbModelMergeFrom` and `PbModelDecodeField`, take the whole struct. So the hole is latent: the statement
    is true only relative to the current set of specs, and no gate enforces that.

## The walk

The struct layouts are from `api/etcdserverpb/{raft_internal,rpc}.pb.go`, `membershippb/membership.pb.go` and
`authpb/auth.pb.go` at `a86c6b48653c`. All are protoc-gen-go v1.36.12 open structs. None has an
`extensionFields` field, a weak field, a lazy field, a presence bitmap or a map. The oneofs are
`Compare.TargetUnion` and `RequestOp.Request`.

### What Marshal touches, in real protobuf-go

- **`state`.** Only the top message's, through `InternalRaftRequest.ProtoReflect()` (`raft_internal.pb.go:142-152`).
  It is an atomic load, then an atomic store of the same `*MessageInfo` if the load found nil
  (`internal/impl/pointer_unsafe.go:204-208`). Nested levels go through the coder's `f.mi` and never touch
  `state`.
- **Exported fields.** Through the field coders. Strings are additionally checked for UTF-8.
- **oneofs.** The interface field, then the wrapper's single field (`codec_field.go:30-110`, `getInfo`).
- **`unknownFields`.** At every level: a non-atomic read of the 3-word slice header
  (`codec_message.go:210-216`, `encode.go:111-115`, and `marshalAppendPointer` at about line 222), then a copy of
  the bytes.
- **`sizeCache`.** At every level.
  - The size pass runs with `UseCachedSize` unset and stores `size+1` atomically (`encode.go:118-129`).
  - The append pass sets `MarshalUseCachedSize` (`proto/encode.go:193`) and reads each nested level's cache
    atomically (`encode.go:56`).
  - `appendMessageInfo` returns `MismatchedSizeCalculation` when the cached size disagrees with the bytes it
    wrote (`codec_field.go:163-172`).
- **`checkInitialized`.** It reads nothing: these proto3 messages have no required field.

### What the Lean model touches

The docstring says protobuf is names-only, but it is not: `proto.Marshal` has a body,
`Code/google_golang_org/protobuf/proto.lean:349`. It calls `modelMarshal`
(`models/protobuf-go/proto/model.go:106-121`). That runs `PbModelSize(false)` then `PbModelAppend(b, true)`,
whose generated bodies (`Code/go_etcd_io/etcd/api/v3/etcdserverpb/chunk0.lean:47893, 48407`):

- do a plain `GoLoad` of `unknownFields` at every level;
- read and write `sizeCache` through `atomic.StoreInt32`/`atomic.LoadInt32`;
- never touch `state`.

### Cell by cell

| Message (how reached) | Exported fields Marshal reads | Owned by | `unknownFields` | `sizeCache` / `state` |
|---|---|---|---|---|
| `InternalRaftRequest` (top) | all 32 (`ID`, `Header`, the 30 request pointers) | `internalRaftRequestIs` `ID` + `irrField`×31 (`InvRequest.lean:538-575`) | **unowned** | unowned |
| `RequestHeader` | `ID`, `Username`, `AuthRevision` | `headerIs` (215) | **unowned** | unowned |
| `RangeRequest` (`Range`, `RequestOp_RequestRange`) | all 13; `Key`/`RangeEnd` bytes | `txn.rangeRequestIs` (`txn/Requests.lean:199`) | **unowned** | unowned |
| `PutRequest` | all 6; `Key`/`Value` bytes | `txn.putRequestIs` (225) | **unowned** | `sizeCache` in `putSizeCacheInv` (any value); `state` unowned |
| `DeleteRangeRequest` | `Key`, `RangeEnd`, `PrevKv` | `txn.deleteRangeRequestIs` (243) | **unowned** | unowned |
| `TxnRequest` (top and nested) | `Compare`, `Success`, `Failure`, and the slices' elements | `txnRequestIsW` (413) and `requestOpIsW`'s `.txn` case (362) | **unowned** | unowned |
| `Compare` | `Result`, `Target`, `Key`, `RangeEnd`, `TargetUnion` | `compareIs` (260) | **unowned** | unowned |
| `Compare_{Value,Version,CreateRevision,ModRevision,Lease}` (wrappers, no hidden fields) | the one field | `compareUnionAt` (`client/v3/InvCmp.lean:171`) | n/a | n/a |
| `RequestOp` | `Request` | `requestOpIsW` | **unowned** | unowned |
| `RequestOp_Request{Range,Put,DeleteRange,Txn}` (wrappers) | the one field | `requestOpIsW` | n/a | n/a |
| `CompactionRequest` | `Revision`, `Physical` | `compactionIs`, `compactionPhysIs` | **unowned** | unowned |
| `LeaseGrantRequest`, `LeaseRevokeRequest`, `AlarmRequest` | all | `leaseGrantIs`, `leaseRevokeIs`, `alarmRequestIs` | **unowned** | unowned |
| `LeaseCheckpointRequest` / `LeaseCheckpoint` | `Checkpoints` and its elements / `ID`, `Remaining_TTL` | `leaseCheckpointIs`, `checkpointIs` | **unowned** | unowned |
| `AuthEnable`/`AuthDisable`/`AuthStatus`/`AuthUserList`/`AuthRoleList` request | none | n/a | owned, `presentUfIs` (kvscw-r1d) | unowned |
| `InternalAuthenticateRequest` | `Name`, `Password`, `SimpleToken` | `authenticateIs` | **unowned** | unowned |
| `AuthUserAddRequest` | `Name`, `Password`, `HashedPassword`, `Options` | `authUserAddIs` | **unowned** | unowned |
| `authpb.UserAddOptions` | `NoPassword` | `auth.userOptsIs` (`auth/Buckets.lean:145`) | owned (`↦□`) | `sizeCache` in `pbSizeCacheN` inv; `state` unowned |
| `AuthUserDelete`/`Get`/`ChangePassword`/`GrantRole`/`RevokeRole`, `AuthRoleAdd`/`Delete`/`Get`/`RevokePermission` | all | the `auth.*ReqIs` predicates / `apply.*Is` | **unowned** | unowned |
| `AuthRoleGrantPermissionRequest` | `Name`, `Perm` | `auth.roleGrantPermissionReqIs` | **unowned** | unowned |
| `authpb.Permission` | `PermType`, `Key`, `RangeEnd` | `auth.ownPermW` (`Buckets.lean:191`) | owned (`↦□`) | `sizeCache` in inv; `state` unowned |
| `membershippb.ClusterVersionSetRequest` / `DowngradeInfoSetRequest` | `Ver` / `Enabled`, `Ver` | `clusterVersionSetIs` / `downgradeInfoSetIs` | **unowned** | unowned |
| `membershippb.ClusterMemberAttrSetRequest` / `Attributes` | `Member_ID`, `MemberAttributes` / `Name`, `ClientUrls` | `memberAttrSetIs` | **unowned** | unowned |
| `DowngradeVersionTestRequest` | `Ver` | `downgradeVersionTestIs` | **unowned** | unowned |

**Conclusion of the walk.** No exported cell Marshal reads is unowned. The earlier findings (`Physical`, `Ver`,
and the five presence-only messages' `unknownFields`) are fixed at HEAD. What is left: `unknownFields` of
31 message types, and `state`/`sizeCache` at every level except the three size caches held in invariants
(`PutRequest`, `UserAddOptions`, `Permission`).

## Findings, ranked

### F1 (major, latent): the uncovered `unknownFields` have a writer that does not write the whole struct, `proto.Merge`

**Principle.** A trust-boundary axiom's footprint must cover what the code reads, or the docstring's argument
for leaving a cell out must be true of the code. Here the argument is true only of the current specs.

**The claim under test** (`InvRequest.lean:602-613`; `MarshalIRR.lean`, "What the precondition owns";
`notes/axiom-review/marshalirr-uf.md:39,55-57`): every reachable message has an owned cell, so no spec that
writes a message whole can run on one concurrently, and a grep found no spec that writes `unknownFields`
without the whole struct.

**What protobuf-go does.** `proto.Merge(dst, src)` → `mergePointer` (`internal/impl/merge.go:106-112`) appends
`src`'s unknown bytes to `*du`, where `du` is `dst`'s `unknownFields`. It writes a `dst` exported field only if
`src` sets that field. So with `src` decoded from bytes that carry only an unknown field, it writes exactly
`dst.unknownFields`. The precondition's read-only exported fields do not block it.

**What the model does.** The model's merge is the same: `RangeRequest.PbModelMergeFrom.impl`
(`chunk0.lean:79835`) writes `m.unknownFields` (`GoStore UnknownFields.ty`). It touches an `m` field only under
`if src.F != 0`. `InternalRaftRequest.PbModelMergeFrom.impl` is at `chunk0.lean:53337`.

**Go evidence.** Scratch module (`race_test.go`, below). Run with
`GOTOOLCHAIN=go1.27.3 go test -race`, `api` replaced by the fork at `a86c6b48653c`:

- `TestMergeWritesOnlyUnknown` passes: after the merge, `dst.Key` is the same array, `Limit` is unchanged, and
  `GetUnknown()` has 3 bytes.
- `TestMarshalMergeRace` (`proto.Merge(irr.Range, src)` in one goroutine, `proto.Marshal(irr)` in another):
  - `-race` reports **DATA RACE** between `mergePointer` (`merge.go:110`, write) and `sizePointerSlow`
    (`encode.go:115`) / `marshalAppendPointer` (read), on `RangeRequest.unknownFields`.
  - Without `-race`, 3 runs gave 25 `proto.Marshal` errors:
    `marshaling etcdserverpb.InternalRaftRequest: size mismatch ... calculated=1008, measured=1026`.
  - The read is of a torn-able slice header. That is the same class of race as `marshalirr-uf.md`'s
    AuthEnable fault, which crashed 9 of 10 processes; I did not try to reproduce a crash for this case.

**Why it is latent.**
- No spec of the repository exposes a uf-only writer: there is no `proto.Merge` spec, and
  `<T>.PbModelMergeFrom.spec` and `PbModelDecodeField.spec` take `<T>DecSt`, which is `l ↦ v` whole
  (`etcdserverpb/PbRangeRequest.lean:327`).
- In etcd, `proto.Merge` is only used on responses (`client/v3/kv.go:105`); nothing writes a request's unknown
  fields after it is handed out.
- But the bodies are verified code. A spec with the code's real footprint (dst's `unknownFields` alone, src
  read-only) is provable from `PbModelMergeFrom.impl`, and nothing prevents adding a `proto.Merge` spec.
- The exclusive points-to of every unfrozen `unknownFields` cell remains with whoever allocated or decoded the
  message. Nothing freezes it, unlike raft's `pbMsg` (`raft/v3/InvPbCore.lean:78`,
  `notes/axiom-review/pbmsg-uf-frozen.md`).
- So the axiom stays true only as long as nobody writes such a spec, and no gate checks that.

**Affected callers.** `proto.MarshalIRR`'s users: `processInternalRaftRequestOnce` and the proposers that
build `internalRaftRequestFullIs` (`irrNoHdrIs`, `InvProposer.lean:194`). Their public pre (`txn.putRequestIs`,
...) leaves the request's sub-messages' `unknownFields` with the caller.

**Restatement.** One of:

- (a) **Own every level's `unknownFields` read-only.** That is `EtcdPb.irrUfRo p c` without the validity
  conjunct, as `irrUfIs` already does for the `Warn*` axioms. The cost is the one `marshalirr-uf.md:51-54`
  names: the proposers' KV specs must own their requests' `unknownFields`.
  - A gRPC-decoded request can get them frozen from its `recv` model, as kvscw-r1d did for `AuthEnable`.
  - A request built fresh has them nil.
- (b) **Keep the precondition, but turn the assumption into a rule and a check.** Rewrite the docstring's
  argument as "no spec of this repository writes an `etcdserverpb`/`membershippb`/`authpb` request message's
  `unknownFields` unless it owns the whole struct". Record it beside the `PbModelMergeFrom`/`PbModelDecodeField`
  specs, saying their footprint must not shrink, and in a `Merge` spec's docstring if one is ever added. Back it
  with a check in the style of `etc/cachedsize-check.py` over specs naming `PbModelMerge*`/`proto.Merge` at
  these types.

(a) makes the claim true; (b) makes the dependency visible. In both cases, the docstring should stop saying that
every uf writer writes the whole struct: `proto.Merge` does not.

### F2 (minor, benign in Go; a gap in the logic): `sizeCache` and `state` are written but not in the footprint

**Question: is a concurrent Marshal or Size allowed by the specs?** Yes.

- The precondition is persistent, so two threads may run `proto.MarshalIRR` on the same `p`.
- `proto.Size.spec`'s first conjunct (`Spec/.../proto/Size.lean`) takes the persistent `txn.putRequestIs`, so
  `proto.Size(put)` on a nested `PutRequest` may run concurrently with the request's Marshal.

**Is it a fault in Go?** No.

- Every `sizeCache` access is `atomic.LoadInt32`/`StoreInt32` (`encode.go:56,67,123,128`), and the model's is
  too.
- Every `state` access is atomic (`pointer_unsafe.go:204-208`), and only the top level's is touched.
- The stored value is `size+1`, or 0 past `MaxInt32-1`. It is a function of the level's content, and that
  content is frozen except for F1's unknown fields. Racing writers therefore store identical values.
- Evidence: `TestConcurrentMarshalSize` runs 4 Marshal loops and 4 `proto.Size(put)`/`proto.Size(txn)` loops on
  one request with a nested txn, a put and a compare. It is clean under `-race`, and every output equals the
  sequential encoding.
- The cache becomes harmful only through F1: changing a level's unknown fields between the two passes gives
  the size-mismatch error shown above.

**In the logic.** The cells are not in the precondition. Their exclusive points-to remains with the allocator,
or sits in an invariant: `putSizeCacheInv`, `pbSizeCacheN`, or `pbMsg`'s `pbCacheInv` where a level has one.

- An invariant's content is preserved by a store of the correct value. `pbCacheSt (some n)` requires exactly
  `cacheStore n`.
- But an exclusive owner's knowledge of the cell is not. A GooseLang context (not Go: no Go code outside the
  package can name the field) holding a leftover `sizeCache ↦ 0` could load it after the Marshal and see `n+1`.
- No spec of the repository makes the difference observable:
  - `PbModelSize.specOwned` with `cached = true` requires the owner's `sc` to already be `cacheStore (size c)`.
  - The owned forms take the whole struct.
- So this is "true of every Go context, not provable from the body": the axiom cannot be discharged from
  `modelMarshal` (#37 step 2b) without a per-level cache invariant (`pbCacheInv`) in the precondition.

**Restatement.** State this in the docstring: the cells are written atomically, at values determined by the
content, by Go code only.

### F3 (documentation, stale at HEAD)

1. **`MarshalIRR.lean` header.** It says `google.golang.org/protobuf` is names-only. At HEAD `proto.Marshal` is
   translated from `models/protobuf-go` (`Code/google_golang_org/protobuf/proto.lean:349-362`, `modelMarshal`).
   The axiom is therefore a claim about that model body as well as about protobuf-go. That makes F1 and F2
   concrete: the body does a plain `GoLoad` of every level's `unknownFields` and atomic size-cache stores.
2. **`MarshalIRR.lean`, last paragraph.** It says "`internalRaftRequestIs` and the KV requests' predicates do not
   own" the size caches, "except a user addition's `Options` and a permission grant's `Permission`". But
   `txn.putRequestIs` also holds `PutRequest.sizeCache`, in `putSizeCacheInv` (`txn/Requests.lean:221-234`).
   Add it to the exceptions.

## Good

- Every exported cell is covered, at every depth: nested transactions through `requestOpIsW`'s `.txn` case,
  both oneofs' wrappers, slice elements, and the byte contents of `Key`/`RangeEnd`/`Value`/`Compare_Value`/the
  permission's key.
- The earlier fixes (`compactionPhysIs`, `downgradeVersionTestIs`, `presentUfIs`) are correct and minimal.
  `internalRaftRequestFullIs_weak` keeps the other callers unchanged.
- The docstring records what is left unowned and the history of the fixes, which is what made this walk
  checkable.

## Issues

None of this is a bug in etcd or protobuf-go: etcd never merges into a request it has handed out, so nothing
goes in `issues/`. F1 belongs in `notes/specs-only/ledger.md` and the axiom-review notes, as the
"Left (the review's condition)" item of `marshalirr-uf.md`, sharpened as above.

## Go test used (scratch module; `go.mod` requires `go.etcd.io/etcd/api/v3` replaced by the fork's `api/` at `a86c6b48653c`, `google.golang.org/protobuf v1.36.12`)

```go
func unknownOnly(t *testing.T) *pb.RangeRequest { // field 999, varint 1
	src := &pb.RangeRequest{}
	if err := proto.Unmarshal([]byte{0xb8, 0x3e, 0x01}, src); err != nil { t.Fatal(err) }
	return src
}
func TestMergeWritesOnlyUnknown(t *testing.T) {
	dst := &pb.RangeRequest{Key: []byte("k"), Limit: 7}; k0 := dst.Key
	proto.Merge(dst, unknownOnly(t))
	if &dst.Key[0] != &k0[0] || dst.Limit != 7 || len(dst.ProtoReflect().GetUnknown()) != 3 { t.Fatal(dst) }
}
func TestMarshalMergeRace(t *testing.T) {
	rr := &pb.RangeRequest{Key: []byte("k")}
	irr := &pb.InternalRaftRequest{ID: 1, Range: rr}
	src := unknownOnly(t)
	var wg sync.WaitGroup; wg.Add(2)
	go func() { defer wg.Done(); for i := 0; i < 1000; i++ { proto.Merge(rr, src) } }()
	go func() { defer wg.Done(); for i := 0; i < 1000; i++ {
		if _, err := proto.Marshal(irr); err != nil { t.Log("marshal error:", err) } } }()
	wg.Wait()
}
```

Results:

- `TestMergeWritesOnlyUnknown`: PASS.
- `TestMarshalMergeRace`: DATA RACE under `-race`; without it, 25 size-mismatch errors over 3 runs.
- `TestConcurrentMarshalSize` (F2): PASS and clean under `-race`.
