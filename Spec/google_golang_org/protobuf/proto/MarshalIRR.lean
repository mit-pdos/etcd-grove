/-
`proto.Marshal` of an `*etcdserverpb.InternalRaftRequest`: the trust boundary
(`proto.Marshal` has a translated model body, `Code/google_golang_org/protobuf/proto.lean`'s
`Marshal.impl`, but this statement is assumed, not proved from it; the decoding `apply.irrDecode` is opaque,
`apply/InvRequest.lean`). Lean-first (no Rocq counterpart); the request path
(`notes/decisions.md`, "The request path"). A second statement about `proto.Marshal`, for
another message type than mvcc's `KeyValue` (`Marshal.lean`): kept apart because this one names
the apply package's request model, which mvcc's proofs must not import (as `pbutil.
MustUnmarshalMessage`'s cases, but in a file of its own); the two have disjoint premises.

**What it says** (`processInternalRaftRequestOnce` marshals the request it proposes; of a request
within protobuf-go's recursion limit, "The depth" below): either an
error (protobuf-go rejects a proto3 string field that is not valid UTF-8, e.g. a `Header.Username`
from the auth store, `applyErrIs`; 2026-10-12, the request path's unit 3a, for `togRPCError`), or a
fresh slice of bytes that decode (`irrDecode`) to the request. The request predicates hold of a
`nil` or non-empty `RangeEnd` only (`txn.rangeRequestIs`, `deleteRangeRequestIs`, `compareIs`), whose
model is its contents, `"\x00"` included; protobuf-go encodes a non-empty `bytes` field as it is and
omits an empty one, which decodes as `nil` (nomode N1b-4, 2026-11-28; until then the post claimed the
decoded model only of a request with no range end `[0]`, the model having read a non-`nil` empty end
as `[0]` too; the witness `notes/axiom-review/n1b4-gotest/`: every range end of a range, a delete, a
transaction's comparisons and operations and a nested transaction's round-trips, `"\x00"` to itself).

**The error arm** (nonleaf-status-errs, 2026-11-26; until then false of Go: mapkeys, 2026-11-26, the
map-key audit's F1, `notes/axiom-review/errkeys-proto-renewhttp.md`). Invalid UTF-8 is the only failure
this call has. At the pin (protobuf-go v1.36.12) the generated messages' fast path returns the struct
value `impl.errInvalidUTF8{}` (`internal/impl/codec_gen.go:5041-5049`, `codec_field.go:17-21`); the
reflective path returns `errors.InvalidUTF8(name)`, a `*prefixError` (`internal/errors/errors.go:83-85,
20-22`). `proto.Marshal` passes either on unwrapped (`proto/encode.go:105-116, 198-204`). Both unwrap to
protobuf's sentinel `errors.Error`, an `errors.New` pointer (`errors.go:16`, `codec_field.go:21`,
`errors.go:40-42`), and none of the three has an `Is`, `As`, `GRPCStatus` or `Format` method
(`errors.plainErrNode`), but neither is a leaf error
(`errors.isLeafError`, which `srvErrOk` asks). `applyErrIs`'s third conjunct admits them since then:
`srvErrOk`, or an error that is no context error (`notCtxTree`: `errors.Is` against `context.Canceled`
and `context.DeadlineExceeded` answers `false`), which `togRPCError` never passes on as it is. Both are
keys of `togRPCError`'s map (`errKeyOk`: the `*prefixError` a pointer, `errInvalidUTF8{}` a field-less
struct, translated as its struct since then so that its `==` has semantics), and their `Error()`
returns a fixed string (`codec_field.go:19`; `errors.go:36-38`, `prefix` fixed at init). Real etcd
never reaches this arm: gRPC's decoding validates every proto3 string, and the auth store's usernames
come from such strings.

**The keys and values are no longer than the encoding** (2026-10-30, `notes/keylen.md`, for the
keys; 2026-10-31, `notes/vallen.md`, extended to the values; the user's approvals,
`notes/decisions.md`, "The key-length law" and "The value-length law"): every key and every value
the decoded request puts (`irrPutsLe`: its `Put`'s key and value, its transaction's puts' at any
depth) is at most `bs.length` bytes. protobuf encodes a set `bytes` field as its tag, its length
and then all its bytes, and `proto.Marshal` emits every set field of every nested message, so each
decoded key and value is a contiguous region of `bs`.

**The depth** (2026-10-31, `notes/irr-depth.md`, the axiom review `axiom/txn-nested-wire`'s
attack 9, `issues/etcd-txn-nested-depth-apply-panic.md`; the user's approval, `notes/decisions.md`,
"A depth premise for `proto.MarshalIRR`"): the claim is made of a request within protobuf-go's
recursion limit only (`apply.irrDepthOk`, the premise). At the pin (protobuf-go v1.36.12),
`proto.Unmarshal` (`pbutil.MustUnmarshalMessage`'s) decodes with `RecursionLimit:
protowire.DefaultRecursionLimit` = 10000 (`proto/decode.go:61-63`, `encoding/protowire/wire.go:28`),
which `MessageInfo.unmarshalPointer` decrements on entry to every message, the top one included,
failing below 0 (`internal/impl/decode.go:105`); a nested message field (singular, repeated, a
oneof's member) decodes with the decremented count. So the bytes decode iff every message is at
most 10000 levels deep. Scalar and `bytes` fields and a oneof wrapper (`RequestOp_RequestTxn`, a
Go wrapper, no message) cost no level; unknown fields are skipped against a fresh limit
(`protowire.ConsumeFieldValue`). The only recursion of the request is its transaction
(`TxnRequest`/`RequestOp`): every other field is a non-recursive message at most two levels deep
(`AuthUserAddRequest` with its `UserAddOptions`, ...), so the request is at most 3 deep without a
transaction, and with one its transaction's depth plus one (`TxnModel.msgDepth`;
`internalRaftRequestIs` and `txnRequestIsW` own every field of the messages, so the model's tree
has the heap's shape). Marshalling has no depth check: the code also returns bytes for a deeper
request (up to Go's stack), which then do not decode; this statement claims nothing of it (no
caller has a use for such bytes).

**What the precondition owns** (kvscw-r1, 2026-12-06; kvscw-r1d, the same day; F1's fix, the same day,
coordinator-E #84 7460644362, `notes/specs-only/ledger.md`), read-only (`apply.internalRaftRequestFullIs`): every
exported field `proto.Marshal` reads, and the hidden `unknownFields` of every message the request reaches (its own,
its header's, every sub-message's at any depth: `apply.presentUfIs` for the five presence-only ones, `AuthEnable`,
`AuthDisable`, `AuthStatus`, `AuthUserList`, `AuthRoleList`, `apply.irrUfNoHdrIs` for the rest). So no spec that
writes any cell `Marshal` reads but `state` and `sizeCache`, a message whole (`proto.UnmarshalPbReuse`, proved, the
`PbModel*` specs) or its `unknownFields` alone (protobuf-go's `proto.Merge(dst, src)` with a `src` holding only
unknown fields, `internal/impl/merge.go:106-112`: audit row `notes/axiom-review/README.md`, "marshalirr-walk",
F1), can run on the request concurrently. The mechanical spec check `etc/ufwrite-check.py` (`etc/gates.sh`, section
`ufwrite`, kvscw-ufcheck) still guards the footprint of the writers of `unknownFields`, with its reviewed exceptions
in `etc/ufwrite-allow.txt`.

**Benign exception (F2):** `sizeCache` and `state` are not owned either; a concurrent `Marshal` or `proto.Size` of the
same request (allowed: the precondition is persistent) writes them, atomically and to a value fixed by the content
(`internal/impl/encode.go:56,67,123,128`, `pointer_unsafe.go:204-208`), so no fault: a 4×2-goroutine
`Marshal`/`Size` test is clean under `-race` and every output equals the sequential encoding (`marshalirr-walk.md`, F2).
History: until kvscw-r1 it was `apply.internalRaftRequestIs`, which owns neither `CompactionRequest.Physical` nor
`DowngradeVersionTestRequest.Ver`, and the statement was false: a torn concurrent write of `Ver` faults `Marshal`,
which it said returns (`notes/axiom-review/marshalirr-errarm.md`, `notes/specs-only/ledger.md`); kvscw-r1 added
both (`apply.irrMarshalExtraIs`), at some value, since the model keeps neither. That was still false: a
concurrent `proto.Unmarshal` into an `AuthEnableRequest` (whose cells nothing in the precondition owned) faults
`Marshal` copying its unknown bytes from a torn slice header (`notes/axiom-review/marshalirr-uf-gotest/`); kvscw-r1d
added their `unknownFields`, at some value.

The size caches protobuf-go stores in the messages (atomically) are outside the model:
`internalRaftRequestIs` and the KV requests' predicates do not own them; except a user addition's
`Options`, a permission grant's `Permission` and a `PutRequest`'s, whose caches are in invariants (`auth.userOptsIs`,
`auth.ownPermW`; auth-schema-srv A3; `txn.putRequestIs`'s `putSizeCacheInv`), which this call stores.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.IrrDepth
public import GeneratedProof.google_golang_org.protobuf.proto
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ErrMsg

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

/-- The request `rq` with the header `h` (`processInternalRaftRequestOnce` sets `r.Header`). -/
def apply.withHeader (rq : apply.IRRModel) (h : apply.HeaderModel) : apply.IRRModel :=
  { rq with header := some h }

@[simp] theorem apply.withHeader_txn (rq : apply.IRRModel) (h : apply.HeaderModel) :
    (apply.withHeader rq h).txn = rq.txn := rfl

@[simp] theorem apply.withHeader_txnW (rq : apply.IRRModel) (h : apply.HeaderModel) :
    (apply.withHeader rq h).txnW = rq.txnW := rfl

@[simp] theorem apply.irrDepthOk_withHeader (rq : apply.IRRModel) (h : apply.HeaderModel) :
    apply.irrDepthOk (apply.withHeader rq h) ↔ apply.irrDepthOk rq := Iff.rfl

section marshalErr
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- **protobuf-go's two invalid-UTF-8 errors** (kvscw, #84, 2026-12-05; v1.36.12): the fast path's
`impl.errInvalidUTF8{}` (`internal/impl/codec_field.go:17`, returned at `codec_gen.go:5047`) or the
reflective path's `errors.InvalidUTF8(name)` = `&prefixError{s: …}` (`internal/errors/errors.go:83-85,
20-24`), a pointer to a type other than the standard library's `errors.errorString` (so never the value
of an `errors.New` package variable). -/
def proto.marshalErrIs (err : GoInterface) : Prop :=
  err = interface.mkOk google_golang_org.protobuf.internal.impl.errInvalidUTF8.ty
      #(zero_val google_golang_org.protobuf.internal.impl.errInvalidUTF8) ∨
  ∃ (t : go.GoType) (l : Loc), err = interface.mkOk (go.PointerType t) #l ∧
    t ≠ _root_.Perennial.errors.errorString.ty

/-- **Their `Error()`** (kvscw, #84): `"string field contains invalid UTF-8"` (`codec_field.go:19`) or
`prefix + "field … contains invalid UTF-8"`, `prefix` being `"proto: "` or `"proto:\u00a0"`
(`errors.go:26-34, 36-38`): that literal, or a message starting with `"proto:"`. -/
def proto.marshalErrMsg (m : GoString) : Prop :=
  m = go!"string field contains invalid UTF-8" ∨ go!"proto:" <+: m

end marshalErr

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- See the file header.
(errors-is-deadline, 2026-11-23) Since then the post's `applyErrIs` also says that the error tree's
errors of type `context.deadlineExceededError` hold `deadlineExceededError{}` (`deTyped`). Go's
typing makes this true of every Go error: `deadlineExceededError` is a field-less struct type, whose
only value is `deadlineExceededError{}`. The model does not type interface values, and `togRPCError`
compares the error with `context.DeadlineExceeded`, so the fact is stated. It was accepted by the
coordinator under the user's approval of the same typing class (2026-11-23), and review was
requested on #31.

(kvscw, #84, 2026-12-05) The error arm also says which error it is and when: only for a request with
a `string` field that is not valid UTF-8 (`apply.irrUtf8Ok`), and protobuf's own error
(`proto.marshalErrIs`: `errInvalidUTF8{}` or a `*prefixError`), whose `Error()` is protobuf's message
(`proto.marshalErrMsg`); never an `etcdserver` error, so `togRPCError` never maps it to one of the KV
refusals. And it states `notCtxTree err` itself (kvscw, #84, 2026-12-05, approved on #84 7449403603),
which `applyErrIs` gives only as an alternative to `srvErrOk`: the file header's reasons (no context
error in either error's unwrap tree, plain nodes, fixed `Error()`), so that `togRPCError`'s
passed-through branch is refuted for it.

(#94 pinE, 2026-12-16) The error arm pins the error's dynamic type: it is `impl.errInvalidUTF8{}` exactly,
never the reflective path's `*prefixError` (which `proto.marshalErrIs` still admits, so that its users are
unchanged). **Go evidence** (protobuf-go v1.36.12, the version etcd `319645612`'s `server/go.mod` pins):
`proto.Marshal` (`proto/encode.go:105-116`) calls `MarshalOptions{}.marshal`, which takes the fast path
`methods.Marshal` whenever `protoMethods(m)` has one and the options are not `Deterministic`
(`encode.go:177-196`; `Deterministic` is false); the slow path `marshalMessageSlow` (`encode.go:197`, whose
`errors.InvalidUTF8` at `proto/encode_gen.go:72` is the `*prefixError`) is not reached. Every message an
`InternalRaftRequest` reaches is generated by `protoc-gen-go v1.36.12` (the headers of
`api/{etcdserverpb,authpb,membershippb,mvccpb,versionpb}/*.pb.go`: no legacy message), whose `MessageInfo`
sets `methods.Marshal = mi.marshal` (`internal/impl/codec_message.go:187-190`), and a sub-message field is
coded by its own `MessageInfo`. On that path the errors are: `errInvalidUTF8{}` (the proto3 string coders,
`internal/impl/codec_gen.go:5047` and the like), a struct value passed on unwrapped (`encode.go:198-207`);
`errors.MismatchedSizeCalculation` (`codec_field.go:170,211,432,...`), only when a cached size disagrees with
the encoding, which needs a concurrent write of the content (excluded: the precondition owns every cell
`Marshal` reads but the size caches, which are written to a value fixed by the content, F2 above); the
message-set coder's `errors.New` (`codec_messageset.go:50`), for `message_set_wire_format` messages only (none
here); and `checkInitialized`'s `RequiredNotSet` (`encode.go:209`, `internal/impl/checkinit.go:27,33`), for
messages with required fields only (proto3: none, so `needsInitCheck` is false). So the only error is
`errInvalidUTF8{}`. (This pin alone clears no `dyn` row of the axiom: `applyErrIs`/`notCtxTree` still claim
methods of the error tree's other nodes, `notes/axiom-review/pinE-prod.md`.)
-/
abbrev proto.MarshalIRR.spec : Prop :=
  ∀ (p : Loc) (rq : apply.IRRModel),
  -- (2026-10-31, `axiom/txn-nested-wire`'s attack 9) the request within protobuf-go's recursion
  -- limit (`apply.irrDepthOk`): a deeper one is encoded but does not decode
  apply.irrDepthOk rq →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
      apply.internalRaftRequestFullIs p rq }}
    (App (Val (@! google_golang_org.protobuf.proto.Marshal))
      (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.InternalRaftRequest.ty) #p)))
  {{ (d : GoSlice) (err : GoInterface), RET (PairV #d #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ (bs : List w8),
        d ↦* bs ∗ ownSliceCap w8 d (DFrac.own 1) ∗
        ⌜apply.irrDecode bs = some rq ∧ (rq.header ≠ none → bs ≠ []) ∧
          apply.irrPutsLe bs.length rq⌝) ∨
      (⌜err ≠ GoInterface.nil ∧ ¬ apply.irrUtf8Ok rq⌝ ∗
        ⌜err = interface.mkOk google_golang_org.protobuf.internal.impl.errInvalidUTF8.ty
          #(zero_val google_golang_org.protobuf.internal.impl.errInvalidUTF8)⌝ ∗
        applyErrIs err ∗ notCtxTree err ∗ ⌜proto.marshalErrIs err⌝ ∗
        v3rpc.errMsgP err proto.marshalErrMsg) }}

end spec

end EtcdGrove
end Perennial
