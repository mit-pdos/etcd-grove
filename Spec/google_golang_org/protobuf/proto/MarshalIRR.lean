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

**Proved since etcd-grove#94 pinE (2026-12-16)**: this statement is a theorem (`Proof/google_golang_org/protobuf/
proto/MarshalIRR.lean`), and since 2026-12-23 (#91) from the translated codec, on no axiom of this repository (`proto.MarshalIRR.core_law_holds`,
`MarshalIRRCodecLinked.lean`; until then from the axiom `proto.MarshalIRR.coreOk`).
The Lean `proto.Marshal` is the protobuf model's (`models/protobuf-go`, trusted step D1: agreement with
protobuf-go on the error's class, not its value), whose error is a fresh `*pbcodec.Error{Msg: "string field
contains invalid UTF-8"}` (the generated `PbModelAppend` coders, `Code/go_etcd_io/etcd/api/v3/authpb.lean:2314`
and the like): a leaf pointer error (one method, `Error`, translated: `"proto: " + Msg`), of which this arm's
facts hold (`applyErrIs` through `srvErrOk`, `notCtxTree`, `marshalErrIs`'s pointer disjunct, `marshalErrMsg`'s
`"proto:"` prefix). The two protobuf-go errors above are what the shipped binary returns; this statement is
written so that both they and the model's error meet it.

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
`EtcdPb.irrRoC` owns every field of the messages, so the model's tree has the heap's shape). Marshalling has no depth check: the code also returns bytes for a deeper
request (up to Go's stack), which then do not decode; this statement claims nothing of it (no
caller has a use for such bytes).

**What the precondition owns** (2026-12-23, #91): the codec's frozen message (`EtcdPb.irrRoC`), whole: every
exported field and every `unknownFields` read-only, at any depth, and each message's hidden cells (`state` and
`sizeCache`, which `Marshal` writes, atomically) in protobuf's invariant (`pbCacheInv`), which says that a set cache is
the content's size. So no spec that writes a cell `Marshal` reads can run on the request concurrently but `Marshal`
and `proto.Size`, whose stores the invariant admits (a 4×2-goroutine test is clean under `-race`,
`notes/axiom-review/marshalirr-walk.md`, F2). It is the premise of the translated body's own proof
(`proto.MarshalPb.wp_proof`).
History: until kvscw-r1 (2026-12-06) the premise was `apply.internalRaftRequestIs`, then
`apply.internalRaftRequestFullIs` (every exported field; then every `unknownFields`, F1's fix, coordinator-E #84
7460644362): each time the statement was false for a cell the premise did not own, last `state` and `sizeCache`
(`notes/axiom-review/marshalirr-errarm.md`, `notes/specs-only/ledger.md`).

**The size**: a request whose encoding takes `2 ^ 48` bytes or more makes `Marshal` panic (Go's `make`), so the statement takes
`irrSize c < 2 ^ 48` (2026-12-23, #91); the axiom it was proved from until then lacked it, and was false there.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.IrrDepth
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalRaftRequest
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
-/
abbrev proto.MarshalIRR.spec : Prop :=
  ∀ (p : Loc) (c : EtcdPb.IrrC) (rq : apply.IRRModel),
  -- the content `c` is one the model holds, and reads as `rq`
  apply.irrRepr c → apply.irrOfC c = rq →
  -- (2026-10-31, `axiom/txn-nested-wire`'s attack 9) the request within protobuf-go's recursion
  -- limit (`apply.irrDepthOk`): a deeper one is encoded but does not decode
  apply.irrDepthOk rq →
  -- (landing B1 of #91, 2026-12-23) the encoding below Go's largest allocation (linux/amd64): `Marshal` allocates its
  -- size, and `make` panics from `2 ^ 48` bytes on (as `proto.MarshalPb.spec`)
  EtcdPb.irrSize c < 2 ^ 48 →
  -- `context` initialized: the error is neither of its two error values, and `proto` does not import it
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗ EtcdPb.irrRoC p c }}
    (App (Val (@! google_golang_org.protobuf.proto.Marshal))
      (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.InternalRaftRequest.ty) #p)))
  {{ (d : GoSlice) (err : GoInterface), RET (PairV #d #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ (bs : List w8),
        d ↦* bs ∗ ownSliceCap w8 d (DFrac.own 1) ∗
        ⌜apply.irrDecode bs = some rq ∧ (rq.header ≠ none → bs ≠ []) ∧
          apply.irrPutsLe bs.length rq⌝) ∨
      (⌜err ≠ GoInterface.nil ∧ ¬ apply.irrUtf8Ok rq⌝ ∗ applyErrIs err ∗ notCtxTree err ∗ ⌜proto.marshalErrIs err⌝ ∗
        v3rpc.errMsgP err proto.marshalErrMsg) }}

end spec

end EtcdGrove
end Perennial
