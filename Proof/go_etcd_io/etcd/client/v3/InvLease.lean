/-
**The client's leases over gRPC** (item 1, branch `lease-client`, 2026-10-18): the vocabulary of
the unary half of the client's `lessor` (`client/v3/lease.go`: `Grant`, `Revoke`), of the retry
lease client and the generated stub (`retry.go`, `api/etcdserverpb/rpc_grpc.pb.go`) it calls,
and etcd's specs of the `Lease` service's `LeaseGrant` and `LeaseRevoke` that the cache's lease
contract (`isEtcdLease`, `cache/v3/InvEtcdTxn.lean`) asks of the server. The keep-alive half (the
lessor's lock invariant, its goroutines) is `InvLessor.lean`. Lean-first (no Rocq counterpart).

**Messages** (`ProtoMsg` instances, trusted wire models as the KV service's, `InvKVConn.lean`):
a `LeaseGrantRequest`'s model is its `(TTL, ID)`, a `LeaseRevokeRequest`'s its `ID`, both held by
the sender as the owned struct and by the server's decoded copy read-only; a `LeaseGrantResponse`'s
model is every field the client reads (`LeaseGrantRespM`: the header, `ID`, `TTL`, `Error`), a
`LeaseRevokeResponse`'s its header (`LeaseRevokeRespM`): the sender's frozen (the instance's `roC`,
`leaseGrantRespSend`, `leaseRevokeRespSend`; #81 (b) and S6R, 2026-12-05), the receiver's decoded copy field
by field (`leaseGrantRespMsg`, `leaseRevokeRespMsg`).

**The objects**: `leaseStubAt lc conn` (the generated `*leaseClient` on `conn`), `retryLeaseAt rlc
conn` (a `*retryLeaseClient` over one), `lessorRemoteAt l addr` (what `Grant`, `Revoke` and the
keep-alive loop read of a `*lessor`: its `remote`, a retry lease client over a connection to
`addr`, and its call options, both fixed since `NewLeaseFromLeaseClient`).

**etcd's specs** (`etcdLeaseGrantSpecAny`, `etcdLeaseRevokeSpec`; predicate transformers, at any etcd
model `EM`): whatever the request, a reply message whose header revision etcd has reached
(`etcdReached`), and for a grant a lease ID other than `NoLease` (`0`): what `isEtcdLease`
promises of `Grant` and `Revoke`. That etcd's server registers them (`EtcdServer.LeaseGrant`,
`LeaseRevoke` and their gRPC handlers at `v3rpc.etcdModelOfServer E`) is the client lease's stage
(c), not done: the client's results take the registrations as premises, as the KV's do
(`isEtcdKVE_of_kv_r`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.cache.v3.InvEtcdTxn
public import Proof.go_etcd_io.etcd.client.v3.RespCodecBase
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseGrantResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseRevokeResponse

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.cache.v3 (statusErrOk)

/-! ## Messages -/

section model
variable [GooseExts]

/-- A `*pb.LeaseGrantResponse` as the wire carries it: its header, `ID`, `TTL`, `Error`. -/
structure LeaseGrantRespM where
  hdr : HdrM
  id : w64
  ttl : w64
  err : GoString

/-- A `*pb.LeaseRevokeResponse` as the wire carries it: its header. -/
structure LeaseRevokeRespM where
  hdr : HdrM

instance LeaseGrantRespM.msgCountable : Pos.Countable LeaseGrantRespM :=
  .ofInjective (fun r => Pos.Countable.encode (r.hdr, r.id, r.ttl, r.err))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance LeaseRevokeRespM.msgCountable : Pos.Countable LeaseRevokeRespM :=
  .ofInjective (fun r => Pos.Countable.encode r.hdr)
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

end model

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The `*pb.LeaseGrantResponse` `l` holds the message `m`** (read-only). -/
def leaseGrantRespMsg (l : Loc) (m : LeaseGrantRespM) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ h : Loc,
    structFieldRef etcdserverpb.LeaseGrantResponse go!"Header" l ↦□ h ∗ hdrFull h m.hdr ∗
    structFieldRef etcdserverpb.LeaseGrantResponse go!"ID" l ↦□ m.id ∗
    structFieldRef etcdserverpb.LeaseGrantResponse go!"TTL" l ↦□ m.ttl ∗
    structFieldRef etcdserverpb.LeaseGrantResponse go!"Error" l ↦□ m.err)

instance leaseGrantRespMsg_persistent (l : Loc) (m : LeaseGrantRespM) :
    Persistent (leaseGrantRespMsg (GF := GF) l m) := by
  unfold leaseGrantRespMsg; infer_instance

/-- **The `*pb.LeaseRevokeResponse` `l` holds the message `m`** (read-only). -/
def leaseRevokeRespMsg (l : Loc) (m : LeaseRevokeRespM) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ h : Loc,
    structFieldRef etcdserverpb.LeaseRevokeResponse go!"Header" l ↦□ h ∗ hdrFull h m.hdr)

instance leaseRevokeRespMsg_persistent (l : Loc) (m : LeaseRevokeRespM) :
    Persistent (leaseRevokeRespMsg (GF := GF) l m) := by
  unfold leaseRevokeRespMsg; infer_instance

/-! ### The messages' stored forms (moved here from the `PerType*` files at phase 7 S2's
interface, 2026-11-24: a `ProtoMsg` holds its `tree`) -/

/-- **The store of a lease-grant request**: its `TTL` and `ID`. -/
def leaseGrantReqTree (m : w64 × w64) : VTree :=
  .strct etcdserverpb.LeaseGrantRequest.ty [(go!"TTL", go.int64), (go!"ID", go.int64)]
    [.leaf #m.1, .leaf #m.2]

/-- **The store of a lease-grant response**: its header, `ID`, `TTL`, `Error`. -/
def leaseGrantRespTree (m : LeaseGrantRespM) : VTree :=
  .strct etcdserverpb.LeaseGrantResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty), (go!"ID", go.int64),
     (go!"TTL", go.int64), (go!"Error", go.string)]
    [hdrTree m.hdr, .leaf #m.id, .leaf #m.ttl, .leaf #m.err]

/-- **The store of a lease-revoke request**: its `ID`. -/
def leaseRevokeReqTree (id : w64) : VTree :=
  .strct etcdserverpb.LeaseRevokeRequest.ty [(go!"ID", go.int64)] [.leaf #id]

/-- **The store of a lease-revoke response**: its header. -/
def leaseRevokeRespTree (m : LeaseRevokeRespM) : VTree :=
  .strct etcdserverpb.LeaseRevokeResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty)] [hdrTree m.hdr]

/-- **A `*pb.LeaseGrantRequest`** on the wire: its `(TTL, ID)`; decoded, its `TTL` read-only and
(the lease-grant plan, 2026-11-02, `recvOwn`, as `UserAdd`'s password) its `ID` owned: the server's
`LeaseGrant` writes a fresh id there when it is `0` (`v3_server.go:436-439`), which every client
request is (`clientv3`'s `Grant` sends `ID: 0`). Until then both read-only, which the Go server's
write contradicted. Not `null` (amendment (H), 2026-11-03, as `pbAuthUserAddRequest.recv`): the
generated handler decodes into its own `new(LeaseGrantRequest)`. -/
def pbLeaseGrantRequest : ProtoMsg GF where
  ty := etcdserverpb.LeaseGrantRequest.ty
  M := w64 × w64
  tree := leaseGrantReqTree
  send inp m := iprop(∃ req : etcdserverpb.LeaseGrantRequest, inp ↦ req ∗
    ⌜m = (req.TTL', req.ID') ∧ req.unknownFields' = slice.nil⌝)
  wireLen _ := wireSlack
  recv r m := iprop(⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.LeaseGrantRequest go!"TTL" r ↦□ m.1 ∗
    ∃ u : List w8, EtcdPb.pbUfRo etcdserverpb.LeaseGrantRequest r u)
  recv_persistent _ _ := inferInstance
  recvOwn r m := iprop(structFieldRef etcdserverpb.LeaseGrantRequest go!"ID" r ↦ m.2)
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseGrantRequest))
  own l := iprop(∃ v : etcdserverpb.LeaseGrantRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A `*pb.LeaseGrantResponse`'s model, read off its content** (#81 K-a2's, moved here at (b), 2026-12-05). -/
def leaseGrantRespToM (c : EtcdPb.LeaseGrantRespC) : LeaseGrantRespM :=
  ⟨optHdrM c.header, c.id, c.ttl, c.error⟩

/-- **A sender's `*pb.LeaseGrantResponse` holding `m`** (#81 (b), 2026-12-05, ledger of that date; F10): frozen
(`EtcdPb.leaseGrantRespRoC`: `Header`, `ID`, `TTL`, `Error` read-only, the header frozen (`hdrRoC`), both levels'
hidden cells in protobuf's invariant (`pbMsg`), each level's unknown fields as protobuf's decoder leaves them at its
schema (`ufWire`): no record of a declared field) at a content whose model is `m`, with a header. -/
def leaseGrantRespSend (l : Loc) (m : LeaseGrantRespM) : IProp GF :=
  iprop(∃ c : EtcdPb.LeaseGrantRespC, EtcdPb.leaseGrantRespRoC l c ∗
    ⌜leaseGrantRespToM c = m ∧ c.header.isSome = true⌝)

instance leaseGrantRespSend_persistent (l : Loc) (m : LeaseGrantRespM) :
    Persistent (leaseGrantRespSend (GF := GF) l m) := by
  unfold leaseGrantRespSend; infer_instance

/-- **A `*pb.LeaseGrantResponse`** on the wire: the sender's frozen (`leaseGrantRespSend`), the receiver's decoded
copy field by field (`leaseGrantRespMsg`). Until 2026-12-05 the sender's was `leaseGrantRespMsg` too, which pinned
no level's unknown fields, so a reply could carry a record of a declared field that the client's decoder applies
(F10, `notes/axiom-review/lease-reply-models.md`; #81 (b), ledger 2026-12-05). -/
def pbLeaseGrantResponse : ProtoMsg GF where
  ty := etcdserverpb.LeaseGrantResponse.ty
  M := LeaseGrantRespM
  tree := leaseGrantRespTree
  send := leaseGrantRespSend
  recv := leaseGrantRespMsg
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseGrantResponse))
  own l := iprop(∃ v : etcdserverpb.LeaseGrantResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- `pbLeaseGrantResponse`: a type etcd's log interceptor does not read. -/
theorem pbLeaseGrantResponse_notKv : ¬ kvRespTy (pbLeaseGrantResponse (GF := GF)).ty := by
  simp [kvRespTy, pbLeaseGrantResponse, etcdserverpb.LeaseGrantResponse.ty, etcdserverpb.RangeResponse.ty,
    etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]

/-- **A `*pb.LeaseRevokeRequest`** on the wire: its `ID`. Received, not `null` (the lease-expiry
plan's X6, 2026-11-04, the user's approval, as amendment (H) for the grant: the generated handler
decodes into its own fresh allocation). -/
def pbLeaseRevokeRequest : ProtoMsg GF where
  ty := etcdserverpb.LeaseRevokeRequest.ty
  M := w64
  tree := leaseRevokeReqTree
  send inp m := iprop(∃ req : etcdserverpb.LeaseRevokeRequest, inp ↦ req ∗
    ⌜m = req.ID' ∧ req.unknownFields' = slice.nil⌝)
  wireLen _ := wireSlack
  recv r m := iprop(⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.LeaseRevokeRequest go!"ID" r ↦□ m ∗
    ∃ u : List w8, EtcdPb.pbUfRo etcdserverpb.LeaseRevokeRequest r u)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseRevokeRequest))
  own l := iprop(∃ v : etcdserverpb.LeaseRevokeRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A `*pb.LeaseRevokeResponse`'s model, read off its content**: its header (#81 K-a2's, moved here at S6R,
2026-12-05). -/
def leaseRevokeRespToM (c : EtcdPb.LeaseRevokeRespC) : LeaseRevokeRespM := ⟨optHdrM c.header⟩

/-- **A sender's `*pb.LeaseRevokeResponse` holding `m`** (#81 S6R, 2026-12-05, ledger of that date; F10): frozen
(`EtcdPb.leaseRevokeRespRoC`: every field read-only, the header `hdrRoC`; every level's hidden cells in protobuf's
invariant (`pbMsg`); every level's unknown fields `ufWire` at its schema) at a content whose model is `m`, with a
header. -/
def leaseRevokeRespSend (l : Loc) (m : LeaseRevokeRespM) : IProp GF :=
  iprop(∃ c : EtcdPb.LeaseRevokeRespC, EtcdPb.leaseRevokeRespRoC l c ∗
    ⌜leaseRevokeRespToM c = m ∧ c.header.isSome = true⌝)

instance leaseRevokeRespSend_persistent (l : Loc) (m : LeaseRevokeRespM) :
    Persistent (leaseRevokeRespSend (GF := GF) l m) := by
  unfold leaseRevokeRespSend; infer_instance

/-- **A `*pb.LeaseRevokeResponse`** on the wire: the sender's frozen (`leaseRevokeRespSend`), the receiver's decoded
copy field by field (`leaseRevokeRespMsg`). Until 2026-12-05 the sender's was `leaseRevokeRespMsg` too, which pinned
no level's unknown fields, so a reply could carry a record of a declared field that the client's decoder applies
(F10, `notes/axiom-review/f10-sweep.md`; #81 S6R, ledger 2026-12-05). -/
def pbLeaseRevokeResponse : ProtoMsg GF where
  ty := etcdserverpb.LeaseRevokeResponse.ty
  M := LeaseRevokeRespM
  tree := leaseRevokeRespTree
  send := leaseRevokeRespSend
  recv := leaseRevokeRespMsg
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseRevokeResponse))
  own l := iprop(∃ v : etcdserverpb.LeaseRevokeResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- `pbLeaseRevokeResponse`: a type etcd's log interceptor does not read. -/
theorem pbLeaseRevokeResponse_notKv : ¬ kvRespTy (pbLeaseRevokeResponse (GF := GF)).ty := by
  simp [kvRespTy, pbLeaseRevokeResponse, etcdserverpb.LeaseRevokeResponse.ty, etcdserverpb.RangeResponse.ty,
    etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]

/-- **What a unary `LeaseGrant` call returns** to the client (as `putCallOut`). -/
def leaseGrantCallOut (Q : LeaseGrantRespM → IProp GF) (resp : Loc) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : LeaseGrantRespM, leaseGrantRespMsg resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err))

/-- **What a unary `LeaseRevoke` call returns** to the client (as `putCallOut`). -/
def leaseRevokeCallOut (Q : LeaseRevokeRespM → IProp GF) (resp : Loc) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : LeaseRevokeRespM, leaseRevokeRespMsg resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err))

/-! ## The objects -/

/-- **The generated stub `lc`** (`*etcdserverpb.leaseClient`) on the connection `conn`. -/
def leaseStubAt (lc conn : Loc) : IProp GF :=
  iprop(structFieldRef etcdserverpb.leaseClient go!"cc" lc ↦□
    (interface.mkOk (go.GoType.PointerType google_golang_org.grpc.ClientConn.ty) #conn :
      GoInterface))

instance leaseStubAt_persistent (lc conn : Loc) : Persistent (leaseStubAt (GF := GF) lc conn) := by
  unfold leaseStubAt; infer_instance

/-- **The `*retryLeaseClient` `rlc`** over a stub on `conn`. -/
def retryLeaseAt (rlc conn : Loc) : IProp GF :=
  iprop(∃ lc : Loc, structFieldRef go_etcd_io.etcd.client.v3.retryLeaseClient go!"lc" rlc ↦□
      (interface.mkOk (go.GoType.PointerType etcdserverpb.leaseClient.ty) #lc : GoInterface) ∗
    leaseStubAt lc conn)

instance retryLeaseAt_persistent (rlc conn : Loc) : Persistent (retryLeaseAt (GF := GF) rlc conn) := by
  unfold retryLeaseAt; infer_instance

/-- **What the unary calls of the `*lessor` `l` read** (persistent): its `remote`, a
`*retryLeaseClient` over a connection to the server at `addr`, and its call options (full, as
`client.go` builds them), fixed since `NewLeaseFromLeaseClient`. -/
def lessorRemoteAt (l : Loc) (addr : List GoString) : IProp GF :=
  iprop(∃ (rlc conn : Loc) (sl : GoSlice),
    structFieldRef go_etcd_io.etcd.client.v3.lessor go!"remote" l ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.retryLeaseClient.ty) #rlc :
        GoInterface) ∗
    retryLeaseAt rlc conn ∗ isEtcdConn conn addr ∗
    structFieldRef go_etcd_io.etcd.client.v3.lessor go!"callOpts" l ↦□ sl ∗ callOptsAt sl)

instance lessorRemoteAt_persistent (l : Loc) (addr : List GoString) :
    Persistent (lessorRemoteAt (GF := GF) l addr) := by
  unfold lessorRemoteAt; infer_instance

/-- **What the unary calls of the `*lessor` `l` read, over the connection `conn`** (auth-lease S4, Freeze
§2.1: `lessorRemoteAt` with its connection named, as `kvObjAtC`). -/
def lessorRemoteAtC (l conn : Loc) (addr : List GoString) : IProp GF :=
  iprop(∃ (rlc : Loc) (sl : GoSlice),
    structFieldRef go_etcd_io.etcd.client.v3.lessor go!"remote" l ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.retryLeaseClient.ty) #rlc :
        GoInterface) ∗
    retryLeaseAt rlc conn ∗ isEtcdConn conn addr ∗
    structFieldRef go_etcd_io.etcd.client.v3.lessor go!"callOpts" l ↦□ sl ∗ callOptsAt sl)

instance lessorRemoteAtC_persistent (l conn : Loc) (addr : List GoString) :
    Persistent (lessorRemoteAtC (GF := GF) l conn addr) := by
  unfold lessorRemoteAtC; infer_instance

open Iris.ProofMode in
/-- The remote is the remote over some connection. -/
theorem lessorRemoteAt_conn (l : Loc) (addr : List GoString) :
    lessorRemoteAt (GF := GF) l addr ⊣⊢ ∃ conn, lessorRemoteAtC l conn addr := by
  unfold lessorRemoteAt lessorRemoteAtC
  constructor
  · iintro ⟨%rlc, %conn, %sl, H⟩
    iexists conn, rlc, sl
    iexact H
  · iintro ⟨%conn, %rlc, %sl, H⟩
    iexists rlc, conn, sl
    iexact H

end defs

/-! ## etcd's specs of the `Lease` service's unary methods -/

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [EM : EtcdModel GF]

end specs

section specsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [EM : EtcdModel GF]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's old spec of `LeaseGrant`** (see the file header): any request gets a reply whose lease
ID is not `NoLease` and whose header revision etcd has reached. Since the lease-grant review's S6
(2026-11-02) a corollary of the contract `etcdLeaseGrantSpec` (`client/v3/InvLeaseGrant.lean`, which
adds the grant's fact: `isGrpcRpc_leaseGrant_any`); kept for its callers. -/
def etcdLeaseGrantSpecAnyW : w64 × w64 → (LeaseGrantRespM → IProp GF) → IProp GF :=
  fun (_ : w64 × w64) (Φ : LeaseGrantRespM → IProp GF) =>
    iprop(∀ m : LeaseGrantRespM, ⌜m.id ≠ W64 0⌝ -∗ etcdReached m.hdr.revision -∗ Φ m)

end specsHF

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [EM : EtcdModel GF]


/-- **`etcdLeaseGrantSpecAnyW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the
spec is `etcdLeaseGrantSpecAnyW`, over the models alone, what a service table holds; this is its
form at the message types). -/
def etcdLeaseGrantSpecAny :
    GrpcSpec (GF := GF) pbLeaseGrantRequest pbLeaseGrantResponse :=
  etcdLeaseGrantSpecAnyW

end specs

section specsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [EM : EtcdModel GF]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's spec of `LeaseRevoke`**: a request revoking `id`, sent with the caller's permit to revoke it
(`etcdRevokeOk id`: at the server's model, the caller's own update of the revocation; #90, ledger 2026-12-08,
decision 1), gets a reply whose header revision etcd has reached. -/
def etcdLeaseRevokeSpecW : w64 → (LeaseRevokeRespM → IProp GF) → IProp GF :=
  fun (id : w64) (Φ : LeaseRevokeRespM → IProp GF) =>
    iprop(etcdRevokeOk id ∗ ∀ m : LeaseRevokeRespM, etcdReached m.hdr.revision -∗ Φ m)

end specsHF

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [EM : EtcdModel GF]


/-- **`etcdLeaseRevokeSpecW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the
spec is `etcdLeaseRevokeSpecW`, over the models alone, what a service table holds; this is its form
at the message types). -/
def etcdLeaseRevokeSpec :
    GrpcSpec (GF := GF) pbLeaseRevokeRequest pbLeaseRevokeResponse :=
  etcdLeaseRevokeSpecW

end specs

end EtcdGrove
end Perennial
