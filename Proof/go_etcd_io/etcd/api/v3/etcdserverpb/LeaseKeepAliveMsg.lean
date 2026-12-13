/-
**The lease keep-alive stream's messages** (`/etcdserverpb.Lease/LeaseKeepAlive`; a trusted wire
model, shared by both ends: the client's lessor, `client/v3/InvLessor.lean`, and the server's
handler, `v3rpc/InvLeaseKeepAlive.lean`; moved from the client's `InvLessor.lean` on 2026-11-01,
the keep-alive stream's stage, `notes/lease-keepalive-plan.md`, K2). Lean-first (no Rocq
counterpart).

**A request** (`pbLeaseKeepAliveRequest`, model `KaReqM`): its `ID`, on the wire, and two ghost
bounds the client's content of the request may vouch for (`nb`, the auth store's published index;
`mb`, the lessor's history index: the bounds the server's verdict is at), not on the wire, as
watch's create `bound`. The owned struct on both ends.

**A response** (`pbLeaseKeepAliveResponse`): its `(ID, TTL)` and some header; the sender's frozen (the
instance's `roC`, `kaRespSend`; #81 S6R, 2026-12-05), the receiver's decoded copy read-only field by field
(`keepAliveRespMsg`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvOp
public import Proof.google_golang_org.grpc.InvGrpcStream
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveResponse
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftpb

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

/-- **A keep-alive request's model**: its `ID` (on the wire) and the client's ghost bounds `nb`
(the auth store's published index) and `mb` (the lessor's history index), and (#90) `oτ`, `oPg`. -/
structure KaReqM where
  id : w64
  nb : Nat
  mb : Nat
  /-- (#90) the client's send time, if it read one (ghost, not on the wire): the renewal's promise is at it. -/
  oτ : Option Nat
  /-- (#90 keepAliveOnce E1, coordinator-E #84 7640300307) the grant-commit witness, if the client has one (ghost, not
  on the wire): a committed prefix of the server's raft log granting the lease (`leaseRenewAsPrimary`'s `oPg`). -/
  oPg : Option (List EntryModel)

instance KaReqM.countable : Pos.Countable KaReqM :=
  .ofInjective (fun q => Pos.Countable.encode (q.id, q.nb, q.mb, q.oτ, q.oPg))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The `*pb.LeaseKeepAliveResponse` `l` holds `(ID, TTL)`** (read-only, with some header). -/
def keepAliveRespMsg (l : Loc) (m : w64 × w64) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ h : Loc,
    structFieldRef etcdserverpb.LeaseKeepAliveResponse go!"Header" l ↦□ h ∗
    structFieldRef etcdserverpb.LeaseKeepAliveResponse go!"ID" l ↦□ m.1 ∗
    structFieldRef etcdserverpb.LeaseKeepAliveResponse go!"TTL" l ↦□ m.2)

instance keepAliveRespMsg_persistent (l : Loc) (m : w64 × w64) :
    Persistent (keepAliveRespMsg (GF := GF) l m) := by
  unfold keepAliveRespMsg; infer_instance

/-! ### The messages' stored forms (moved here from `PerTypeLeaseKeepAlive.lean`, phase 7, SW1) -/

/-- **The store of a keep-alive request**: its `ID` (the ghost bounds are not on the wire). -/
def kaReqTree (q : KaReqM) : VTree :=
  .strct etcdserverpb.LeaseKeepAliveRequest.ty [(go!"ID", go.int64)] [.leaf #q.id]

/-- **The store of a keep-alive response**: its `ID` and `TTL`; its `Header` `nil` (the model does
not carry it: see the file header). -/
def kaRespTree (m : w64 × w64) : VTree :=
  .strct etcdserverpb.LeaseKeepAliveResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty), (go!"ID", go.int64),
     (go!"TTL", go.int64)]
    [.leaf #(null : Loc), .leaf #m.1, .leaf #m.2]

/-- **The keep-alive requests on the wire** (a trusted wire model): a request's `ID`, the owned
struct on both ends; the ghost bounds ride along (the transport delivers the model `send` holds
at). -/
abbrev pbLeaseKeepAliveRequest : StreamMsg GF where
  ty := etcdserverpb.LeaseKeepAliveRequest.ty
  M := KaReqM
  cnt := inferInstance
  tree := kaReqTree
  send l q := iprop(∃ v : etcdserverpb.LeaseKeepAliveRequest, l ↦ v ∗
    ⌜q.id = v.ID' ∧ v.unknownFields' = slice.nil⌝)
  wireLen _ := wireSlack
  recv l q := iprop(∃ v : etcdserverpb.LeaseKeepAliveRequest, l ↦ v ∗ ⌜q.id = v.ID'⌝)
  own l := iprop(∃ v : etcdserverpb.LeaseKeepAliveRequest, l ↦ v)

/-- **A `*pb.LeaseKeepAliveResponse`'s model, read off its content**: its `(ID, TTL)` (#81 K-a2's, moved here at
S6R, 2026-12-05). -/
def kaRespToM (c : EtcdPb.LeaseKeepAliveRespC) : w64 × w64 := (c.id, c.ttl)

/-- **A sender's `*pb.LeaseKeepAliveResponse` holding `m`** (#81 S6R, 2026-12-05, ledger of that date; F10): frozen
(`EtcdPb.leaseKeepAliveRespRoC`: every field read-only, the header frozen (`optHdr`: `hdrRoC`, or nil); every level's
hidden cells in protobuf's invariant (`pbMsg`); every level's unknown fields `ufWire` at its schema) at a content whose
model is `m`. No header-presence conjunct: the model carries no header, and `recv` claims only `Header ↦□ h`. -/
def kaRespSend (l : Loc) (m : w64 × w64) : IProp GF :=
  iprop(∃ c : EtcdPb.LeaseKeepAliveRespC, EtcdPb.leaseKeepAliveRespRoC l c ∗ ⌜kaRespToM c = m⌝)

instance kaRespSend_persistent (l : Loc) (m : w64 × w64) : Persistent (kaRespSend (GF := GF) l m) := by
  unfold kaRespSend; infer_instance

/-- **The keep-alive responses on the wire** (a trusted wire model): a response's `(ID, TTL)`; the sender's
frozen (`kaRespSend`), the receiver's decoded copy read-only field by field (`keepAliveRespMsg`). Until 2026-12-05
the sender's was `keepAliveRespMsg` too, which pinned no level's unknown fields, so a reply could carry a record of
a declared field that the client's decoder applies (F10, `notes/axiom-review/f10-sweep.md`; #81 S6R, ledger
2026-12-05). -/
abbrev pbLeaseKeepAliveResponse : StreamMsg GF where
  ty := etcdserverpb.LeaseKeepAliveResponse.ty
  M := w64 × w64
  cnt := inferInstance
  tree := kaRespTree
  send := kaRespSend
  recv := keepAliveRespMsg
  own l := iprop(∃ v : etcdserverpb.LeaseKeepAliveResponse, l ↦ v)

end defs

end EtcdGrove
end Perennial
