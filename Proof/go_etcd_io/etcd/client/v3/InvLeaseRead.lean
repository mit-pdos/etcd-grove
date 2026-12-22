/-
**The client's lease reads over gRPC** (the closed lease example, 2026-11-02;
`notes/lease-ex-plan.md`): the vocabulary of the `Lease` service's `LeaseTimeToLive` and
`LeaseLeases` as the client's `lessor.TimeToLive`/`Leases` (`client/v3/lease.go`) call them through
the retry lease client and the generated stub, as `InvLease.lean`'s for `LeaseGrant`/`LeaseRevoke`.
Lean-first (no Rocq counterpart).

**Messages** (`ProtoMsg` instances, trusted wire models as `InvLease.lean`'s):
- a `LeaseTimeToLiveRequest`'s model is its `(ID, Keys)`, held by the sender as the owned struct and
  by the server's decoded copy read-only as a whole (`LeaseServer.LeaseTimeToLive` takes
  `r ↦{dq} v`); a `LeaseLeasesRequest`'s is nothing (the server reads none of it);
- a `LeaseTimeToLiveResponse`'s model (`LeaseTTLRespM`) is its header, `ID`, `TTL`,
  `GrantedTTL` and (#81 (b), 2026-12-05) its `Keys`' contents, in order (until then not modelled:
  the store left `Keys` `nil`);
- a `LeaseLeasesResponse`'s model (`LeaseLeasesRespM`) is its header and the IDs of its `Leases`,
  in order (each a `*LeaseStatus` the client reads the `ID` of).
Responses (#81 (b), 2026-12-05, ledger of that date; F10) are held by the server frozen, as protobuf's instance
holds them (`roC`: every level's fields read-only, its hidden cells in protobuf's invariant, its unknown fields
`ufWire` at its schema), and by the client's decoded reply read-only, field by field. Until then both sides were
the field-wise form, which pinned no level's unknown fields.

**etcd's specs** (`etcdLeaseTTLSpec`, `etcdLeaseLeasesSpecAny`): a `LeaseTimeToLive` reply is about the
lease asked (`ID`: on the leader `v3_server.go`'s `ID: r.ID`, or the handler's own not-found reply;
on a follower the leader's reply, which `leasehttp.TimeToLiveHTTP` checks has the asked ID); a
`LeaseLeases` reply lists no lease twice (the lessor's map's keys, `leaseIdsAt`). What `Main` of
`examples/etcd/lease` checks.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvLease
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseLeasesResponse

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

/-- A `*pb.LeaseTimeToLiveResponse` as the wire carries it: its header, `ID`, `TTL`,
`GrantedTTL` and (#81 (b), 2026-12-05) its keys' contents, in order. -/
structure LeaseTTLRespM where
  hdr : HdrM
  id : w64
  ttl : w64
  grantedTtl : w64
  keys : List (List w8)

/-- A `*pb.LeaseLeasesResponse` as the wire carries it: its header and its leases' IDs. -/
structure LeaseLeasesRespM where
  hdr : HdrM
  ids : List w64

instance LeaseTTLRespM.msgCountable : Pos.Countable LeaseTTLRespM :=
  .ofInjective (fun r => Pos.Countable.encode (r.hdr, r.id, r.ttl, r.grantedTtl, r.keys))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance LeaseLeasesRespM.msgCountable : Pos.Countable LeaseLeasesRespM :=
  .ofInjective (fun r => Pos.Countable.encode (r.hdr, r.ids))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

end model

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The `*pb.LeaseTimeToLiveResponse` `l` holds the message `m`** (read-only; its `Keys` some
slice `ks` whose elements `ss` hold the model's keys `m.keys`, the slice's cells and each element's bytes
read-only too). `pbLeaseTimeToLiveResponse`'s `recv`: true of a decoded reply (protobuf allocates the slice
and each element fresh, and copies each key: `consumeBytesSlice`). (F9, 2026-12-05: the cells and bytes, until
then not held; #81 (b), 2026-12-05: the bytes the model's, until then some bytes, and no longer the `send`,
which is `leaseTTLRespSend`.) -/
def leaseTTLRespMsg (l : Loc) (m : LeaseTTLRespM) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ (h : Loc) (ks : GoSlice) (ss : List GoSlice),
    structFieldRef etcdserverpb.LeaseTimeToLiveResponse go!"Header" l ↦□ h ∗ hdrFull h m.hdr ∗
    structFieldRef etcdserverpb.LeaseTimeToLiveResponse go!"ID" l ↦□ m.id ∗
    structFieldRef etcdserverpb.LeaseTimeToLiveResponse go!"TTL" l ↦□ m.ttl ∗
    structFieldRef etcdserverpb.LeaseTimeToLiveResponse go!"GrantedTTL" l ↦□ m.grantedTtl ∗
    structFieldRef etcdserverpb.LeaseTimeToLiveResponse go!"Keys" l ↦□ ks ∗ ks ↦*□ ss ∗
    [∗list] s;k ∈ ss;m.keys, s ↦*□ k)

instance leaseTTLRespMsg_persistent (l : Loc) (m : LeaseTTLRespM) :
    Persistent (leaseTTLRespMsg (GF := GF) l m) := by
  unfold leaseTTLRespMsg; infer_instance

/-- **Owned keys made read-only** (a producer of `leaseTTLRespSend`'s `keysFz`: the handler's own reply keys,
`v3rpc.leaseTTLOut`'s). -/
theorem leaseTTLKeys_persist (E : CoPset) (ks : GoSlice) (ss : List GoSlice) (kb : List (List w8)) :
    (ks ↦* ss ∗ [∗list] s;k ∈ ss;kb, s ↦* k : IProp GF) ⊢
      |={E}=> ks ↦*□ ss ∗ [∗list] s;k ∈ ss;kb, s ↦*□ k := by
  refine (sep_mono ((ownSlice_persist ks _ ss).trans BIUpdateFUpdate.fupd_of_bupd)
    ((BigSepL2.bigSepL2_mono_of_forall fun {_ _ _} =>
      (ownSlice_persist _ _ _).trans BIUpdateFUpdate.fupd_of_bupd).trans
      (BigSepL2.bigSepL2_fupd E _ _ _))).trans fupd_sep

/-- **The `*pb.LeaseLeasesResponse` `l` holds the message `m`** (read-only): its `Leases` the
pointers `ps`, the `k`th a `*LeaseStatus` whose `ID` is `m.ids[k]`. -/
def leaseLeasesRespMsg (l : Loc) (m : LeaseLeasesRespM) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.LeaseLeasesResponse go!"Header" l ↦□ h ∗ hdrFull h m.hdr ∗
    structFieldRef etcdserverpb.LeaseLeasesResponse go!"Leases" l ↦□ sl ∗ sl ↦*□ ps ∗
    ⌜ps.length = m.ids.length⌝ ∗
    [∗list] k ↦ p ∈ ps, ∃ id : w64, ⌜m.ids[k]? = some id⌝ ∗
      structFieldRef etcdserverpb.LeaseStatus go!"ID" p ↦□ id)

instance leaseLeasesRespMsg_persistent (l : Loc) (m : LeaseLeasesRespM) :
    Persistent (leaseLeasesRespMsg (GF := GF) l m) := by
  unfold leaseLeasesRespMsg; infer_instance

/-! ### The messages' stored forms (moved here from the `PerType*` files at phase 7 S2's
interface, 2026-11-24: a `ProtoMsg` holds its `tree`) -/

/-- **The store of a lease time-to-live request**: its `ID` and `Keys`. -/
def leaseTTLReqTree (m : w64 × Bool) : VTree :=
  .strct etcdserverpb.LeaseTimeToLiveRequest.ty [(go!"ID", go.int64), (go!"Keys", go.bool)]
    [.leaf #m.1, .leaf #m.2]

/-- **The store of a lease time-to-live response**: its header, `ID`, `TTL`, `GrantedTTL`, and its keys,
each a fresh byte slice (`nil` if empty), the slice `nil` if no key (as the instance's
`EtcdPb.leaseTTLRespTreeC`; #81 (b), 2026-12-05: until then `Keys` `nil`, the keys not in the model). -/
def leaseTTLRespTree (m : LeaseTTLRespM) : VTree :=
  .strct etcdserverpb.LeaseTimeToLiveResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty), (go!"ID", go.int64),
     (go!"TTL", go.int64), (go!"GrantedTTL", go.int64),
     (go!"Keys", go.GoType.SliceType (go.GoType.SliceType go.byte))]
    [hdrTree m.hdr, .leaf #m.id, .leaf #m.ttl, .leaf #m.grantedTtl,
     sliceTree (go.GoType.SliceType go.byte) (m.keys.map fun k => bytesTree go.byte k)]

/-- **The store of a lease-list request** (no field). -/
def leaseLeasesReqTree (_ : Unit) : VTree :=
  .strct etcdserverpb.LeaseLeasesRequest.ty [] []

/-- **The store of a lease status** (a fresh `*LeaseStatus`): its `ID`. -/
def leaseStatusTree (id : w64) : VTree :=
  .ptr etcdserverpb.LeaseStatus.ty
    (.strct etcdserverpb.LeaseStatus.ty [(go!"ID", go.int64)] [.leaf #id])

/-- **The store of a lease-list response**: its header and its leases (`nil` if none). -/
def leaseLeasesRespTree (m : LeaseLeasesRespM) : VTree :=
  .strct etcdserverpb.LeaseLeasesResponse.ty
    [(go!"Header", go.GoType.PointerType etcdserverpb.ResponseHeader.ty),
     (go!"Leases", go.GoType.SliceType (go.GoType.PointerType etcdserverpb.LeaseStatus.ty))]
    [hdrTree m.hdr,
     sliceTree (go.GoType.PointerType etcdserverpb.LeaseStatus.ty) (m.ids.map leaseStatusTree)]

/-- **A `*pb.LeaseTimeToLiveRequest`** on the wire: its `(ID, Keys)`. The server's decoded copy is
read-only as a whole (`LeaseServer.LeaseTimeToLive` takes `r ↦{dq} v`; grant's `recv` is two
fields), which claims that protobuf's internal fields are not written after decoding either: true of
the server, where no `proto.Size` or `Marshal` reaches a lease request (the log interceptor sizes
only the KV requests, `v3rpc/interceptor.go:111-175`; a follower forwards a new request,
`leasehttp/http.go:229`). -/
def pbLeaseTimeToLiveRequest : ProtoMsg GF where
  ty := etcdserverpb.LeaseTimeToLiveRequest.ty
  M := w64 × Bool
  tree := leaseTTLReqTree
  send inp m := iprop(∃ req : etcdserverpb.LeaseTimeToLiveRequest, inp ↦ req ∗
    ⌜m = (req.ID', req.Keys') ∧ req.unknownFields' = slice.nil⌝)
  wireLen _ := wireSlack
  recv r m := iprop(∃ v : etcdserverpb.LeaseTimeToLiveRequest, r ↦□ v ∗
    ⌜(v.ID', v.Keys') = m⌝)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseTimeToLiveRequest))
  own l := iprop(∃ v : etcdserverpb.LeaseTimeToLiveRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A `*pb.LeaseTimeToLiveResponse`'s model, read off its content** (#81 K-a2's, moved here and given the
keys at (b), 2026-12-05). -/
def leaseTTLRespToM (c : EtcdPb.LeaseTTLRespC) : LeaseTTLRespM :=
  ⟨optHdrM c.header, c.id, c.ttl, c.grantedTtl, c.keys⟩

/-- **A sender's `*pb.LeaseTimeToLiveResponse` holding `m`** (#81 (b), 2026-12-05, ledger of that date; F10, F9):
frozen (`EtcdPb.leaseTTLRespRoC`: `Header`, `ID`, `TTL`, `GrantedTTL`, `Keys` read-only, the slice's cells and
each key's bytes read-only (`keysFz`: what grpc's marshal reads, F9), the header frozen (`hdrRoC`), both levels'
hidden cells in protobuf's invariant (`pbMsg`), each level's unknown fields `ufWire` at its schema: no record of a
declared field) at a content whose model is `m`, with a header. -/
def leaseTTLRespSend (l : Loc) (m : LeaseTTLRespM) : IProp GF :=
  iprop(∃ c : EtcdPb.LeaseTTLRespC, EtcdPb.leaseTTLRespRoC l c ∗
    ⌜leaseTTLRespToM c = m ∧ c.header.isSome = true⌝)

instance leaseTTLRespSend_persistent (l : Loc) (m : LeaseTTLRespM) :
    Persistent (leaseTTLRespSend (GF := GF) l m) := by
  unfold leaseTTLRespSend; infer_instance

/-- **A `*pb.LeaseTimeToLiveResponse`** on the wire: the sender's frozen (`leaseTTLRespSend`), the receiver's
decoded copy field by field (`leaseTTLRespMsg`). Until 2026-12-05 both were `leaseTTLRespMsg`, which pinned no
level's unknown fields (F10, `notes/axiom-review/lease-reply-models.md`; #81 (b), ledger 2026-12-05). -/
def pbLeaseTimeToLiveResponse : ProtoMsg GF where
  ty := etcdserverpb.LeaseTimeToLiveResponse.ty
  M := LeaseTTLRespM
  tree := leaseTTLRespTree
  send := leaseTTLRespSend
  recv := leaseTTLRespMsg
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseTimeToLiveResponse))
  own l := iprop(∃ v : etcdserverpb.LeaseTimeToLiveResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- `pbLeaseTimeToLiveResponse`: a type etcd's log interceptor does not read. -/
theorem pbLeaseTimeToLiveResponse_notKv : ¬ kvRespTy (pbLeaseTimeToLiveResponse (GF := GF)).ty := by
  simp [kvRespTy, pbLeaseTimeToLiveResponse, etcdserverpb.LeaseTimeToLiveResponse.ty, etcdserverpb.RangeResponse.ty,
    etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]

/-- **A `*pb.LeaseLeasesRequest`** on the wire: nothing the server reads. -/
def pbLeaseLeasesRequest : ProtoMsg GF where
  ty := etcdserverpb.LeaseLeasesRequest.ty
  M := Unit
  tree := leaseLeasesReqTree
  send inp _ := iprop(∃ req : etcdserverpb.LeaseLeasesRequest, inp ↦ req ∗
    ⌜req.unknownFields' = slice.nil⌝)
  wireLen _ := wireSlack
  recv _ _ := iprop(True)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseLeasesRequest))
  own l := iprop(∃ v : etcdserverpb.LeaseLeasesRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A `*pb.LeaseLeasesResponse`'s model, read off its content**: the header's model and the leases' `ID`s
(#81 K-a2's, moved here at (b), 2026-12-05). -/
def leaseLeasesRespToM (c : EtcdPb.LeaseLeasesRespC) : LeaseLeasesRespM :=
  ⟨optHdrM c.header, c.leases.map (·.id)⟩

/-- **A sender's `*pb.LeaseLeasesResponse` holding `m`** (#81 (b), 2026-12-05, ledger of that date; F10): frozen
(`EtcdPb.leaseLeasesRespRoC`: `Header` and `Leases` read-only, the slice's cells read-only, each `LeaseStatus`
frozen (`leaseStatusRoC`), the header frozen (`hdrRoC`), every level's hidden cells in protobuf's invariant
(`pbMsg`) and its unknown fields `ufWire` at its schema: no record of a declared field) at a content whose model is
`m`, with a header. -/
def leaseLeasesRespSend (l : Loc) (m : LeaseLeasesRespM) : IProp GF :=
  iprop(∃ c : EtcdPb.LeaseLeasesRespC, EtcdPb.leaseLeasesRespRoC l c ∗
    ⌜leaseLeasesRespToM c = m ∧ c.header.isSome = true⌝)

instance leaseLeasesRespSend_persistent (l : Loc) (m : LeaseLeasesRespM) :
    Persistent (leaseLeasesRespSend (GF := GF) l m) := by
  unfold leaseLeasesRespSend; infer_instance

/-- **A `*pb.LeaseLeasesResponse`** on the wire: the sender's frozen (`leaseLeasesRespSend`), the receiver's
decoded copy field by field (`leaseLeasesRespMsg`). Until 2026-12-05 both were `leaseLeasesRespMsg`, which pinned
no level's unknown fields (F10, `notes/axiom-review/lease-reply-models.md`; #81 (b), ledger 2026-12-05). -/
def pbLeaseLeasesResponse : ProtoMsg GF where
  ty := etcdserverpb.LeaseLeasesResponse.ty
  M := LeaseLeasesRespM
  tree := leaseLeasesRespTree
  send := leaseLeasesRespSend
  recv := leaseLeasesRespMsg
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseLeasesResponse))
  own l := iprop(∃ v : etcdserverpb.LeaseLeasesResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- `pbLeaseLeasesResponse`: a type etcd's log interceptor does not read. -/
theorem pbLeaseLeasesResponse_notKv : ¬ kvRespTy (pbLeaseLeasesResponse (GF := GF)).ty := by
  simp [kvRespTy, pbLeaseLeasesResponse, etcdserverpb.LeaseLeasesResponse.ty, etcdserverpb.RangeResponse.ty,
    etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]

/-- **What a unary `LeaseTimeToLive` call returns** to the client (as `leaseGrantCallOut`). -/
def leaseTTLCallOut (Q : LeaseTTLRespM → IProp GF) (resp : Loc) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : LeaseTTLRespM, leaseTTLRespMsg resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err))

/-- **What a unary `LeaseLeases` call returns** to the client (as `leaseGrantCallOut`). -/
def leaseLeasesCallOut (Q : LeaseLeasesRespM → IProp GF) (resp : Loc) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : LeaseLeasesRespM, leaseLeasesRespMsg resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err))

/-! ## The lease options (`op.go`'s `LeaseOption`) -/

/-- **The `LeaseOption` `f` sets `attachedKeys` by `g`** (`WithAttachedKeys`: `fun _ => true`), as
`optSpec` for the KV's `OpOption`s: on a `*LeaseOp` it changes nothing else. -/
def leaseOptSpec (f : GoFunc) (g : Bool → Bool) : IProp GF :=
  iprop(□ ∀ (p : Loc) (op : go_etcd_io.etcd.client.v3.LeaseOp),
    {{ p ↦ op }} (App (Val #f) (Val #p))
    {{ RET #(); p ↦ { op with attachedKeys' := g op.attachedKeys' } }})

instance leaseOptSpec_persistent (f : GoFunc) (g : Bool → Bool) :
    Persistent (leaseOptSpec (GF := GF) f g) := by
  unfold leaseOptSpec; infer_instance

/-- **The options' slice `sl`** (read-only), the `i`th meeting `leaseOptSpec` at `gs[i]` (as
`optsAt`). -/
def leaseOptsAt (sl : GoSlice) (gs : List (Bool → Bool)) : IProp GF :=
  iprop(∃ fs : List GoFunc, sl ↦*□ fs ∗ ⌜fs.length = gs.length⌝ ∗
    □ ∀ (i : Nat) (f : GoFunc) (g : Bool → Bool), ⌜fs[i]? = some f⌝ -∗ ⌜gs[i]? = some g⌝ -∗
      leaseOptSpec f g)

instance leaseOptsAt_persistent (sl : GoSlice) (gs : List (Bool → Bool)) :
    Persistent (leaseOptsAt (GF := GF) sl gs) := by
  unfold leaseOptsAt; infer_instance

end defs

/-- The `attachedKeys` the options `gs` leave, from `b`: in order (`applyOpts`). -/
def leaseKeysFold (gs : List (Bool → Bool)) (b : Bool) : Bool := gs.foldl (fun b g => g b) b

/-! ## etcd's specs of the `Lease` service's reads -/

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

end specs

section specsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's spec of `LeaseTimeToLive`** (see the file header): the reply is about the lease the
request asks about. The weakest spec `leasekv` needs: nothing of the header, `TTL` or `GrantedTTL`
(the server's answer, `v3rpc.leaseTTLOut`, gives more; a stronger spec of the method can be
registered beside it). -/
def etcdLeaseTTLSpecW : w64 × Bool → (LeaseTTLRespM → IProp GF) → IProp GF :=
  fun (req : w64 × Bool) (Φ : LeaseTTLRespM → IProp GF) =>
    iprop(∀ m : LeaseTTLRespM, ⌜m.id = req.1⌝ -∗ Φ m)

end specsHF

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]


/-- **`etcdLeaseTTLSpecW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the spec
is `etcdLeaseTTLSpecW`, over the models alone, what a service table holds; this is its form at the
message types). -/
def etcdLeaseTTLSpec :
    GrpcSpec (GF := GF) pbLeaseTimeToLiveRequest pbLeaseTimeToLiveResponse :=
  etcdLeaseTTLSpecW

end specs

section specsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's old spec of `LeaseLeases`**: the reply lists no lease twice. Since the lease-grant
review's S6 (2026-11-02) a corollary of the contract `etcdLeaseLeasesSpec`
(`client/v3/InvLeaseGrant.lean`, which also lists the caller's grants: `isGrpcRpc_leaseLeases_any`);
kept for its callers. The weakest spec `leasekv`
needs: nothing of which leases (the server's answer, `v3rpc.leaseLeasesOut`, gives the lessor's at an
index of its history). -/
def etcdLeaseLeasesSpecAnyW : Unit → (LeaseLeasesRespM → IProp GF) → IProp GF :=
  fun (_ : Unit) (Φ : LeaseLeasesRespM → IProp GF) =>
    iprop(∀ m : LeaseLeasesRespM, ⌜m.ids.Nodup⌝ -∗ Φ m)

end specsHF

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]


/-- **`etcdLeaseLeasesSpecAnyW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the
spec is `etcdLeaseLeasesSpecAnyW`, over the models alone, what a service table holds; this is its
form at the message types). -/
def etcdLeaseLeasesSpecAny :
    GrpcSpec (GF := GF) pbLeaseLeasesRequest pbLeaseLeasesResponse :=
  etcdLeaseLeasesSpecAnyW

namespace client

/-- **etcd's lease reads registered at `addr`** (persistent): what `examples/etcd/lease`'s client
calls. -/
def etcdLeaseReadAt (addr : GoString) : IProp GF :=
  iprop(isGrpcRpc addr go!"/etcdserverpb.Lease/LeaseTimeToLive" etcdLeaseTTLSpec ∗
    isGrpcRpc addr go!"/etcdserverpb.Lease/LeaseLeases" etcdLeaseLeasesSpecAny)

instance etcdLeaseReadAt_persistent (addr : GoString) :
    Persistent (etcdLeaseReadAt (GF := GF) addr) := by
  unfold etcdLeaseReadAt; infer_instance

end client

end specs

end EtcdGrove
end Perennial
