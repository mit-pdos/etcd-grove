/-
The gRPC KV service's heap vocabulary (unit 1 of the request path): what the checks' and the
handlers' specs say of their requests, of the response header they fill, and of the server
they call. Lean-first (no Rocq counterpart); plan: `notes/decisions.md`, "The request path".

**The requests as the checks read them** (`reqOpIs p u`, `reqOpsIs`, `txnReqIs`, persistent):
the `*pb.RequestOp` `p` denotes the checks' `ReqOp` `u` (`Defs.lean`): not nil, its `Request`
oneof the wrapper of `u`'s kind holding a non-nil request that denotes it (`txn.rangeRequestIs`,
`putRequestIs`, `deleteRangeRequestIs`, a nested `*pb.TxnRequest` recursively), or `nil` for
`ReqOp.empty`. A `nil` `*pb.RequestOp` or a wrapper holding a `nil` request is left out: the
checks dereference both (`u.Request`, `r.Key`), and protobuf-go never decodes either. As the
txn package's `requestOpIs`, but keeping a put's value and lease (what `checkPutRequest`
reads) and the empty oneof (what `checkRequestOp` rejects); `reqOpsIs_requestOpsIs`
(`CheckLemmas.lean`) gives the txn package's predicate of a request whose operations are all
non-empty. **Off the wire** (`reqOpsWire`, `txnReqWire`): every delete's `RangeEnd` is `nil` or
not empty, as protobuf-go decodes it; `checkIntervals` reads an empty one as a point
(`len == 0`), the model (`txn.rangeEndOf`, as mvcc) an empty non-`nil` one as no upper bound, so
`checkIntervals`' spec takes it.

**The response header** (`hdrW`, `hdrRevIn`, `hdrRevOut`, `hdrFilled`): `header.fill(rh)`
writes `rh`'s `ClusterId`, `MemberId`, `RaftTerm` and `LeaderId` (owned: `hdrW`), and its
`Revision` only when it is `0`, from `rev()`: so the revision is either read-only and not `0`
(the server's responses: `txn.putResponseIs` and the others hold it read-only, and every
successful response has a revision of at least `1`, `notes/STATUS.md`, unit 0's suspect 4) or
owned, with what `rev()` needs (`R`).

**The header** (`hdrIs hp s A cid mid`): the `header` at `hp` (read-only): the cluster and
member ids it was built with, `sg` the server `s` (`raftStatusOk s`: its `Term` and `Leader`
return), `rev` a closure returning the server's KV revision (with `A.revR`).

**The server, as the handlers call it** (`raftKV s A`, persistent): the triples of
`*EtcdServer`'s `Range`, `Put`, `DeleteRange`, `Txn` (the `RaftKV` methods the handlers call:
`isRaftKV`'s), `KV` (its `Rev`), `Cluster` (its `ID`), `MemberID`, `Term`, `Leader`, over
**parameters** `A : KVAns GF` that units 2 and 3 instantiate: what a call needs (`A.call ctx`:
the context, the per-request resources such as an id credit), what a successful answer holds
(`A.ok q resp h r`: the request `q`, the response `resp`, its header `h` and revision `r`), what
an error is (`A.err q err`), what `Rev()` needs (`A.revR`). The triples' fixed part is what the
handlers need: a request that passed its check (`rangeReqOk`, ..., `txnReqOk` and
`intervalsOk` of both branches), and an answer that is either a non-nil response whose header
the handler can fill (`kvAnswer`: `hdrW`, `hdrRevIn`) or a `nil` response with an error
`togRPCError` can take (`srvErrIs`: not nil, in an error tree for every target as the apply
package's `applyErrIs`, a safe map key, an `Error()` that returns).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
-- `InvServer`'s high-priority `TypeRepr` of `EtcdServer`: without it `NewKVServer` finds
-- `TypeRepr` through `EtcdServer`'s `IntoValTyped`, which reaches the `sorry` instances of its
-- axiomatized field types (`InvRequest` imported it through `InvApplier` before unit 2).
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ErrMsg
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.RecvLimit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.IrrDepth
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqFrozen

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

/-! ## Pure: the checks' outcomes the specs name -/

/-- `checkRangeStreamRequest` past `checkRangeRequest`: the default sort (`txn.IsDefaultOrdering`:
no order, or ascending by key) and no revision filter (`txn.HasRevisionFilters`). -/
def streamOk (o : OpFull) : Prop :=
  (o.sortOrder = W64 0 ∨ (o.sortTarget = W64 0 ∧ o.sortOrder = W64 1)) ∧
    txn.hasRevFilters o = false

/-- **What `kvServer.Txn` checks**, in order: `checkTxnRequest` at the budget `n`, then
`checkIntervals` of `Success`, then of `Failure` (`ErrGRPCDuplicateKey`): the first error. -/
def txnAllCheck (n : Int) (cs : List CmpModel) (ts es : List ReqOp) : Option CheckErr :=
  match txnCheck n cs ts es with
  | some e => some e
  | none =>
    match ivCheck ts, ivCheck es with
    | some _, some _ => none
    | _, _ => some .duplicateKey

/-- **The transaction model of a checked transaction request** (`none` if an operation is
empty: the check rejects it; moved from `ServerKV.lean` on 2026-10-31 for `kvTxnOk`). -/
def txnModelOf (cs : List CmpModel) (ts es : List ReqOp) : Option TxnModel :=
  match ReqOp.toTxnOps ts, ReqOp.toTxnOps es with
  | some ts', some es' => some { cmps := cs, thenOps := ts', elseOps := es' }
  | _, _ => none

mutual
/-- **Every put of a request operation, at any depth, names the lease `0` under `IgnoreLease`**
(`txn.putWireOk`: what `checkPutRequest` checks, `key.go:189`). -/
def ReqOp.wireOk : ReqOp → Prop
  | .put o => txn.putWireOk o
  | .txn _ ts es => ReqOp.opsWireOk ts ∧ ReqOp.opsWireOk es
  | _ => True

/-- Every request operation `wireOk`. -/
def ReqOp.opsWireOk : List ReqOp → Prop
  | [] => True
  | u :: us => u.wireOk ∧ ReqOp.opsWireOk us
end

section srvM
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- `*EtcdServer` `s`'s method `m`. -/
abbrev srvM (s : Loc) (m : GoString) : val :=
  #(methods (go.GoType.PointerType EtcdServer.ty) m #s)

end srvM

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ## The requests -/

mutual
/-- **The `*pb.RequestOp` `p` denotes the checked operation `u`** (read-only; see the file
header). -/
def reqOpIs (p : Loc) : ReqOp → IProp GF
  | .range o => iprop(□ (⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestRange.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestRange go!"RequestRange" w ↦□ r ∗
      txn.rangeRequestIs r o))
  | .put o => iprop(□ (⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestPut go!"RequestPut" w ↦□ r ∗
      txn.putRequestIs r o))
  | .delete o => iprop(□ (⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestDeleteRange.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestDeleteRange go!"RequestDeleteRange" w ↦□ r ∗
      txn.deleteRangeRequestIs r o))
  | .txn cs ts es => iprop(□ (⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestTxn.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestTxn go!"RequestTxn" w ↦□ r ∗ ⌜r ≠ null⌝ ∗
      ∃ (csl ssl fsl : GoSlice) (cps sps fps : List Loc),
        structFieldRef etcdserverpb.TxnRequest go!"Compare" r ↦□ csl ∗ csl ↦*□ cps ∗
        txn.comparesIs cps cs ∗
        structFieldRef etcdserverpb.TxnRequest go!"Success" r ↦□ ssl ∗ ssl ↦*□ sps ∗
        reqOpsIs sps ts ∗
        structFieldRef etcdserverpb.TxnRequest go!"Failure" r ↦□ fsl ∗ fsl ↦*□ fps ∗
        reqOpsIs fps es))
  | .empty => iprop(□ (⌜p ≠ null⌝ ∗
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□ (GoInterface.nil : GoInterface)))

/-- The `*pb.RequestOp`s `ps` denote, in order, the checked operations `us`. -/
def reqOpsIs : List Loc → List ReqOp → IProp GF
  | [], [] => iprop(True)
  | p :: ps, u :: us => iprop(reqOpIs p u ∗ reqOpsIs ps us)
  | _, _ => iprop(False)
end

instance reqOpIs_persistent (p : Loc) (u : ReqOp) : Persistent (reqOpIs (GF := GF) p u) := by
  cases u <;> unfold reqOpIs <;> infer_instance

instance reqOpsIs_persistent (ps : List Loc) (us : List ReqOp) :
    Persistent (reqOpsIs (GF := GF) ps us) := by
  induction us generalizing ps with
  | nil => cases ps <;> unfold reqOpsIs <;> infer_instance
  | cons u us ih => cases ps <;> unfold reqOpsIs <;> infer_instance

/-- **The `*pb.TxnRequest` `rt`** (not nil, read-only): its comparisons denote `cs`, its
`Success` and `Failure` operations the checked `ts` and `es`. -/
def txnReqIs (rt : Loc) (cs : List CmpModel) (ts es : List ReqOp) : IProp GF :=
  iprop(⌜rt ≠ null⌝ ∗ ∃ (csl ssl fsl : GoSlice) (cps sps fps : List Loc),
    structFieldRef etcdserverpb.TxnRequest go!"Compare" rt ↦□ csl ∗ csl ↦*□ cps ∗
    txn.comparesIs cps cs ∗
    structFieldRef etcdserverpb.TxnRequest go!"Success" rt ↦□ ssl ∗ ssl ↦*□ sps ∗
    reqOpsIs sps ts ∗
    structFieldRef etcdserverpb.TxnRequest go!"Failure" rt ↦□ fsl ∗ fsl ↦*□ fps ∗
    reqOpsIs fps es)

instance txnReqIs_persistent (rt : Loc) (cs : List CmpModel) (ts es : List ReqOp) :
    Persistent (txnReqIs (GF := GF) rt cs ts es) := by
  unfold txnReqIs; infer_instance

/-- **The `*pb.TxnRequest` `rt` with its unknown fields at every level** (read-only): `txnReqIs`, and
each level's `unknownFields` (the request's, each comparison's and each operation's, nested
transactions included: `EtcdPb.txnReqUfRo`, at some content), which the server's raft request
marshals (`proto.MarshalIRR`'s pre). -/
def txnReqIsU (rt : Loc) (cs : List CmpModel) (ts es : List ReqOp) : IProp GF :=
  iprop(txnReqIs rt cs ts es ∗ ∃ c : EtcdPb.TxnReqC, EtcdPb.txnReqUfRo rt c)

instance txnReqIsU_persistent (rt : Loc) (cs : List CmpModel) (ts es : List ReqOp) :
    Persistent (txnReqIsU (GF := GF) rt cs ts es) := by
  unfold txnReqIsU; infer_instance

theorem txnReqIsU_base (rt : Loc) (cs : List CmpModel) (ts es : List ReqOp) :
    txnReqIsU (GF := GF) rt cs ts es ⊢ txnReqIs rt cs ts es := by
  unfold txnReqIsU; iintro ⟨H, -⟩; iexact H

/-- **What `proto.Marshal` needs of the `*pb.TxnRequest` `rt` besides its fields** (2026-12-23, #91): the codec's
frozen message at every level (`EtcdPb.txnReqRoC`: the hidden cells in protobuf's invariant, the unknown fields
valid), whose content holds the request's transaction (`txnCOk`). The content is constrained only when the request
has a model (every operation has its request) and its puts' lease flags are ones `checkPutRequest` accepts: the
handler takes a request before its checks, which refuse the others. Its encoded size is below `EtcdPb.reqSizeMax`
(landing B1, 2026-12-23: a real restriction, `reqSizeMax`'s docstring; a request gRPC delivered is below `grpcMsgMax`). -/
def txnReqHidden (rt : Loc) (cs : List CmpModel) (ts es : List ReqOp) : IProp GF :=
  iprop(∃ c : EtcdPb.TxnReqC, EtcdPb.txnReqRoC rt c ∗
    ⌜(∀ t, txnModelOf cs ts es = some t → ReqOp.opsWireOk ts ∧ ReqOp.opsWireOk es → txnCOk c t) ∧
      EtcdPb.txnReqSize c < EtcdPb.reqSizeMax⌝)

instance txnReqHidden_persistent (rt : Loc) (cs : List CmpModel) (ts es : List ReqOp) :
    Persistent (txnReqHidden (GF := GF) rt cs ts es) := by
  unfold txnReqHidden; infer_instance

mutual
/-- **The deletes' range ends are as decoded from the wire** (persistent): every delete of the
operation `u` at `p` (at any depth) has a `RangeEnd` that is `nil` or not empty. Protobuf-go
decodes an empty `bytes` field as `nil`; an empty non-`nil` `RangeEnd` (built in memory) denotes
`[0]` (`txn.rangeEndOf`, as mvcc reads it) but `checkIntervals` reads it as a point (`len == 0`),
so without this `ivCheck`'s `delIvl` would not be the code's interval. Stated over the fields'
points-tos (whatever they hold), as a wand, so that it composes with `reqOpIs`. -/
def reqOpWire (p : Loc) : ReqOp → IProp GF
  | .delete _ => iprop(□ ∀ (w r : Loc) (esl : GoSlice),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestDeleteRange.ty) #w :
          GoInterface) -∗
      structFieldRef etcdserverpb.RequestOp_RequestDeleteRange go!"RequestDeleteRange" w ↦□ r -∗
      structFieldRef etcdserverpb.DeleteRangeRequest go!"RangeEnd" r ↦□ esl -∗
      ⌜esl = slice.nil ∨ esl.len ≠ W64 0⌝)
  | .txn _ ts es => iprop(□ ∀ (w r : Loc) (ssl fsl : GoSlice) (sps fps : List Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestTxn.ty) #w :
          GoInterface) -∗
      structFieldRef etcdserverpb.RequestOp_RequestTxn go!"RequestTxn" w ↦□ r -∗
      structFieldRef etcdserverpb.TxnRequest go!"Success" r ↦□ ssl -∗ ssl ↦*□ sps -∗
      structFieldRef etcdserverpb.TxnRequest go!"Failure" r ↦□ fsl -∗ fsl ↦*□ fps -∗
      reqOpsWire sps ts ∗ reqOpsWire fps es)
  | _ => iprop(True)

/-- `reqOpWire` of each operation. -/
def reqOpsWire : List Loc → List ReqOp → IProp GF
  | [], [] => iprop(True)
  | p :: ps, u :: us => iprop(reqOpWire p u ∗ reqOpsWire ps us)
  | _, _ => iprop(True)
end

instance reqOpWire_persistent (p : Loc) (u : ReqOp) : Persistent (reqOpWire (GF := GF) p u) := by
  cases u <;> unfold reqOpWire <;> infer_instance

instance reqOpsWire_persistent (ps : List Loc) (us : List ReqOp) :
    Persistent (reqOpsWire (GF := GF) ps us) := by
  induction us generalizing ps with
  | nil => cases ps <;> unfold reqOpsWire <;> infer_instance
  | cons u us ih => cases ps <;> unfold reqOpsWire <;> infer_instance

/-- **The transaction `rt`'s deletes are as decoded from the wire** (`reqOpsWire`, what
`checkIntervals` needs: a delete's `RangeEnd` is `nil` or not empty), in both branches, and
fewer than `2^63` in each branch, at every depth (`delCount`: what keeps `checkIntervals`'s
interval tree below its count bound; a decoded request is a tree, each delete at least a byte of
the message, a Go slice; nothing else bounds them, as a request built in memory may share a
nested transaction between branches, so that its unfolded size is exponential in its depth). -/
def txnReqWire (rt : Loc) (ts es : List ReqOp) : IProp GF :=
  iprop(⌜delCount ts < 2 ^ 63 ∧ delCount es < 2 ^ 63⌝ ∗ □ ∀ (ssl fsl : GoSlice) (sps fps : List Loc),
    structFieldRef etcdserverpb.TxnRequest go!"Success" rt ↦□ ssl -∗ ssl ↦*□ sps -∗
    structFieldRef etcdserverpb.TxnRequest go!"Failure" rt ↦□ fsl -∗ fsl ↦*□ fps -∗
    reqOpsWire sps ts ∗ reqOpsWire fps es)

instance txnReqWire_persistent (rt : Loc) (ts es : List ReqOp) :
    Persistent (txnReqWire (GF := GF) rt ts es) := by
  unfold txnReqWire; infer_instance

/-! ## The errors -/

/-- **An error that matches no context error, as `errors.Is` sees it** (persistent; #101 item 7, ledger
2026-12-21 "stream context (2)"). Invariant: at `context.Canceled`'s value and at
`context.DeadlineExceeded`'s, the error is in an error tree (`errors.noMatchTree`) in which no error is the
target or answers `Is` with `true`, typed as `errors.Is` needs at that target (`TreeTyped` at `Canceled`'s
pointer, `deTyped` at `deadlineExceededError{}`). So `errors.Is(err, context.Canceled)` and
`errors.Is(err, context.DeadlineExceeded)` answer `false`: the two calls `togRPCError` makes, which then
never passes the error through. `notCtxTree` without its node facts (`ctxFreeNode`):
`notCtxTree_ctxNoMatch`. A stream context's no-leader error (`rpctypes.ErrGRPCNoLeader`, a `*status.Error`)
and its `%w` wraps have it, and no exact tree at every target (`applyErrIs`). -/
def ctxNoMatch (err : GoInterface) : IProp GF :=
  iprop((□ ∀ c : GoInterface, globalAddr _root_.Perennial.context.Canceled ↦□ c -∗
      errors.noMatchTree (GF := GF) (fun S => _root_.Perennial.errors.TreeTyped S c)
        (fun _ => iprop(True)) err c) ∗
    (□ ∀ d : GoInterface, globalAddr _root_.Perennial.context.DeadlineExceeded ↦□ d -∗
      errors.noMatchTree (GF := GF) deTyped (fun _ => iprop(True)) err d))

instance ctxNoMatch_persistent (err : GoInterface) : Persistent (ctxNoMatch (GF := GF) err) := by
  unfold ctxNoMatch; infer_instance

open Iris.ProofMode in
/-- An error of `notCtxTree` matches no context error. -/
theorem notCtxTree_ctxNoMatch (err : GoInterface) : notCtxTree (GF := GF) err ⊢ ctxNoMatch err := by
  iintro #H
  iunfold notCtxTree at H
  icases H with ⟨#Hc, #Hd⟩
  iunfold ctxNoMatch
  isplitl
  · iintro !> %c #Hv
    ihave #Hn := Hc $$ %c Hv
    iunfold errors.noMatchTree at Hn
    icases Hn with ⟨%S, %M, #Ht, %HS, -⟩
    iunfold errors.noMatchTree
    iexists S, M
    iframe Ht
    isplitl
    · ipureintro; exact HS
    · iintro !> %ii -; itrivial
  · iintro !> %d #Hv
    ihave #Hn := Hd $$ %d Hv
    iunfold errors.noMatchTree at Hn
    icases Hn with ⟨%S, %M, #Ht, %HS, -⟩
    iunfold errors.noMatchTree
    iexists S, M
    iframe Ht
    isplitl
    · ipureintro; exact HS
    · iintro !> %ii -; itrivial

/-- **An error `togRPCError` can take** (persistent): not nil, in an error tree for every
target (`applyErrIs`: what `errors.Is` needs; or, #101 item 7, ledger 2026-12-21 "stream context (2)",
in trees at the two context errors' values only, matching neither, `ctxNoMatch`: what `togRPCError`'s two
`errors.Is` calls need), a key of the error map (`errKeyOk`: a pointer
error, `errKeyOk_ptr`, `deadlineExceededError{}` or an `InvalidCostError`, whose `==` with the
map's keys is equality, `v3rpc.wp_errMap_lookup2_at`; until ctx-leaf-fix, 2026-11-25, a
`SafeMapKey` at Perennial's interface keys; `applyErrIs` gives all of it,
`srvErrIs_of_applyErrIs`), and its
`Error()` returns (the message of `status.Error(codes.Unknown, err.Error())`). -/
def srvErrIs (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil⌝ ∗ (applyErrIs err ∨ ctxNoMatch err) ∗ ⌜errKeyOk err⌝ ∗
    ∃ ei : GoInterfaceOk, ⌜err = GoInterface.ok ei⌝ ∗
      {{ True }} (App (Val #(methods ei.ty go!"Error" ei.v)) (Val #()))
      {{ (msg : GoString), RET #msg; True }})

instance srvErrIs_persistent (err : GoInterface) : Persistent (srvErrIs (GF := GF) err) := by
  unfold srvErrIs; infer_instance

open Iris.ProofMode in
/-- **An error `togRPCError` can take, from the apply package's facts** (moved from `ServerKV.lean`, 2026-12-21, for `StreamErr.lean`): a non-nil error with
`applyErrIs` (its tree, a safe map key, an `Error()` that returns). -/
theorem srvErrIs_of_applyErrIs (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    applyErrIs (GF := GF) err ⊢ srvErrIs err := by
  iintro #H
  iunfold srvErrIs
  isplitr
  · ipureintro; exact hne
  isplitr
  · ileft; iexact H
  ihave #Hkm : iprop(errKeyMsg err) $$ []
  · iunfold applyErrIs at H; icases H with ⟨-, #Hkm, -⟩; iexact Hkm
  iunfold errKeyMsg at Hkm
  icases Hkm with (%Hn | ⟨%Hsafe, %ei, %Hei, #Hm⟩)
  · exact absurd Hn hne
  isplitr
  · ipureintro; exact Hsafe
  iexists ei
  isplitr
  · ipureintro; exact Hei
  iapply errMsgOk_triple $$ Hm

-- `errMsgP` (moved to `etcdserver/ErrMsg.lean`, auth-mediation M2, 2026-11-20)

open Iris.ProofMode in
theorem errMsgP_of_srvErrIs (err : GoInterface) :
    srvErrIs (GF := GF) err ⊢ errMsgP err (fun _ => True) := by
  iintro #Hs
  iunfold srvErrIs at Hs
  icases Hs with ⟨-, -, -, %ei, %Hei, #HM⟩
  iunfold errMsgP
  iexists ei
  isplitr
  · ipureintro; exact Hei
  iintro %Φ !> - HΦ
  iapply HM $$ []
  · itrivial
  inext
  iintro %msg -
  iapply HΦ
  ipureintro; trivial

open Iris.ProofMode in
/-- `errMsgP_of_srvErrIs` at any `P` that always holds (a `KVAns`'s default `errP`). -/
theorem errMsgP_of_srvErrIs_of (err : GoInterface) (P : GoString → Prop) (hP : ∀ m, P m) :
    srvErrIs (GF := GF) err ⊢ errMsgP err P := by
  iintro #Hs
  iunfold srvErrIs at Hs
  icases Hs with ⟨-, -, -, %ei, %Hei, #HM⟩
  iunfold errMsgP
  iexists ei
  isplitr
  · ipureintro; exact Hei
  iintro %Φ !> - HΦ
  iapply HM $$ []
  · itrivial
  inext
  iintro %msg -
  iapply HΦ
  ipureintro; exact hP msg

open Iris.ProofMode in
/-- `errMsgP` is monotone in its property. -/
theorem errMsgP_mono (err : GoInterface) (P P' : GoString → Prop) (hP : ∀ m, P m → P' m) :
    errMsgP (GF := GF) err P ⊢ errMsgP err P' := by
  iintro #Hs
  iunfold errMsgP at Hs
  icases Hs with ⟨%ei, %Hei, #HM⟩
  iunfold errMsgP
  iexists ei
  isplitr
  · ipureintro; exact Hei
  iintro %Φ !> - HΦ
  iapply HM $$ []
  · itrivial
  inext
  iintro %msg %Hm
  iapply HΦ
  ipureintro; exact hP msg Hm

/-- **`err.Error()` returns a message with `P`, if `err` is no key of `togRPCError`'s map**
(persistent; kvscw, #84, 2026-12-05): what `togRPCError` needs of its argument's message, which it
reads only in its fallback (`status.Error(codes.Unknown, err.Error())`, for an error the map does
not have), so that the description `grpcErrOut`'s fallback records is the error's own message. The
map's keys include the values of `grpcErrKeyGlobals` (`grpcErrMap`), so an error that is the value
of one of them never reaches the fallback: the premise. (A KV error answer may be
`errors.ErrKeyNotFound` itself, whose message is the key-not-found refusal's description; it is a
key, so `KVAns.errP` can exclude the KV refusals' descriptions.) -/
def errMsgUnlisted (err : GoInterface) (P : GoString → Prop) : IProp GF :=
  iprop(□ ((∀ g : GoString,
      ⌜g ∈ go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals⌝ →
        (globalAddr g ↦□ err : IProp GF) -∗ False) -∗ errMsgP err P))

instance errMsgUnlisted_persistent (err : GoInterface) (P : GoString → Prop) :
    Persistent (errMsgUnlisted (GF := GF) err P) := by
  unfold errMsgUnlisted; infer_instance

open Iris.ProofMode in
theorem errMsgUnlisted_of_errMsgP (err : GoInterface) (P : GoString → Prop) :
    errMsgP (GF := GF) err P ⊢ errMsgUnlisted err P := by
  iintro #H
  iunfold errMsgUnlisted
  iintro !> -
  iexact H

open Iris.ProofMode in
/-- `errMsgUnlisted` is monotone in its property. -/
theorem errMsgUnlisted_mono (err : GoInterface) (P P' : GoString → Prop) (hP : ∀ m, P m → P' m) :
    errMsgUnlisted (GF := GF) err P ⊢ errMsgUnlisted err P' := by
  iintro #H
  iunfold errMsgUnlisted at H
  iunfold errMsgUnlisted
  iintro !> Hn
  iapply errMsgP_mono err P P' hP
  iapply H $$ Hn

/-- `errMsgUnlisted` of an error `togRPCError` can take, at a property that always holds. -/
theorem errMsgUnlisted_of_srvErrIs_of (err : GoInterface) (P : GoString → Prop) (hP : ∀ m, P m) :
    srvErrIs (GF := GF) err ⊢ errMsgUnlisted err P :=
  (errMsgP_of_srvErrIs_of err P hP).trans (errMsgUnlisted_of_errMsgP err P)

open Iris.ProofMode in
/-- An error that is the value of a variable of `grpcErrKeyGlobals` has `errMsgUnlisted` at any
property (its premise fails). -/
theorem errMsgUnlisted_of_listed (g : GoString) (err : GoInterface) (P : GoString → Prop)
    (hg : g ∈ go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrKeyGlobals) :
    (globalAddr g ↦□ err : IProp GF) ⊢ errMsgUnlisted err P := by
  iintro #Hg
  iunfold errMsgUnlisted
  iintro !> Hn
  iexfalso
  iapply Hn $$ %g %hg Hg

/-- **Why `togRPCError` passed `err` through** (persistent; k8s etcd3 7c-2 part 2, G1-a′): its
`errors.Is` checks said `err` is (wraps) `context.Canceled` or `DeadlineExceeded`; for a leaf
without an `Is` method (an error tree of itself alone) that is: `err` is one of the two values. -/
def ctxPassed (err : GoInterface) : IProp GF :=
  iprop(□ ∀ ei : GoInterfaceOk,
    ⌜err = GoInterface.ok ei ∧ _root_.Perennial.errors.isLeafError ei ∧
      methodSet ei.ty !! go!"Is" ≠ some (go.Signature [go.error] false [go.bool])⌝ -∗
    ((globalAddr _root_.Perennial.context.Canceled ↦□ err : IProp GF) ∨
      (globalAddr _root_.Perennial.context.DeadlineExceeded ↦□ err : IProp GF)))

instance ctxPassed_persistent (err : GoInterface) : Persistent (ctxPassed (GF := GF) err) := by
  unfold ctxPassed; infer_instance

/-- **What `togRPCError` made of `err`** (persistent; k8s etcd3 7c-2): at the error map `M`
(`grpcErrMap`'s pieces, with mvcc's two read errors `kf` and `kc`), `err` itself (a context error,
which grpc's server converts; why, `ctxPassed`: k8s etcd3 7c-2 part 2, G1-a′), the map's value at
`err`, or, for an error the map does not have, an error whose description has `P`
(`status.Error(codes.Unknown, err.Error())`, of description `err.Error()`: `errMsgP err P`; errdesc
stage 2b, 2026-11-21: some description `m`, `descIs e m`, until then the pure `errDesc e`).
(kvscw, #84, 2026-12-05) Passed through only if not `L`, the caller's pure hint, of which
`togRPCError` was given that `err` is then no context error (`notCtxTree`): protobuf's marshal
errors, which are no leaves, so that `ctxPassed` says nothing of them. -/
def grpcErrOut (P : GoString → Prop) (err e : GoInterface) (L : Prop := False) : IProp GF :=
  iprop(∃ (mp : Loc) (M : GMap GoInterface GoInterface) (kf kc ka : GoInterface),
    globalAddr go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.toGRPCErrorMap ↦□ mp ∗
    (letI := EtcdGrove.v3rpc.errKeys; (mp ↦$□ M : IProp GF)) ∗
    globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev ↦□ kf ∗
    globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted ↦□ kc ∗
    go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrMapOk M kf kc ∗
    globalAddr go_etcd_io.etcd.server.v3.auth.ErrAuthNotEnabled ↦□ ka ∗
    go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrMapAuthOk M kf kc ka ∗
    ((⌜e = err⌝ ∗ ctxPassed err ∗ ⌜¬ L⌝) ∨ ⌜M !! err = some e⌝ ∨
      (⌜M !! err = none⌝ ∗ ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs e m ∗ ⌜P m⌝)))

instance grpcErrOut_persistent (P : GoString → Prop) (err e : GoInterface) (L : Prop) :
    Persistent (grpcErrOut (GF := GF) P err e L) := by
  unfold grpcErrOut; infer_instance

/-- **`err` is none of the three auth errors whose gRPC errors are refusals** (persistent; #84 (ii)
step 2a, 2026-12-05; `authRefusalKeys`): what `togRPCError`'s map arm needs to give no refusal. -/
def notAuthKey (err : GoInterface) : IProp GF :=
  iprop(□ ∀ (X : GoString) (k : GoInterface),
    ⌜X ∈ go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.authRefusalKeys⌝ → globalAddr X ↦□ k -∗
      ⌜k ≠ err⌝)

instance notAuthKey_persistent (err : GoInterface) : Persistent (notAuthKey (GF := GF) err) := by
  unfold notAuthKey; infer_instance

open Iris.ProofMode in
/-- **What `togRPCError` made of an error that is no auth key has no refusal's description** (#84
(ii) step 2a, 2026-12-05), when a passed-through `err` has none (`ctxPassed`: a context error) and the
fallback's message avoids them (`P`): by `grpcErrOut`'s arm, `err` itself; the map's value, which has a
refusal's description only at an auth key (`grpcErrMapOk_refusal`); or the fallback's. -/
theorem grpcErrOut_notDescIn (P : GoString → Prop) (err e : GoInterface) {L : Prop}
    (hP : ∀ m, P m → m ∉ go_etcd_io.etcd.cache.v3.refusalDescs) (hne : e ≠ GoInterface.nil) :
    grpcErrOut (GF := GF) P err e L ⊢ notAuthKey err -∗
      □ (ctxPassed err -∗ ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs err m ∗
        ⌜m ∉ go_etcd_io.etcd.cache.v3.refusalDescs⌝) -∗
      go_etcd_io.etcd.cache.v3.notDescIn go_etcd_io.etcd.cache.v3.refusalDescs e := by
  iintro #G #Hna #Hct
  iunfold grpcErrOut at G
  icases G with ⟨%mp, %M, %kf, %kc, %ka, -, -, -, -, #HM, -, -, #Hbr⟩
  iunfold go_etcd_io.etcd.cache.v3.notDescIn
  isplitr
  · ipureintro; exact hne
  icases Hbr with (⟨%Hee, #Hcp, -⟩ | %Hmap | ⟨-, %mfb, #Dfb, %Hfb⟩)
  · subst Hee
    iapply Hct $$ Hcp
  · ihave ⟨%mv, #Dv, Hr⟩ := go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrMapOk_refusal $$ HM %Hmap
    iexists mv
    iframe Dv
    icases Hr with (%Hr | ⟨%X, %HX, #Hk⟩)
    · ipureintro; exact Hr
    · iunfold notAuthKey at Hna
      ihave %Hne := Hna $$ %X %err %HX Hk
      exact absurd rfl Hne
  · iexists mfb
    iframe Dfb
    ipureintro; exact hP _ Hfb

/-- **A check's result** `err` for the outcome `c` of its pure check: `nil`, or the error the
`rpctypes` variable of `c` holds. -/
def checkRes : Option CheckErr → GoInterface → IProp GF
  | none, err => iprop(⌜err = GoInterface.nil⌝)
  | some e, err => txn.errVarIs e.var err

instance checkRes_persistent (c : Option CheckErr) (err : GoInterface) :
    Persistent (checkRes (GF := GF) c err) := by
  cases c <;> unfold checkRes <;> infer_instance

/-! ## The response header -/

/-- The fields of the `*pb.ResponseHeader` `h` that `fillWithoutRevision` writes, owned. -/
def hdrW (h : Loc) : IProp GF :=
  iprop(⌜h ≠ null⌝ ∗ ∃ (c m t l : w64),
    structFieldRef etcdserverpb.ResponseHeader go!"ClusterId" h ↦ c ∗
    structFieldRef etcdserverpb.ResponseHeader go!"MemberId" h ↦ m ∗
    structFieldRef etcdserverpb.ResponseHeader go!"RaftTerm" h ↦ t ∗
    structFieldRef etcdserverpb.ResponseHeader go!"LeaderId" h ↦ l)

/-- The header `h` filled by a `header` of the cluster `cid` and member `mid`: some raft term,
some leader (the server's view when it was asked: advisory, `header.go`). -/
def hdrFilled (h : Loc) (cid mid : w64) : IProp GF :=
  iprop(⌜h ≠ null⌝ ∗ ∃ (t l : w64),
    structFieldRef etcdserverpb.ResponseHeader go!"ClusterId" h ↦ cid ∗
    structFieldRef etcdserverpb.ResponseHeader go!"MemberId" h ↦ mid ∗
    structFieldRef etcdserverpb.ResponseHeader go!"RaftTerm" h ↦ t ∗
    structFieldRef etcdserverpb.ResponseHeader go!"LeaderId" h ↦ l)

/-- The header `h`'s revision `r` before `fill`: read-only and not `0` (`fill` keeps it), or
owned with what `rev()` needs (`R`). -/
def hdrRevIn (R : IProp GF) (h : Loc) (r : w64) : IProp GF :=
  iprop((⌜r ≠ W64 0⌝ ∗ structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ r) ∨
    (structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦ r ∗ R))

/-- The header `h`'s revision after `fill`, from `r` before: `r'`, which is `r` unless `r` was
`0` (then the KV's revision `rev()` returned). -/
def hdrRevOut (R : IProp GF) (h : Loc) (r r' : w64) : IProp GF :=
  iprop((⌜r ≠ W64 0 ∧ r' = r⌝ ∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ r) ∨
    (⌜r ≠ W64 0 → r' = r⌝ ∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦ r' ∗ R))

/-! ## The server -/

/-- **The server `s` as a `RaftStatusGetter`** (the header's `sg`): `Term` and `Leader` return
(persistent). -/
def raftStatusOk (s : Loc) : IProp GF :=
  iprop({{ True }} (App (Val (srvM s go!"Term")) (Val #())) {{ (t : w64), RET #t; True }} ∗
    {{ True }} (App (Val (srvM s go!"Leader")) (Val #())) {{ (l : w64), RET #l; True }})

instance raftStatusOk_persistent (s : Loc) : Persistent (raftStatusOk (GF := GF) s) := by
  unfold raftStatusOk; infer_instance

end defs

/-- The four KV requests the handlers pass on, as the checks read them. -/
inductive KVReq where
  | range (o : OpFull)
  | put (o : OpFull)
  | deleteRange (o : OpFull)
  | txn (cs : List CmpModel) (ts es : List ReqOp)

/-- **The parameters of the server's contract** (`raftKV`), which units 2 and 3 instantiate (see
the file header). -/
structure KVAns [GooseExts] (GF : BundledGFunctors) where
  /-- What a call needs, of its context `ctx` and per request. -/
  call : GoInterface → IProp GF
  /-- What a request must satisfy beyond its check (2026-10-12, unit 3b: the server's read-only
  transactions' gets within the txn package's model, `txn.txnGetsOk`). -/
  pre : KVReq → Prop := fun _ => True
  /-- A successful answer to `q`: the response, its header, the header's revision. -/
  ok : KVReq → Loc → Loc → w64 → IProp GF
  /-- An error answer to `q`. -/
  err : KVReq → GoInterface → IProp GF
  /-- What an error answer's `Error()` returns (k8s etcd3 7c-2 part 2, S5: what `togRPCError`'s
  fallback makes the gRPC error's description of, `grpcErrOut`). -/
  errP : KVReq → GoString → Prop := fun _ _ => True
  /-- Of which error answers the server says they are no context error (`notCtxTree`; kvscw, #84,
  2026-12-05: protobuf's marshal errors, no leaves), so that `togRPCError` never passed them through
  (`grpcErrOut`'s hint). -/
  passL : KVReq → GoInterface → Prop := fun _ _ => False
  /-- What the KV's `Rev()` needs and gives back. -/
  revR : IProp GF

section contract
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The server's answer** to `q` (`hf`: the address of the response's `Header` field): no
error and a response whose header the handler can fill, or an error `togRPCError` can take
whose `Error()` returns a message with `A.errP q` if it is no key of the error map (`errMsgUnlisted`) (and any response: the handler returns `nil`; a read-only `Txn` whose context is done returns
its partly filled response with the error, 2026-10-12, unit 3b). -/
def kvAnswer (A : KVAns GF) (q : KVReq) (hf resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil ∧ resp ≠ null⌝ ∗ ∃ (h : Loc) (r : w64),
      hf ↦□ h ∗ hdrW h ∗ hdrRevIn A.revR h r ∗ A.ok q resp h r) ∨
    (srvErrIs err ∗ □ (⌜A.passL q err⌝ -∗ notCtxTree err) ∗ errMsgUnlisted err (A.errP q) ∗
      A.err q err))

/-- **The handler's answer** to `q` past its check (`cid`, `mid`: its header's ids): the
server's answer with the header filled, or `nil` and a non-nil error: what `togRPCError` made of
the server's error answer `e` (`grpcErrOut`; k8s etcd3 7c-2 part 2, S5). -/
def kvOut (A : KVAns GF) (cid mid : w64) (q : KVReq) (hf resp : Loc) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err = GoInterface.nil ∧ resp ≠ null⌝ ∗ ∃ (h : Loc) (r r' : w64),
      hf ↦□ h ∗ hdrFilled h cid mid ∗ hdrRevOut A.revR h r r' ∗ A.ok q resp h r) ∨
    (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ ∃ e : GoInterface, ⌜e ≠ GoInterface.nil⌝ ∗ A.err q e ∗
      grpcErrOut (A.errP q) e err (A.passL q e)))

open Iris.ProofMode in
/-- **A check's error has its variable's description** (kvscw P4, #84): `rpctypesInit`'s facts
(`error.go`), `CheckErr.desc`. -/
theorem checkErr_descIs (e : CheckErr) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes ⊢
      txn.errVarIs e.var err -∗ go_etcd_io.etcd.cache.v3.descIs err e.desc := by
  iintro #Hpkg #Hv
  ihave Hri : (go_etcd_io.etcd.cache.v3.rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  iunfold txn.errVarIs at Hv
  icases Hv with ⟨%x, #Hx, %He⟩
  subst He
  icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #H0, #H1, #H2, #H3, #H4, #H5, -, #H7, -⟩
  cases e <;> simp only [CheckErr.var, CheckErr.desc]
  · icases H0 with ⟨%y, #Hy, #Dy⟩; icombine Hx Hy gives %h; rw [h]; iexact Dy
  · icases H7 with ⟨%y, #Hy, #Dy⟩; icombine Hx Hy gives %h; rw [h]; iexact Dy
  · icases H2 with ⟨%y, #Hy, #Dy⟩; icombine Hx Hy gives %h; rw [h]; iexact Dy
  · icases H3 with ⟨%y, #Hy, #Dy⟩; icombine Hx Hy gives %h; rw [h]; iexact Dy
  · icases H4 with ⟨%y, #Hy, #Dy⟩; icombine Hx Hy gives %h; rw [h]; iexact Dy
  · icases H1 with ⟨%y, #Hy, #Dy⟩; icombine Hx Hy gives %h; rw [h]; iexact Dy
  · icases H5 with ⟨%y, #Hy, #Dy⟩; icombine Hx Hy gives %h; rw [h]; iexact Dy

/-- A put's check error has no KV refusal's description (`putCheck`: empty key, value or lease
provided). -/
theorem putCheck_desc {o : OpFull} {e : CheckErr} (h : putCheck o = some e) :
    e.desc ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs := by
  have hd : ∀ e' : CheckErr, (e' = .emptyKey ∨ e' = .valueProvided ∨ e' = .leaseProvided) →
      e'.desc ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs := by
    rintro e' (rfl | rfl | rfl) <;>
      (unfold go_etcd_io.etcd.cache.v3.kvRefusalDescs go_etcd_io.etcd.cache.v3.keyNotFoundDesc
        go_etcd_io.etcd.cache.v3.dupKeyDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc CheckErr.desc; decide)
  apply hd
  unfold putCheck at h
  split at h
  · cases h; exact Or.inl rfl
  split at h
  · cases h; exact Or.inr (Or.inl rfl)
  split at h
  · cases h; exact Or.inr (Or.inr rfl)
  · cases h

/-- A handler's check error: the `rpctypes` variable of `e` holds it, no response. -/
def checkOut (e : CheckErr) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(⌜resp = null⌝ ∗ txn.errVarIs e.var err)

instance checkOut_persistent (e : CheckErr) (resp : Loc) (err : GoInterface) :
    Persistent (checkOut (GF := GF) e resp err) := by
  unfold checkOut; infer_instance

open Iris.ProofMode in
/-- The error a variable `errVarSet` holds is one grpc's `status.FromError` accepts. -/
theorem errVarIs_statusErrOk (g : GoString) (err : GoInterface) :
    go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.errVarSet (GF := GF) g ⊢
      txn.errVarIs g err -∗ go_etcd_io.etcd.cache.v3.statusErrOk err := by
  iintro #Hs #Hv
  iunfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.errVarSet at Hs
  icases Hs with ⟨%e', #He', #Hse⟩
  iunfold txn.errVarIs at Hv
  icases Hv with ⟨%e, #He, %Heq⟩
  icombine He He' gives %Hq
  subst Heq
  cases Hq
  iexact Hse

open Iris.ProofMode in
/-- **A check's error is one grpc's `status.FromError` accepts** (k8s etcd3 7c, HS-6): the
`rpctypes` variable of `e` holds a `*status.Error` (`checkErrVars`, the package's facts). -/
theorem checkErr_statusErrOk (e : CheckErr) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ⊢
      txn.errVarIs e.var err -∗ go_etcd_io.etcd.cache.v3.statusErrOk err := by
  iintro #Hpkg #Hv
  ihave Hinit : (go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.v3rpcInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨#H1, #H2, #H3, #H4, #H5, #H6, #H7⟩, -⟩
  cases e <;> simp only [CheckErr.var]
  · iapply errVarIs_statusErrOk _ err $$ H1 Hv
  · iapply errVarIs_statusErrOk _ err $$ H2 Hv
  · iapply errVarIs_statusErrOk _ err $$ H3 Hv
  · iapply errVarIs_statusErrOk _ err $$ H4 Hv
  · iapply errVarIs_statusErrOk _ err $$ H5 Hv
  · iapply errVarIs_statusErrOk _ err $$ H7 Hv
  · iapply errVarIs_statusErrOk _ err $$ H6 Hv

/-- `checkErr_statusErrOk` at `srvErrOk`, the handler contracts' (errorf-wrap). -/
theorem checkErr_srvErrOk (e : CheckErr) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ⊢
      txn.errVarIs e.var err -∗ go_etcd_io.etcd.cache.v3.srvErrOk err := by
  iintro #Hpkg #Hv
  iapply go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk
  iapply checkErr_statusErrOk e err $$ Hpkg Hv

/-- **The server's `Range`** on a checked request (one conjunct of `raftKV`). -/
def kvRangeOk (s : Loc) (A : KVAns GF) : IProp GF :=
  iprop(∀ (ctx : GoInterface) (r : Loc) (o : OpFull),
      {{ A.call ctx ∗ txn.rangeRequestIs r o ∗ (∃ rc : EtcdPb.RangeReqC, EtcdPb.rangeReqRoC r rc) ∗
          ⌜rangeReqOk o ∧ A.pre (.range o)⌝ }}
        (App (App (Val (srvM s go!"Range")) (Val #ctx)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          kvAnswer A (.range o) (structFieldRef etcdserverpb.RangeResponse go!"Header" resp)
            resp err }})

/-- **The server's `Put`** on a checked request (one conjunct of `raftKV`). -/
def kvPutOk (s : Loc) (A : KVAns GF) : IProp GF :=
  iprop(∀ (ctx : GoInterface) (r : Loc) (o : OpFull),
      {{ A.call ctx ∗ txn.putRequestIsU r o ∗ putReqMarshalOk r o ∗ ⌜putReqOk o ∧ A.pre (.put o)⌝ }}
        (App (App (Val (srvM s go!"Put")) (Val #ctx)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          kvAnswer A (.put o) (structFieldRef etcdserverpb.PutResponse go!"Header" resp)
            resp err }})

/-- **The server's `DeleteRange`** on a checked request (one conjunct of `raftKV`). -/
def kvDeleteOk (s : Loc) (A : KVAns GF) : IProp GF :=
  iprop(∀ (ctx : GoInterface) (r : Loc) (o : OpFull),
      {{ A.call ctx ∗ txn.deleteRangeRequestIsU r o ∗ delRangeReqMarshalOk r o ∗ ⌜deleteReqOk o ∧ A.pre (.deleteRange o)⌝ }}
        (App (App (Val (srvM s go!"DeleteRange")) (Val #ctx)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          kvAnswer A (.deleteRange o)
            (structFieldRef etcdserverpb.DeleteRangeResponse go!"Header" resp) resp err }})

/-- **The server's `Txn`** on a checked request (one conjunct of `raftKV`), (2026-10-31,
`issues/etcd-txn-nested-depth-apply-panic.md`) whose model is within protobuf's recursion limit
(`apply.txnDepthOk`: its `InternalRaftRequest` decodes at apply; the handler's check at a budget
within `maxTxnOpsOk` gives it, `txnDepthOk_of_check`). -/
def kvTxnOk (s : Loc) (A : KVAns GF) : IProp GF :=
  iprop(∀ (ctx : GoInterface) (r : Loc) (cs : List CmpModel) (ts es : List ReqOp) (n : Int),
      {{ A.call ctx ∗ txnReqIsU r cs ts es ∗ txnReqHidden r cs ts es ∗
          ⌜txnReqOk n cs ts es ∧
            (∀ t, txnModelOf cs ts es = some t → apply.txnDepthOk t) ∧
            intervalsOk ts ∧ intervalsOk es ∧ A.pre (.txn cs ts es)⌝ }}
        (App (App (Val (srvM s go!"Txn")) (Val #ctx)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          kvAnswer A (.txn cs ts es) (structFieldRef etcdserverpb.TxnResponse go!"Header" resp)
            resp err }})

/-- **The header's getters** (one conjunct of `raftKV`): `KV().Rev()`, `Cluster().ID()`,
`MemberID()`, `Term()`, `Leader()`. -/
def kvGetOk (s : Loc) (A : KVAns GF) : IProp GF :=
  iprop(
    {{ True }} (App (Val (srvM s go!"KV")) (Val #()))
    {{ (kv : GoInterface), RET #kv; ∃ ki : GoInterfaceOk, ⌜kv = GoInterface.ok ki⌝ ∗
        {{ A.revR }} (App (Val #(methods ki.ty go!"Rev" ki.v)) (Val #()))
        {{ (rev : w64), RET #rev; A.revR }} }} ∗
    {{ True }} (App (Val (srvM s go!"Cluster")) (Val #()))
    {{ (c : GoInterface), RET #c; ∃ ci : GoInterfaceOk, ⌜c = GoInterface.ok ci⌝ ∗
        {{ True }} (App (Val #(methods ci.ty go!"ID" ci.v)) (Val #()))
        {{ (id : w64), RET #id; True }} }} ∗
    {{ True }} (App (Val (srvM s go!"MemberID")) (Val #())) {{ (id : w64), RET #id; structFieldRef EtcdServer go!"memberID" s ↦□ id }} ∗
    raftStatusOk s)

instance kvRangeOk_persistent (s : Loc) (A : KVAns GF) : Persistent (kvRangeOk s A) := by
  unfold kvRangeOk; infer_instance
instance kvPutOk_persistent (s : Loc) (A : KVAns GF) : Persistent (kvPutOk s A) := by
  unfold kvPutOk; infer_instance
instance kvDeleteOk_persistent (s : Loc) (A : KVAns GF) : Persistent (kvDeleteOk s A) := by
  unfold kvDeleteOk; infer_instance
instance kvTxnOk_persistent (s : Loc) (A : KVAns GF) : Persistent (kvTxnOk s A) := by
  unfold kvTxnOk; infer_instance
instance kvGetOk_persistent (s : Loc) (A : KVAns GF) : Persistent (kvGetOk s A) := by
  unfold kvGetOk; infer_instance

/-- **The server `s`'s request path, as the handlers and the header call it** (persistent; see
the file header): the `RaftKV` methods (`Range`, `Put`, `DeleteRange`, `Txn`) on checked
requests, and `KV().Rev()`, `Cluster().ID()`, `MemberID()`, `Term()`, `Leader()`; one conjunct
per method (2026-10-12, unit 3a: `Put` and `DeleteRange` are proved from the server's
`EtcdServer.Put`/`DeleteRange`; unit 3b: every conjunct; since the auth component's stage 4, 2026-11-04, `ServerKVOn.lean`'s
`raftKV_of_serverM`, in either auth mode). -/
def raftKV (s : Loc) (A : KVAns GF) : IProp GF :=
  iprop(kvRangeOk s A ∗ kvPutOk s A ∗ kvDeleteOk s A ∗ kvTxnOk s A ∗ kvGetOk s A)

instance raftKV_persistent (s : Loc) (A : KVAns GF) : Persistent (raftKV s A) := by
  unfold raftKV; infer_instance

/-- **The `header` at `hp`** (read-only): built by `newHeader(s)` with the cluster id `cid` and
the member id `mid`; `sg` is `s`, `rev` the closure `s.KV().Rev()`. -/
def hdrIs (hp : Loc) (s : Loc) (A : KVAns GF) (cid mid : w64) : IProp GF :=
  iprop(∃ revf : GoFunc,
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.header go!"clusterID" hp ↦□ cid ∗
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.header go!"memberID" hp ↦□ mid ∗
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.header go!"sg" hp ↦□
      (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.header go!"rev" hp ↦□ revf ∗
    {{ A.revR }} (App (Val #revf) (Val #())) {{ (rev : w64), RET #rev; A.revR }} ∗
    raftStatusOk s)

instance hdrIs_persistent (hp s : Loc) (A : KVAns GF) (cid mid : w64) :
    Persistent (hdrIs hp s A cid mid) := by
  unfold hdrIs; infer_instance

/-- **`newHeader(s)`'s value** `hv`: the ids `cid`, `mid`, `sg` the server `s`, `rev` the
closure returning the KV's revision. -/
def hdrValIs (hv : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.header) (s : Loc)
    (A : KVAns GF) (cid mid : w64) : IProp GF :=
  iprop(⌜hv.clusterID' = cid ∧ hv.memberID' = mid ∧
      hv.sg' = (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface)⌝ ∗
    {{ A.revR }} (App (Val #hv.rev') (Val #())) {{ (rev : w64), RET #rev; A.revR }} ∗
    raftStatusOk s)

instance hdrValIs_persistent (hv : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.header)
    (s : Loc) (A : KVAns GF) (cid mid : w64) : Persistent (hdrValIs hv s A cid mid) := by
  unfold hdrValIs; infer_instance

/-- **The wrapped stream `stv`'s `Send`** (`grpc.ServerStreamingServer`, names-only): a contract,
`Ψ` of the chunk before, `Ξ` after. -/
def streamSendOk (stv : GoInterface) (Ψ : Loc → IProp GF) (Ξ : Loc → GoInterface → IProp GF) :
    IProp GF :=
  iprop(∃ si : GoInterfaceOk, ⌜stv = GoInterface.ok si⌝ ∗ ∀ resp : Loc,
    {{ Ψ resp }} (App (Val #(methods si.ty go!"Send" si.v)) (Val #resp))
    {{ (err : GoInterface), RET #err; Ξ resp err }})

instance streamSendOk_persistent (stv : GoInterface) (Ψ : Loc → IProp GF)
    (Ξ : Loc → GoInterface → IProp GF) : Persistent (streamSendOk stv Ψ Ξ) := by
  unfold streamSendOk; infer_instance

/-- **The `*kvServer` `p`** that `NewKVServer(s)` built (read-only): its header (`hdrIs`), `kv`
the server `s` (`isRaftKV`) with its contract, the transaction budget `n` (`MaxTxnOps`), within
protobuf's recursion limit (`maxTxnOpsOk`, 2026-10-31: `NewKVServer` copies it from the
configuration once). -/
def kvServerIs (p : Loc) (s : Loc) (A : KVAns GF) (cid mid n : w64) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗
    hdrIs (structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer go!"hdr" p)
      s A cid mid ∗
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer go!"kv" p ↦□
      (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer go!"maxTxnOps" p ↦□ n ∗
    ⌜maxTxnOpsOk (sint.Z n)⌝ ∗
    -- (the client's `kv.Compact`, 2026-11-01) the admin guard `aa` (`&AuthAdmin{s}`), which
    -- `Compact`'s check reads (`authAdminIs`, with the server's auth facts)
    (∃ aa : Loc, structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer go!"aa" p ↦□ aa ∗
      ⌜aa ≠ null⌝ ∗ structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthAdmin go!"ag" aa ↦□
        (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface)) ∗
    raftKV s A)

instance kvServerIs_persistent (p s : Loc) (A : KVAns GF) (cid mid n : w64) :
    Persistent (kvServerIs p s A cid mid n) := by
  unfold kvServerIs; infer_instance

open Iris.ProofMode in
/-- **The `*kvServer` at other answers** (the auth component's stage 5): its header reads the
answers only through `revR`, and the contract moves along `h`. -/
theorem kvServerIs_mono (p s : Loc) (A A' : KVAns GF) (cid mid n : w64) (hR : A.revR = A'.revR)
    (h : raftKV s A ⊢ raftKV s A') :
    kvServerIs p s A cid mid n ⊢ kvServerIs p s A' cid mid n := by
  unfold kvServerIs hdrIs
  rw [hR]
  iintro ⟨Hp, Hh, Hkv, Hn, Ho, Haa, Hr⟩
  iframe Hp Hh Hkv Hn Ho Haa
  iapply h $$ Hr

end contract

end v3rpc
end EtcdGrove
end Perennial
