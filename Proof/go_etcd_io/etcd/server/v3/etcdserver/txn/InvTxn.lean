/-
The server's transactions in the heap (txn unit 3): the transaction `Txn` writes through, the
responses of a transaction, the skeleton `newTxnResp` allocates, the leases a run may attach.
Lean-first; see `TxnRun.lean` (the pure run) and `notes/decisions.md`, "The server's txn", unit 3.

**The transaction** is mvcc's API's (strict M1, 2026-11-05): `mvcc.api.mvccTxn tw γ trace k`, of
either kind (`MTxn`: a read transaction, or a write transaction begun at a state with its pending
changes); the read-only wrapper `NewReadOnlyTxnWrite` makes of a read transaction is one of the
same read kind. Until M1 this file had `txnViewIs`/`txnWriteIs` over mvcc's internals.

**The responses** (`responseOpIs`, `responseOpsIs`, `txnRespFieldsIs`, `txnResponseIs`; moved
from `Requests.lean`, unit 0's, and changed): they mirror `TxnOpResult`. A range's response is the
server's (`RangeModel.lean`): its key-values are the client's `rangeKvsOk` of the selection up to
the lease of a fast keys-only read (`leaseZ`, `issues/etcd-range-keys-only-lease.md`), its count
the result's; or (`skip`, `skipRangeExecution`) header-only: no key-values, `More` false, count
`0`. A put's and a delete's headers are any; their previous key-values are the state's the operation ran on
(#81 FIT (A) step 3a, 2026-12-06: a put's none or the key's entry, `PrevKv` being outside `TxnOp`; a delete's the
deleted range if `PrevKv` is requested), the state threaded as the server's run `srvOps` threads it; a delete has
its count; a nested transaction its own outcome and results, with a
header of revision `0` (only the outer response's revision is set).

**The skeleton** (`opSkel`, `opsSkel`, `respsSkel`; `newTxnResp`'s result, `executeTxn`'s
input): every `ResponseOp` with the wrapper of its operation's kind (read-only), the wrapper's
response field `nil` and owned (`executeTxn` stores the response there); a nested transaction's
`TxnResponse` complete but for its operations' responses, its `Succeeded` the verdict at the read
state `s0` (the path).
(#81 R-W D6', 2026-12-05, ledger of that date; F1, F3) Each level's hidden cells in protobuf's invariant
(`pbMsg`, allocated with the literals: every `ResponseOp`, a nested `TxnResponse` and its header, the
top-level reply and its header), and a nested header's four ids read-only (`hdrIdsRo`: only the
outer header is filled), so that `executeTxn` can freeze each answered element (`respOpsRoC`).

**Leases** (`leasesOk L ls`, `leasesKnown L s`): every lease of `ls` (of the key-values of `s`)
is none or one the lessor granted (`leaseOk`); `checkTxn` establishes it for the leases the path's
puts name (`opsLeases`), and `executeTxn` keeps it for the state (an `IgnoreLease` put writes the
previous key-value's lease).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.RangeLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.TxnRun
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponse
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Base
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Base

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace txn

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.storage.mvcc

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.txn.Assumptions]

/-! ## The responses -/

mutual
/-- **The `*pb.ResponseOp` `p` is the response of the operation `op` with result `res`**, run at the
state `s` (read-only; `skip`: ranges answered header-only). (#81 FIT (A) step 3a, 2026-12-06, ledger of that date)
A put's previous key-value is none or the key's entry of `s` (`PrevKv` is outside `TxnOp`: `none` unless
requested), a delete's the deleted range of `s` if `PrevKv` is requested (else none); the run is the server's
(`srvOps s0 rv`: revision `rv`, nested verdicts at `s0`), each operation at the state the ones before it left. -/
def responseOpIs (skip : Bool) (s0 : List EtcdKv) (rv : w64) (s : List EtcdKv) (p : Loc) :
    TxnOp → TxnOpResult → IProp GF
  | .txn _ ts es, .txn ok rs => iprop(□ (⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseTxn.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.ResponseOp_ResponseTxn go!"ResponseTxn" w ↦□ r ∗
      ⌜r ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
      structFieldRef etcdserverpb.TxnResponse go!"Header" r ↦□ h ∗ ⌜h ≠ null⌝ ∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ (W64 0 : w64) ∗
      structFieldRef etcdserverpb.TxnResponse go!"Succeeded" r ↦□ ok ∗
      structFieldRef etcdserverpb.TxnResponse go!"Responses" r ↦□ sl ∗ sl ↦*□ ps ∗
      match ok with
      | true => responseOpsIs skip s0 rv s ps ts rs
      | false => responseOpsIs skip s0 rv s ps es rs))
  | op, res => iprop(□ (⌜p ≠ null⌝ ∗ ∃ (u : GoInterface) (w r : Loc),
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□ u ∗
      match op, res with
      | .get o, .range sel n => iprop(
          ⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseRange.ty)
            #w⌝ ∗
          structFieldRef etcdserverpb.ResponseOp_ResponseRange go!"ResponseRange" w ↦□ r ∗
          ∃ rev : w64,
            if skip then rangeResponseIs r rev [] false (W64 0)
            else ∃ (kvs : List EtcdKv) (more : Bool),
              rangeResponseIs r rev kvs more (W64 (n : Int)) ∗
              ⌜(∃ kvs', rangeKvsOk o sel kvs' ∧ kvs = kvs'.map (leaseZ (fastKeysOnly o))) ∧
                (sint.Z o.base.limit < 2 ^ 63 - 1 → more = (!o.base.countOnly && srvMore o sel))⌝)
      | .put k _ _, .put | .putKeep k _, .put | .putIgnVal k _, .put => iprop(
          ⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponsePut.ty)
            #w⌝ ∗
          structFieldRef etcdserverpb.ResponseOp_ResponsePut go!"ResponsePut" w ↦□ r ∗
          ∃ (rev : w64) (prev : Option EtcdKv), putResponseIs r rev prev ∗
            ⌜prev = none ∨ prev = mvcc.findKey k s⌝)
      | .delete o, .delete n => iprop(
          ⌜u = interface.mkOk
            (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseDeleteRange.ty) #w⌝ ∗
          structFieldRef etcdserverpb.ResponseOp_ResponseDeleteRange go!"ResponseDeleteRange" w
            ↦□ r ∗
          ∃ rev : w64, deleteRangeResponseIs r rev n (if o.base.prevKV then rangeIn s o else []))
      | _, _ => iprop(False)))

/-- The `*pb.ResponseOp`s `ps` are, in order, the responses of `ops` with results `rs`, run from the state `s`
(each at the state the server's run of the ones before it left, `srvOp s0 rv`). -/
def responseOpsIs (skip : Bool) (s0 : List EtcdKv) (rv : w64) (s : List EtcdKv) :
    List Loc → List TxnOp → List TxnOpResult → IProp GF
  | [], [], [] => iprop(True)
  | p :: ps, op :: ops, res :: rs => iprop(responseOpIs skip s0 rv s p op res ∗
      responseOpsIs skip s0 rv (mvcc.applyChanges rv s (srvOp s0 rv s op).1) ps ops rs)
  | _, _, _ => iprop(False)

end

instance responseOpIs_persistent (skip : Bool) (s0 : List EtcdKv) (rv : w64) (s : List EtcdKv) (p : Loc)
    (op : TxnOp) (res : TxnOpResult) : Persistent (responseOpIs (GF := GF) skip s0 rv s p op res) := by
  cases op <;> cases res <;> unfold responseOpIs <;> infer_instance

instance responseOpsIs_persistent (skip : Bool) (s0 : List EtcdKv) (rv : w64) (s : List EtcdKv)
    (ps : List Loc) (ops : List TxnOp) (rs : List TxnOpResult) :
    Persistent (responseOpsIs (GF := GF) skip s0 rv s ps ops rs) := by
  induction ops generalizing s ps rs with
  | nil => cases ps <;> cases rs <;> unfold responseOpsIs <;> infer_instance
  | cons op ops ih => cases ps <;> cases rs <;> unfold responseOpsIs <;> infer_instance

/-- The `Responses` of the `*pb.TxnResponse` `resp` are those of `ops` with results `rs`, run from the state
`s` (`responseOpsIs`). -/
def respsIs (skip : Bool) (s0 : List EtcdKv) (rv : w64) (s : List EtcdKv) (resp : Loc) (ops : List TxnOp)
    (rs : List TxnOpResult) : IProp GF :=
  iprop(∃ (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.TxnResponse go!"Responses" resp ↦□ sl ∗ sl ↦*□ ps ∗
    responseOpsIs skip s0 rv s ps ops rs)

instance respsIs_persistent (skip : Bool) (s0 : List EtcdKv) (rv : w64) (s : List EtcdKv) (resp : Loc)
    (ops : List TxnOp) (rs : List TxnOpResult) :
    Persistent (respsIs (GF := GF) skip s0 rv s resp ops rs) := by
  unfold respsIs; infer_instance

/-- The fields of the `*pb.TxnResponse` `resp` (read-only): header revision `rev`,
`Succeeded` is `ok`, and its `Responses` are those of the chosen branch's `ops` with results
`rs`, run from the state `s` (`respsIs`). -/
def txnRespFieldsIs (skip : Bool) (s0 : List EtcdKv) (rv : w64) (s : List EtcdKv) (resp : Loc) (rev : w64)
    (ok : Bool) (ops : List TxnOp) (rs : List TxnOpResult) : IProp GF :=
  iprop(∃ h : Loc,
    structFieldRef etcdserverpb.TxnResponse go!"Header" resp ↦□ h ∗ ⌜h ≠ null⌝ ∗
    structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rev ∗
    structFieldRef etcdserverpb.TxnResponse go!"Succeeded" resp ↦□ ok ∗
    respsIs skip s0 rv s resp ops rs)

instance txnRespFieldsIs_persistent (skip : Bool) (s0 : List EtcdKv) (rv : w64) (s : List EtcdKv)
    (resp : Loc) (rev : w64) (ok : Bool) (ops : List TxnOp) (rs : List TxnOpResult) :
    Persistent (txnRespFieldsIs (GF := GF) skip s0 rv s resp rev ok ops rs) := by
  unfold txnRespFieldsIs; infer_instance

/-- **The `*pb.TxnResponse` `resp`** of the transaction `t` (not nil, read-only): header
revision `rev`, `Succeeded` is `ok`, and its responses are those of the branch `ok` chooses
with results `rs` (`skip`: ranges header-only), the server's run at revision `rv` on the state `s`
(`responseOpsIs`; #81 FIT (A) step 3a, 2026-12-06). -/
def txnResponseIs (skip : Bool) (rv : w64) (s : List EtcdKv) (resp : Loc) (rev : w64) (t : TxnModel)
    (ok : Bool) (rs : List TxnOpResult) : IProp GF :=
  iprop(⌜resp ≠ null⌝ ∗ txnRespFieldsIs skip s rv s resp rev ok (t.branch ok) rs)

instance txnResponseIs_persistent (skip : Bool) (rv : w64) (s : List EtcdKv) (resp : Loc) (rev : w64)
    (t : TxnModel) (ok : Bool) (rs : List TxnOpResult) :
    Persistent (txnResponseIs (GF := GF) skip rv s resp rev t ok rs) := by
  unfold txnResponseIs; infer_instance

/-! ## The skeleton -/

/-- **A response header's four ids, read-only** (a nested reply's header: nothing fills it; #81 R-W
D6', F3: frozen at allocation). -/
def hdrIdsRo (h : Loc) : IProp GF :=
  iprop(∃ c m t l : w64, structFieldRef etcdserverpb.ResponseHeader go!"ClusterId" h ↦□ c ∗
    structFieldRef etcdserverpb.ResponseHeader go!"MemberId" h ↦□ m ∗
    structFieldRef etcdserverpb.ResponseHeader go!"RaftTerm" h ↦□ t ∗
    structFieldRef etcdserverpb.ResponseHeader go!"LeaderId" h ↦□ l)

instance hdrIdsRo_persistent (h : Loc) : Persistent (hdrIdsRo (GF := GF) h) := by
  unfold hdrIdsRo; infer_instance

/-- A put's skeleton. -/
def putSkel (p : Loc) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ pbMsg etcdserverpb.ResponseOp p [] ∗ ∃ w : Loc, ⌜w ≠ null⌝ ∗
    structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
      (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponsePut.ty) #w :
        GoInterface) ∗
    structFieldRef etcdserverpb.ResponseOp_ResponsePut go!"ResponsePut" w ↦ (null : Loc))

mutual
/-- **`newTxnResp`'s `*pb.ResponseOp` `p` for the operation `op`** (nested verdicts at `s0`):
the wrapper of its kind, its response field `nil` and owned; a nested transaction's response
complete but for its operations'. -/
def opSkel (s0 : List EtcdKv) (p : Loc) : TxnOp → IProp GF
  | .txn cs ts es => iprop(⌜p ≠ null⌝ ∗ pbMsg etcdserverpb.ResponseOp p [] ∗ ∃ (w r : Loc), ⌜w ≠ null⌝ ∗
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseTxn.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.ResponseOp_ResponseTxn go!"ResponseTxn" w ↦□ r ∗
      ⌜r ≠ null⌝ ∗ pbMsg etcdserverpb.TxnResponse r [] ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
      structFieldRef etcdserverpb.TxnResponse go!"Header" r ↦□ h ∗ ⌜h ≠ null⌝ ∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ (W64 0 : w64) ∗
      pbMsg etcdserverpb.ResponseHeader h [] ∗ hdrIdsRo h ∗
      structFieldRef etcdserverpb.TxnResponse go!"Succeeded" r ↦□ (cs.all (cmpHolds s0)) ∗
      structFieldRef etcdserverpb.TxnResponse go!"Responses" r ↦□ sl ∗ sl ↦*□ ps ∗
      match cs.all (cmpHolds s0) with
      | true => opsSkel s0 ps ts
      | false => opsSkel s0 ps es)
  | .get _ => iprop(⌜p ≠ null⌝ ∗ pbMsg etcdserverpb.ResponseOp p [] ∗ ∃ w : Loc, ⌜w ≠ null⌝ ∗
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseRange.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.ResponseOp_ResponseRange go!"ResponseRange" w ↦ (null : Loc))
  | .put _ _ _ => putSkel p
  | .putKeep _ _ => putSkel p
  | .putIgnVal _ _ => putSkel p
  | .delete _ => iprop(⌜p ≠ null⌝ ∗ pbMsg etcdserverpb.ResponseOp p [] ∗ ∃ w : Loc, ⌜w ≠ null⌝ ∗
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseDeleteRange.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.ResponseOp_ResponseDeleteRange go!"ResponseDeleteRange" w ↦
        (null : Loc))

/-- The skeletons of `ops`, in order. -/
def opsSkel (s0 : List EtcdKv) : List Loc → List TxnOp → IProp GF
  | [], [] => iprop(True)
  | p :: ps, op :: ops => iprop(opSkel s0 p op ∗ opsSkel s0 ps ops)
  | _, _ => iprop(False)

end

/-- The `Responses` of the `*pb.TxnResponse` `resp`: the skeletons of `ops`. -/
def respsSkel (s0 : List EtcdKv) (resp : Loc) (ops : List TxnOp) : IProp GF :=
  iprop(∃ (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.TxnResponse go!"Responses" resp ↦□ sl ∗ sl ↦*□ ps ∗
    opsSkel s0 ps ops)

/-- **`newTxnResp`'s result** for `t` (verdict `ok`): not nil, its header's revision `0` and
owned (`txn` sets it), `Succeeded` is `ok`, the skeletons of the branch's operations. -/
def txnSkel (s0 : List EtcdKv) (resp : Loc) (ok : Bool) (ops : List TxnOp) : IProp GF :=
  iprop(⌜resp ≠ null⌝ ∗ pbMsg etcdserverpb.TxnResponse resp [] ∗ ∃ h : Loc,
    structFieldRef etcdserverpb.TxnResponse go!"Header" resp ↦□ h ∗ ⌜h ≠ null⌝ ∗
    pbMsg etcdserverpb.ResponseHeader h [] ∗
    structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦ (W64 0 : w64) ∗
    structFieldRef etcdserverpb.TxnResponse go!"Succeeded" resp ↦□ ok ∗
    respsSkel s0 resp ops)

/-! ## Leases -/

/-- Every lease of `ls` is none or one the lessor granted. -/
def leasesOk (L : List w64) (ls : List w64) : IProp GF :=
  iprop(□ ∀ l : w64, ⌜l ∈ ls⌝ -∗ leaseOk L l)

instance leasesOk_persistent (L : List w64) (ls : List w64) :
    Persistent (leasesOk (GF := GF) L ls) := by
  unfold leasesOk; infer_instance

/-- **Every lease of the state `s` is known** (none, or granted). -/
def leasesKnown (L : List w64) (s : List EtcdKv) : IProp GF := leasesOk L (s.map EtcdKv.lease)

instance leasesKnown_persistent (L : List w64) (s : List EtcdKv) :
    Persistent (leasesKnown (GF := GF) L s) := by
  unfold leasesKnown; infer_instance

/-! ## `checkTxn`'s errors -/

/-- **One of `checkTxn`'s errors**: `lease.ErrLeaseNotFound`, `errors.ErrKeyNotFound` (a put's
check), mvcc's `ErrFutureRev` or `ErrCompacted` (a range's). -/
def checkErrIs (err : GoInterface) : IProp GF :=
  iprop(errVarIs go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound err ∨
    errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound err ∨
    (∃ ef : GoInterfaceOk, globalAddr ErrFutureRev ↦□ GoInterface.ok ef ∗
      ⌜err = GoInterface.ok ef⌝) ∨
    (∃ ec : GoInterfaceOk, globalAddr ErrCompacted ↦□ GoInterface.ok ec ∗
      ⌜err = GoInterface.ok ec⌝))

instance checkErrIs_persistent (err : GoInterface) : Persistent (checkErrIs (GF := GF) err) := by
  unfold checkErrIs; infer_instance

/-- **`checkTxn`'s errors for a read-only transaction** (kvscw, #84, 2026-12-06): a range's only,
mvcc's `ErrFutureRev` or `ErrCompacted` (a read-only transaction has no put to check). -/
def checkRoErrIs (err : GoInterface) : IProp GF :=
  iprop((∃ ef : GoInterfaceOk, globalAddr ErrFutureRev ↦□ GoInterface.ok ef ∗
      ⌜err = GoInterface.ok ef⌝) ∨
    (∃ ec : GoInterfaceOk, globalAddr ErrCompacted ↦□ GoInterface.ok ec ∗
      ⌜err = GoInterface.ok ec⌝))

instance checkRoErrIs_persistent (err : GoInterface) :
    Persistent (checkRoErrIs (GF := GF) err) := by
  unfold checkRoErrIs; infer_instance

/-- **`checkTxn`'s error at the read view `s0` of the transaction `t`** (persistent; #90, 2026-12-08,
ledger of that date): one of `checkErrIs`, and, if it is `etcdserver/errors.ErrKeyNotFound`'s, the taken
branch's previous-key checks fail at `s0` (`checkRequestPut`'s IgnoreValue/IgnoreLease check is the only
key-not-found error on `checkTxn`'s path; a leased put `putIgnVal k (some l)` has it too). What
`apply.txnOutcomeIs`'s rejection says. -/
def checkErrIsAt (s0 : List EtcdKv) (t : TxnModel) (err : GoInterface) : IProp GF :=
  iprop(checkErrIs err ∗
    □ (errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound err -∗
      ⌜¬ PathsIgnOk s0 (t.branch (txnOk s0 t))⌝))

instance checkErrIsAt_persistent (s0 : List EtcdKv) (t : TxnModel) (err : GoInterface) :
    Persistent (checkErrIsAt (GF := GF) s0 t err) := by
  unfold checkErrIsAt; infer_instance

/-- **A read-only transaction's error for a done context** (persistent; kvscw, #84, 2026-12-06):
`executeTxn`'s `fmt.Errorf("applyTxn: failed Range: %w", err)` of its range's error
(`txn.go:162`; a nested transaction's error is returned as it is, so the outermost wrap is this
one): `mvcc.ctxErrorf`, `fmt.ErrorfWrap`'s error with that prefix (`fmt.errorfWrapIs`), and an
`Error()` that returns a message with that text first (as `mvcc.rangeKeysErr`, one level up), so
that its descriptions are none of the gRPC layer's KV refusals. -/
def txnRangeErr (err : GoInterface) : IProp GF :=
  iprop(mvcc.ctxErrorf err ∗
    (∃ (ii : GoInterfaceOk) (inner : GoInterface), ⌜err = GoInterface.ok ii⌝ ∗
      EtcdGrove.fmt.errorfWrapIs ii inner go!"applyTxn: failed Range: ") ∗
    ∃ (ii : GoInterfaceOk) (s : GoString), ⌜err = GoInterface.ok ii⌝ ∗
      □ ∀ Φ : val → IProp GF, ▷ Φ #(go!"applyTxn: failed Range: " ++ s) -∗
        WP (App (Val #(methods ii.ty go!"Error" ii.v)) (Val #())) {{ Φ }})

instance txnRangeErr_persistent (err : GoInterface) : Persistent (txnRangeErr (GF := GF) err) := by
  unfold txnRangeErr; infer_instance

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.txn.Assumptions]

omit package_sem in
theorem checkErrIs_of_ro (err : GoInterface) : checkRoErrIs (GF := GF) err ⊢ checkErrIs err := by
  iintro #H
  iunfold checkRoErrIs at H
  iunfold checkErrIs
  icases H with (#H | #H)
  · iright; iright; ileft; iexact H
  · iright; iright; iright; iexact H

omit package_sem in
theorem txnRangeErr_ctxErrorf (err : GoInterface) : txnRangeErr (GF := GF) err ⊢ mvcc.ctxErrorf err := by
  iunfold txnRangeErr
  iintro ⟨#H, -⟩
  iexact H

omit package_sem in
/-- `executeTxn`'s wrap of its range's context error is a `txnRangeErr`. -/
theorem txnRangeErr_intro (e0 : GoInterfaceOk) (x : GoInterface) :
    mvcc.ctxErrorf (GF := GF) (GoInterface.ok e0) ⊢
      EtcdGrove.fmt.errorfWrapIs e0 x go!"applyTxn: failed Range: " -∗
      txnRangeErr (GoInterface.ok e0) := by
  iintro #He #Hw
  iunfold txnRangeErr
  iframe He
  isplitr
  · iexists e0, x
    isplitr
    · ipureintro; rfl
    iexact Hw
  iexists e0
  iunfold EtcdGrove.fmt.errorfWrapIs at Hw
  icases Hw with (#HM | #HW)
  · iunfold EtcdGrove.fmt.modelErrIs at HM
    icases HM with ⟨%y, -, %s, -, #HE⟩
    iexists s
    isplitr
    · ipureintro; rfl
    iexact HE
  · iunfold EtcdGrove.fmt.wrapErrIs at HW
    icases HW with ⟨-, ⟨%s, #HE⟩, -⟩
    iexists s
    isplitr
    · ipureintro; rfl
    iexact HE

theorem leasesOk_append (L : List w64) (a b : List w64) :
    leasesOk (GF := GF) L (a ++ b) ⊣⊢ leasesOk L a ∗ leasesOk L b := by
  unfold leasesOk
  constructor
  · iintro #H
    isplitl
    · imodintro; iintro %l %hl; iapply H $$ %l; ipureintro; exact List.mem_append_left _ hl
    · imodintro; iintro %l %hl; iapply H $$ %l; ipureintro; exact List.mem_append_right _ hl
  · iintro ⟨#Ha, #Hb⟩
    imodintro
    iintro %l %hl
    rcases List.mem_append.1 hl with h | h
    · iapply Ha $$ %l; ipureintro; exact h
    · iapply Hb $$ %l; ipureintro; exact h

theorem leasesOk_nil (L : List w64) : ⊢ leasesOk (GF := GF) L [] := by
  unfold leasesOk
  imodintro
  iintro %l %hl
  simp at hl

theorem leasesOk_one (L : List w64) (l : w64) : leaseOk (GF := GF) L l ⊢ leasesOk L [l] := by
  unfold leasesOk
  iintro #H
  imodintro
  iintro %l' %hl
  simp only [List.mem_singleton] at hl
  subst hl
  iexact H

/-- **The checked leases pass a path's lease checks** (unit T3, L3b). -/
theorem leasesOk_paths (L : List w64) (s0 : List EtcdKv) (ops : List TxnOp) :
    leasesOk (GF := GF) L (opsLeases s0 ops) ⊢ ⌜PathsLeaseOk s0 L ops⌝ := by
  unfold leasesOk leaseOk
  iintro #H
  ihave %Hp : ⌜∀ l, l ∈ opsLeases s0 ops → l = W64 0 ∨ l ∈ L⌝ $$ []
  · iapply BI.pure_forall.2
    iintro %l
    by_cases hl : l ∈ opsLeases s0 ops
    · ihave %h := H $$ %l %hl
      ipureintro; exact fun _ => h
    · ipureintro; exact fun h => absurd h hl
  ipureintro
  exact pathsLeaseOk_of_leases s0 L ops Hp

/-- A lease of the list. -/
theorem leasesOk_mem (L : List w64) (ls : List w64) (l : w64) (h : l ∈ ls) :
    leasesOk (GF := GF) L ls ⊢ leaseOk L l := by
  unfold leasesOk
  iintro #H
  iapply H $$ %l
  ipureintro; exact h

/-- Fewer leases. -/
theorem leasesOk_sub (L : List w64) (ls ls' : List w64) (h : ∀ l ∈ ls', l ∈ ls) :
    leasesOk (GF := GF) L ls ⊢ leasesOk L ls' := by
  unfold leasesOk
  iintro #H
  imodintro
  iintro %l %hl
  iapply H $$ %l
  ipureintro; exact h l hl

/-- **The lease a put writes is known**: one its request names (checked), or the previous
key-value's (known with the state). -/
theorem leaseOk_put (L : List w64) (s0 s : List EtcdKv) (o : OpFull) :
    leasesOk (GF := GF) L (opLeases s0 (putTxnOp o)) ∗ leasesKnown L s ⊢
      leaseOk L (putLeaseOf o (mvcc.findKey o.key s)) := by
  iintro ⟨#Hl, #Hk⟩
  rcases putLeaseOf_mem s0 o s with h | ⟨-, h⟩
  · iapply leasesOk_mem L _ _ h $$ Hl
  · rw [h]
    cases hf : mvcc.findKey o.key s with
    | none =>
      simp only [Option.map_none, Option.getD_none]
      unfold leaseOk; ipureintro; left; rfl
    | some v =>
      simp only [Option.map_some, Option.getD_some]
      iunfold leasesKnown at Hk
      iapply leasesOk_mem L _ _ ?_ $$ Hk
      exact List.mem_map_of_mem (List.mem_of_find?_eq_some hf)

/-- A put keeps the state's leases known. -/
theorem leasesKnown_put (L : List w64) (r : w64) (s : List EtcdKv) (k v : GoString) (l : w64) :
    leasesKnown (GF := GF) L s ∗ leaseOk L l ⊢ leasesKnown L (putKv r k v l s) := by
  unfold leasesKnown leasesOk
  iintro ⟨#Hk, #Hl⟩
  imodintro
  iintro %l' %hl'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl'
  rcases putKv_mem hx with h | ⟨w, -, rfl⟩ | rfl
  · iapply Hk $$ %x.lease; ipureintro; exact List.mem_map_of_mem h
  · simp only [bumpKv]; iexact Hl
  · simp only [newKv]; iexact Hl

/-- Fewer key-values keep the leases known. -/
theorem leasesKnown_sub (L : List w64) (s s' : List EtcdKv) (h : ∀ v ∈ s', v ∈ s) :
    leasesKnown (GF := GF) L s ⊢ leasesKnown L s' := by
  unfold leasesKnown
  apply leasesOk_sub
  intro l hl
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
  exact List.mem_map_of_mem (h x hx)

theorem opsSkel_length (s0 : List EtcdKv) :
    ∀ (ps : List Loc) (ops : List TxnOp), opsSkel (GF := GF) s0 ps ops ⊢ ⌜ps.length = ops.length⌝
  | [], [] => by iintro -; ipureintro; rfl
  | p :: ps, op :: ops => by
    unfold opsSkel
    iintro ⟨-, H⟩
    ihave %h := opsSkel_length s0 ps ops $$ H
    ipureintro; simp [h]
  | [], _ :: _ => by unfold opsSkel; iintro H; iexfalso; iexact H
  | _ :: _, [] => by unfold opsSkel; iintro H; iexfalso; iexact H

open Iris.ProofMode in
/-- The read-only path slice from `k` on. -/
theorem slice_from (pl : GoSlice) (L : List Bool) (k : w64)
    (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z pl.len) :
    pl ↦*□ L ⊢ (slice.slice pl Bool k pl.len ↦*□ L.drop (sint.nat k) : IProp GF) := by
  iintro #H
  ihave %Hl := ownSlice_len _ _ _ $$ H
  icases (ownSlice_slice k pl.len pl DFrac.discard L ⟨hk.1, hk.2, Int.le_refl _⟩).1 $$ H with ⟨-, Hm, -⟩
  have h : subslice (sint.nat k) (sint.nat pl.len) L = L.drop (sint.nat k) := by
    unfold subslice; rw [← Hl.1, List.take_length]
  rw [h]
  iexact Hm

/-- Dropping a nested path's length from its verdict and itself leaves one verdict, then the
rest. -/
theorem drop_last (R : List Bool) :
    ∀ (a : Bool) (P : List Bool), ∃ y, (a :: (P ++ R)).drop P.length = y :: R
  | a, [] => ⟨a, rfl⟩
  | a, b :: P => by
    obtain ⟨y, hy⟩ := txn.drop_last R b P
    exact ⟨y, by simpa using hy⟩

omit package_sem in
theorem checkErrIsAt_checkErrIs (s0 : List EtcdKv) (t : TxnModel) (err : GoInterface) :
    checkErrIsAt (GF := GF) s0 t err ⊢ checkErrIs err := by
  iintro #H
  iunfold checkErrIsAt at H
  icases H with ⟨#H, -⟩
  iexact H

omit package_sem in
/-- **Two `errors.New` variables of different messages hold different errors** (`errVarIs`'s form;
#90, 2026-12-08). -/
theorem errVarIs_apart (X Y mx my : GoString) (hm : mx ≠ my) (err : GoInterface) :
    EtcdGrove.errVarCell (GF := GF) X mx ⊢ EtcdGrove.errVarCell Y my -∗ errVarIs X err -∗
      errVarIs Y err -∗ ⌜False⌝ := by
  iintro #CX #CY #HX #HY
  ihave #A := EtcdGrove.errVarApart_of X Y mx my hm $$ CX CY
  iunfold EtcdGrove.errVarApart at A
  icases A with ⟨%e1, %e2, #A1, #A2, %Hne⟩
  iunfold errVarIs at HX
  iunfold errVarIs at HY
  icases HX with ⟨%x, #HX, %Hx⟩
  icases HY with ⟨%y, #HY, %Hy⟩
  icombine HX A1 gives %h1
  icombine HY A2 gives %h2
  ipureintro
  apply Hne
  have h : GoInterface.ok x = GoInterface.ok y := Hx.symm.trans Hy
  have h' : GoInterface.ok e1 = GoInterface.ok e2 := by
    rw [← h1, ← h2]; exact h
  cases h'; rfl

omit package_sem in
/-- `etcdserver/errors.ErrKeyNotFound`'s message cell, from the package's facts. -/
theorem errKnfCell_txn :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ⊢
      EtcdGrove.errVarCell go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound
        go!"etcdserver: key not found" := by
  iintro #Pe
  ihave #Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, -, #Hcells⟩
  iapply EtcdGrove.errVarCells_mem (l := go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs)
    (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs
        repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) $$ Hcells

omit package_sem in
/-- **`lease.ErrLeaseNotFound` is not `etcdserver/errors.ErrKeyNotFound`** (#90, 2026-12-08): their
message cells differ. -/
theorem notKnf_lnf (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn ⊢
      errVarIs go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound err -∗
      errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound err -∗ ⌜False⌝ := by
  iintro #Pt #H1 #H2
  ihave #Pl : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave #CK := errKnfCell_txn $$ Pe
  ihave #Hl : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pl
  icases Hl with ⟨-, -, -, -, -, -, -, #CL, -⟩
  iapply errVarIs_apart _ _ _ _ (by decide) err $$ CL CK H1 H2

omit package_sem in
/-- **mvcc's read errors are not `etcdserver/errors.ErrKeyNotFound`** (#90, 2026-12-08). -/
theorem notKnf_mvcc (e : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn ⊢
      (globalAddr ErrFutureRev ↦□ GoInterface.ok e ∨ globalAddr ErrCompacted ↦□ GoInterface.ok e) -∗
      errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound (GoInterface.ok e) -∗
      ⌜False⌝ := by
  iintro #Pt #H1 #H2
  ihave #Pm : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
  · iPkgInit
  ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave #CK := errKnfCell_txn $$ Pe
  ihave #Hm : (go_etcd_io.etcd.server.v3.storage.mvcc.mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pm
  icases Hm with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, #CC, #CF, -⟩
  icases H1 with (#H1 | #H1)
  · iapply errVarIs_apart _ _ _ _ (by decide) (GoInterface.ok e) $$ CF CK [] H2
    iunfold errVarIs; iexists e; iframe H1; ipureintro; rfl
  · iapply errVarIs_apart _ _ _ _ (by decide) (GoInterface.ok e) $$ CC CK [] H2
    iunfold errVarIs; iexists e; iframe H1; ipureintro; rfl

omit package_sem in
/-- **`checkTxn`'s key-not-found fact, persistent** (#90, 2026-12-08): of one of `checkErrIs`, a wand
from key-not-found's error to a pure fact holds persistently (the other errors are not it). -/
theorem knfWand_pers (err : GoInterface) (φ : Prop) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn ⊢
      checkErrIs err -∗
      (errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound err -∗ ⌜φ⌝) -∗
      □ (errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound err -∗ ⌜φ⌝) := by
  iintro #Pt #Hc Hw
  iunfold checkErrIs at Hc
  icases Hc with (#H | #H | ⟨%ef, #H, %He⟩ | ⟨%ec, #H, %He⟩)
  · iclear Hw
    imodintro
    iintro #Hk
    ihave %h := notKnf_lnf err $$ Pt H Hk
    exact h.elim
  · ihave %h := Hw $$ H
    imodintro
    iintro -
    ipureintro; exact h
  · subst He
    iclear Hw
    imodintro
    iintro #Hk
    ihave %h := notKnf_mvcc ef $$ Pt [] Hk
    · ileft; iexact H
    exact h.elim
  · subst He
    iclear Hw
    imodintro
    iintro #Hk
    ihave %h := notKnf_mvcc ec $$ Pt [] Hk
    · iright; iexact H
    exact h.elim

omit package_sem in
/-- **`checkErrIsAt` from `checkTxn`'s error post** (#90, 2026-12-08). -/
theorem checkErrIsAt_intro (s0 : List EtcdKv) (t : TxnModel) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn ⊢
      checkErrIs err -∗
      (errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound err -∗
        ⌜¬ PathsIgnOk s0 (t.branch (txnOk s0 t))⌝) -∗
      checkErrIsAt s0 t err := by
  iintro #Pt #Hc Hw
  ihave #Hp := knfWand_pers err _ $$ Pt Hc Hw
  iunfold checkErrIsAt
  iframe Hc Hp

end lemmas

end txn
end EtcdGrove
end Perennial
