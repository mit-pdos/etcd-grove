/-
The request path's read side (`v3_server.go`'s `Range`, the read-only `Txn`, `doSerialize`,
`LinearizableReadNotify`; the getters of the response header): the shared vocabulary of their
specs. Lean-first (no Rocq counterpart); the request path's unit 3b (2026-10-12); plan:
`notes/decisions.md`, "The request path".

(Strict M1, 2026-11-06: over mvcc's API, the frozen draft's read path,
`notes/mvcc-api-clients/ServerSpecs.lean` §5-§6 (`srvRdCallA`, `rangeReadOkA`): the KV a store
handle of the API (`isMvcc`, `E.kv`) in place of the bare store and its `ReadView`; the floors
`kvLogLb E.γs` in place of `idxCert`; the certificates `E.Nx` (the raft witness, the draft's
`kvNx γr` by `srvKVInvsA`'s tie) in place of `certOk`; a read's log with its receipt and
well-formedness (`kvReadAt`'s); the thread's token in place of the store's reader slot;
`storeSmall` deleted: every sort's premise is txn's `stateOk`, and the size facts come from the
receipts, `logOk_of_receipt`.)

**The server, as a reader sees it** (`isServerRead s E γr`, persistent): the fields the read side
reads besides `isServerReq`'s: the read loop (`read`, its contract `isReadNotify`), the KV (`kv`: a
store handle of mvcc's API at the environment's names, `isMvcc v.kv E.γ`, boxed: its persistence
is the API's `persistent.law`; the handle `E.kv`), the lessor (`apply.isApplyLessor`: `CheckTxnAuth` and the
txn package's `checkTxn`), the auth store (`apply.isAuthStore`: `IsRangePermitted`,
`CheckTxnAuth`'s checks, `Revision`), the logger (`lg`, not nil), the configuration's
`WarningApplyDuration`, the term's atomic (`Term`), a certificate of a log of `NewStore`'s two
revisions (`idxCert`: every read is of a log at least that long, so a read's revision is not
`0`), the read loop's server fields (2026-10-13, the request path's unit 4b: the applied and
committed indices' invariants, `srvAppliedInv`/`srvCommittedInv`; the applied index's waiters
`applyWait`, a `WaitTime` for `appliedAtLeast γr`, `isWaitTime`; the notifiers `leaderChanged` and
`firstCommitInTerm`; the `stopping` channel, closed, never sent on: `stopChan`, buffered, 2026-10-13,
unit 4c).

**A read call's resources** (`srvRdCall s E γr c`, ctx-independent; 2026-10-14, unit A2: and
the auth store's reader resource `E.RD`): a reader token of the store (`mvccReaders E.γ 1`, which
carries the store's lock slots; R8's second round, 2026-11-07: until then also `threadTok`), a reader slot of the
logger's lock (`srvLgReader`), a lower bound `c` of the cluster's committed index the caller
knew of (`committedAtLeast`: what a linearizable read's `readIndexOk` is relative to), and a
reader slot of the read loop's lock (`srvReadReader`, 2026-10-13, unit 4a).

**The read side's answers**: a successful `Range` of `o` (`rangeReadOk`: the txn package's
`rangeResult` with no error at a certified log of at least two revisions, read after the read
index if linearizable, and extending the log applied through an index at least the caller's
committed index, `readLogOk`, unit 4b; the response header's id fields owned), a successful
read-only `Txn`
(`txnReadOk`); a successful writing `Txn` (`txnAppliedOk`, as `Put`'s and `DeleteRange`'s: the
apply thread's application of the request the proposed data decode to), its failure
(`txnErrOk`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVStoreCore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Contracts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.InvRange
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.InvTxn
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.TxnRange
public import Proof.go_etcd_io.etcd.pkg.v3.wait.TimeList
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopChan
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeadCheck

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section addrs
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

abbrev srvApplyWaitAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"applyWait" s
abbrev srvLeaderChangedAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"leaderChanged" s
abbrev srvStoppingAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"stopping" s

end addrs

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- The values of the server's fields the read side reads (besides `ReqFields`). -/
structure ReadFields where
  read : Loc
  kv : GoInterface
  lessor : GoInterface
  auth : GoInterface
  lg : Loc
  wad : w64
  aw : GoInterface
  lc : Loc
  fc : Loc
  stopping : Loc

/-- **The server `s` as a reader sees it** at the fields' values `v` (persistent; see the file
header). -/
def srvReadFieldsAt (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (v : ReadFields) : IProp GF :=
  iprop(srvReadAddr s ↦□ v.read ∗ isReadNotify v.read γr ∗
    srvKVAddr s ↦□ v.kv ∗ □ mvcc.api.isMvcc v.kv E.γ ∗ ⌜v.kv = E.kv⌝ ∗
    srvLessorAddr s ↦□ v.lessor ∗ apply.isApplyLessor v.lessor E.γ E.Pk E.f E.BkTie E.RO E.RW ∗
    srvAuthStoreAddr s ↦□ v.auth ∗ apply.isAuthStore v.auth E.Pk E.f E.BkTie E.RD E.authMode E.RW ∗
    srvLgAddr s ↦□ v.lg ∗ zapLoggerOk v.lg ∗
    srvCfgFieldAddr s go!"WarningApplyDuration" ↦□ v.wad ∗
    inv srvN (∃ t : w64, sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) t) ∗
    (∃ log₀ : mvcc.Log, srvApi.kvLogLb E.γs log₀ ∗
      ⌜2 ≤ log₀.length ∧ mvcc.LogPutsLe etcdKeyMax log₀⌝) ∗
    srvAppliedInv s E γr ∗ srvKVInvsOff E γr ∗ srvCommittedInv s γr ∗
    srvApplyWaitAddr s ↦□ v.aw ∗ isWaitTime v.aw (appliedAtLeast γr) ∗
    srvLeaderChangedAddr s ↦□ v.lc ∗ srvFirstCommitAddr s ↦□ v.fc ∗
    srvStoppingAddr s ↦□ v.stopping ∗ stopChan v.stopping ∗
    -- (the auth-mode merge, 2026-10-29) with auth on, the store's request side bound to the
    -- request's token (`AuthInfoFromCtx.spec`'s gated row)
    □ (⌜E.authMode.isOn = true⌝ → isReqAuthBound v.auth E.RD E.authMode) ∗
    -- (srvloops2, 2026-11-21) what the leadership check reads (`ensureLeadership`)
    srvLeadCheckOk s)

instance srvReadFieldsAt_persistent (s : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (v : ReadFields) : Persistent (srvReadFieldsAt s E γr v) := by
  unfold srvReadFieldsAt; infer_instance

/-- **The server `s`, as a reader sees it** (persistent). -/
def isServerRead (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(∃ v : ReadFields, srvReadFieldsAt s E γr v)

instance isServerRead_persistent (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    Persistent (isServerRead s E γr) := by
  unfold isServerRead; infer_instance

/-- **A reader slot of the server's read loop's lock** (`s.read.mux`, `readReader`; 2026-10-13, the
request path's unit 4a: `LinearizableReadNotify` read-locks it). -/
def srvReadReader (s : Loc) (γr : ReadNames) : IProp GF :=
  iprop(∃ rd : Loc, srvReadAddr s ↦□ rd ∗ readReader rd γr)

/-- **The read loop's server resource** `LR` (2026-10-13, the request path's unit 4b): the
`Logger()`'s reader slot of `s.lgMu`, and a reader slot of each notifier the read loop receives
from (`LeaderChanged()`, `FirstCommitInTermNotify()`: `Receive` read-locks it). -/
def srvReadLR (s : Loc) : IProp GF :=
  iprop(srvLgReader s ∗ (∃ n : Loc, srvLeaderChangedAddr s ↦□ n ∗ notifyReader n) ∗
    (∃ n : Loc, srvFirstCommitAddr s ↦□ n ∗ notifyReader n))

/-- `s.bemu`'s lock invariant at fraction `q`: `s.be` at half the fraction, holding the real
backend `d`, the current backend's ghost variable `γbe` at `d` at half the fraction, and
`d`'s persistent facts (`srvBeRO`). (D22 receiver epochs, S7b, 2026-10-23: the other half of `s.be`
and a quarter of `γbe` are the apply thread's, `srvBeOwn`, a quarter of `γbe` the write budget's,
`srvWTPool`; `applySnapshot` holds all of them to swap the backend. Until then (D19i part 2) the
other half of `s.be` was `↦□`, `NewServer`'s, so the backend was known for good, which
`applySnapshot`'s store refutes.) (Strict M1, 2026-11-06: the backend a `mvcc.KBReal`, the ghost
variable at its key `bkKey d`, as `srvBeOwn`.) (2026-12-05, `/version`'s item 1, coordinator-E #85 7428312886 and
7434353006) And `d`'s open share at the fraction (`bOpen d.γB (QpMul q rdOpen)`, one of the backend's pool's shares,
`bkRPool_intro`'s), for a reader's read transaction (`StorageVersion`'s, stage C); or, once `Cleanup` closed `d`
under the write side, the closed case: the live flag `γlv` at `true` (persistent), which a part of the flag at
`false` refutes (the apply thread holds it whole until the stop, `srvBeOwn`; stage C lends parts to `StorageVersion`'s
callers). The option B of coordinator-E's #85 7434609142. (readclose, 2026-12-09, #84
7556515091) And `s.beClosed` at the fraction, `c`: the open case at `false`, the closed case at `true`
(`Cleanup` sets it under the write side), so that a reader of the flag (`readBackend`) knows which. -/
def bemuP (s : Loc) (γbe γlv : GName) (q : Qp) : IProp GF :=
  iprop(∃ (d : mvcc.KBReal) (c : Bool), srvBeAddr s ↦{DFrac.own q.half} srvBeIface d.be ∗
    dghostVar γbe (DFrac.own q.half) (bkKey d) ∗ srvBeRO d ∗ srvBeClosedAddr s ↦{DFrac.own q} c ∗
    (if c then dghostVar γlv DFrac.discard true else backend.bOpen d.γB (QpMul q backend.rdOpen)))

/-- `bemuP 1`'s open share is one whole pool share (`QpMul 1 rdOpen = rdOpen`). -/
theorem bemuP_QpMul_one (q : Qp) : QpMul 1 q = q :=
  Subtype.ext (by simp only [QpMul]; show (1 : Qp).val * q.val = q.val; grind)

/-- **A reader slot of `s.bemu`** at its lock invariant over the current backend's ghost variable
`γbe` (D22 receiver epochs, S7b: the apply thread's, for `Backend` and, for `applySnapshot`, the
lock's write side; the storage-version monitor's, `srvSVRes`). (2026-12-05) And the live flag `γlv`. -/
def srvBemuReaderAt (s : Loc) (γbe γlv : GName) : IProp GF :=
  sync.ownRWMutex (srvBemuAddr s) (bemuP s γbe γlv)

/-- **A reader slot of `s.bemu`** (for `Backend`: the quota checks' and `v3rpc.Server`'s), at
some current backend's ghost variable. -/
def srvBemuReader (s : Loc) : IProp GF :=
  iprop(∃ γbe γlv : GName, srvBemuReaderAt s γbe γlv)

/-- **A read call's resources** (see the file header; strict M1: the draft's `srvRdCallA`): the
thread's token, (the reader tokens of mvcc's API, 2026-11-06: where `lean` held a store reader,
`mvcc.storeReader`) a reader token of the store (`mvccReaders E.γ 1`: `KV.Rev`, `KV.Range`,
`KV.Read` each borrow one), a reader slot of `s.lgMu`, the committed index `c` the caller knew of, (2026-10-13, unit 4a) a reader slot
of the read loop's lock (`srvReadReader`), and (2026-10-14, unit A2) the auth store's reader
resource (`E.RD`: `AuthInfoFromCtx`, the permission checks), and (readclose, 2026-12-09, #84 7556515091)
a reader slot of `s.bemu` (`srvBemuReader`: the store reads run under it, `readBackend`). -/
def srvRdCall (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (c : w64) : IProp GF :=
  iprop(mvcc.api.mvccReaders E.γ 1 ∗ srvLgReader s ∗ committedAtLeast γr c ∗
    srvReadReader s γr ∗ E.RD ∗ srvBemuReader s)

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **A linearizable read of `log` after the committed index `c`** (persistent; 2026-10-13, the
request path's unit 4b): the read index (`readIndexOk`: the applied index reached some index at
least `c`), and `log` extends the log applied through some index `ci₀ ≥ c` (`appliedLogAt`: the
apply thread's log right after the entry at `ci₀`, published by `setAppliedIndex`; see
`notes/decisions.md`, "The applied index: a certified log per index"). -/
def readLogOk (γr : ReadNames) (c : w64) (log : mvcc.Log) : IProp GF :=
  iprop(readIndexOk γr c ∗ ∃ (ci₀ : w64) (L₀ : mvcc.Log), ⌜uint.Z c ≤ uint.Z ci₀⌝ ∗
    appliedLogAt γr ci₀ L₀ ∗ ⌜L₀ <+: log⌝)

instance readLogOk_persistent (γr : ReadNames) (c : w64) (log : mvcc.Log) :
    Persistent (readLogOk (GF := GF) γr c log) := by
  unfold readLogOk; infer_instance

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]


/-- **A successful `Range` of `o`** with the response `resp`: the txn package's answer with no
error (`rangeResult`: the server's selection of the state at the revision read) at a certified
log `log` of at least `NewStore`'s two revisions (so the header's revision, `log`'s last, is not
`0`), read after the read index if the request is linearizable (`readLogOk γr c log`: the applied
index reached the committed index `c` the caller knew of, and `log` extends the log applied through
an index at least `c`; 2026-10-13, unit 4b: `readIndexOk` until then), the response header's id
fields owned; and (the vertical slice's unit V2) `log` extends the floor `F`, a certified log
the caller saw (the read's transaction is opened at a log extending it: linearizability).
2026-10-14 (unit T1): a linearizable read's `log` is the KV model of a committed raft log `L`, at
which the read's update (`Q`, deposited with the read index: `kvDep`) gave `□ Q L`. Unit W-M3:
the caller's certificate of `log` (`certOk`, what `store.Read` returns), which makes its revisions
reached in the clients' model. Strict M1 (the draft's `rangeReadOkA` at the mode off): the log a
floor (`kvLogLb`), its witness `E.Nx` in place of `certOk`, its receipt and `LogWf'` (`kvReadAt`'s),
the compaction revision of the result left to it. (#81 D12kv, 2026-12-05, ledger of that date) And the reply's
runtime cells (`txn.rangeRespRt`: both levels' `pbMsg`, the key-values frozen; `txn.Range`'s `rangeRtIf`), so that
the handler's reply can be frozen for the wire. -/
def rangeReadOk (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : mvcc.Log) (o : OpFull)
    (resp : Loc) (Q : List EntryModel → IProp GF) : IProp GF :=
  iprop(∃ log : mvcc.Log, srvApi.kvLogLb E.γs log ∗ E.Nx log ∗ ⧖ (mvcc.logCh log) ∗
    ⌜mvcc.LogWf' log ∧ 2 ≤ log.length ∧ log.length + 3 ≤ 2 ^ 63 ∧ F <+: log⌝ ∗
    (if o.base.serializable then iprop(True) else readLogOk γr c log) ∗
    (if o.base.serializable then iprop(True) else
      ∃ L : List EntryModel, srvRLogLb γr.raft L ∗ ⌜kvModel γr.kv L = log⌝ ∗ □ Q L) ∗
    (∃ crev : Int, txn.rangeResult resp GoInterface.nil log (W64 ((log.length : Int) - 1)) crev o true) ∗
    txn.respHdrOwn (structFieldRef etcdserverpb.RangeResponse go!"Header" resp) ∗ txn.rangeRespRt resp)

/-- **A successful read-only `Txn` of `t`** (as `rangeReadOk`): the server's run of `t` on the
state after a certified log `log` (`srvRunTxn`: its verdict and results, no change), the
response's header revision `log`'s last, read after the read index unless every get is
serializable (`txnSerializable`; `readLogOk`, as `rangeReadOk`'s), the header's id fields owned,
`log` extending the floor `F` (unit V2, as `rangeReadOk`'s), the caller's certificate of `log`
and, if linearizable, the read deposit's result at a committed raft log whose model is `log`
(unit W-M3, as `rangeReadOk`'s; strict M1, as `rangeReadOk`'s; #81 D12kv, the reply's runtime cells,
`txn.txnRespRt`, as `rangeReadOk`'s). -/
def txnReadOk (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : mvcc.Log) (t : TxnModel)
    (Q : List EntryModel → IProp GF) (resp : Loc) : IProp GF :=
  iprop(∃ log : mvcc.Log, srvApi.kvLogLb E.γs log ∗ E.Nx log ∗ ⧖ (mvcc.logCh log) ∗
    ⌜mvcc.LogWf' log ∧ 2 ≤ log.length ∧ log.length + 3 ≤ 2 ^ 63 ∧ F <+: log⌝ ∗
    (if txn.txnSerializable t then iprop(True) else readLogOk γr c log) ∗
    (if txn.txnSerializable t then iprop(True) else
      ∃ L : List EntryModel, srvRLogLb γr.raft L ∗ ⌜kvModel γr.kv L = log⌝ ∗ □ Q L) ∗
    txn.txnResponseIs false (W64 (log.length : Int)) (mvcc.stateAfter log) resp (W64 ((log.length : Int) - 1)) t
      (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).1
      (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).2.2 ∗
    txn.respHdrOwn (structFieldRef etcdserverpb.TxnResponse go!"Header" resp) ∗ txn.txnRespRt resp)

/-- **A successful writing `Txn` of `t`** (as `Put`'s and `DeleteRange`'s): the request the
proposed data decode to (`rq'`, the stamped request, whose transaction `t'` is `t`; the request proposed is of the wire transaction `tw` whose model `t` is, E3e) was dispatched by the apply thread at the KV state `x` to `x'` and applied
(`applied l false`), possibly with header-only ranges (`skip`: `SkipRangeExecution`; the apply
loops call `IsRegistered` knowing nothing of the id's registration, so the model admits it; at a
known registration `request_delivered` excludes it unless the registration is gone), the response the
transaction's (`txnOutcomeIs` at `x.log`), the header's id fields owned (`appliedHdr`), mvcc's
certificate of the log after; and (unit V2) `x.log` extends the floor `F`; and (unit W-M3) the
caller's certificate of the log after (`certOk`) and `Q` of the state of the log the entry met
(the transaction's update fired there, at most once: not persistent since 2026-10-20, linkv-txn
stage A); and (linkv-txn stage B1) its ranges run (`skip = false`). Strict M1: the floor
`kvLogLb` and the witness `E.Nx` of the log after (`resultIsW`'s). (Auth-lease S3b D7) A transaction
that committed (`l ≠ x.log`) did so at a state where every lease its executed path names is live at
the table `lt` (`PathsLeaseOk`, `kvOpStep (.txn t)`'s guard). (#81 D12kv, 2026-12-05, ledger of that date) The
reply's runtime cells (`txn.txnRespRt`, `apply.txnAnswerIs`'s), so that the handler's reply can be frozen for the
wire. -/
def txnAppliedOk (E : apply.AEnv GF) (γw : ReadNames) (F : mvcc.Log) (t : TxnModel)
    (Q : KVState → IProp GF) (resp : Loc) : IProp GF :=
  iprop(∃ (tw : txn.TxnModelW) (hm : apply.HeaderModel) (rq' : apply.IRRModel) (t' : TxnModel)
      (x x' : apply.ApplyKV) (l : mvcc.Log) (skip : Bool),
    ⌜tw.toModel = t ∧ rq' = apply.withHeader (irrTxn tw) hm ∧ rq'.txn = some t' ∧
      t' = t ∧
      apply.applyStep rq' true x x' (.dispatched (.applied l false) skip) ∧ F <+: x.log ∧
      skip = false⌝ ∗
    apply.txnOutcomeIs x.log t' skip resp GoInterface.nil (.applied l false) ∗
    apply.appliedHdr x.log (structFieldRef etcdserverpb.TxnResponse go!"Header" resp) ∗ txn.txnRespRt resp ∗
    srvApi.kvLogLb E.γs x'.log ∗ revMinted E x.log x'.log ∗ appliedWit γw x'.log ∗
    E.Nx x'.log ∗ ⧖ (mvcc.logCh x'.log) ∗ ⌜mvcc.LogWf' x'.log ∧ x'.log.length + 3 ≤ 2 ^ 63⌝ ∗
    (∃ lt : LeaseTable, ⌜(E.authOn = false ∨ γw.kv.lm = .none → lt = []) ∧
        (l ≠ x.log → txn.PathsLeaseOk (mvcc.stateAfter x.log) lt.ids
          (t'.branch (txn.txnOk (mvcc.stateAfter x.log) t')))⌝ ∗ Q (kvStateOf x.log lt)))

/-- **A failed writing `Txn` of `t`** (as `Put`'s): the apply thread's error (`appliedErr`), or
the proposal's (made or not; if made, deposited: it may still be applied); of the wire
transaction `tw` whose model `t` is (E3e). -/
def txnErrOk (E : apply.AEnv GF) (ρ : ReqNames) (F : mvcc.Log) (t : TxnModel) (err : GoInterface) :
    IProp GF :=
  iprop(∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗
    ((∃ (hm : apply.HeaderModel) (rq' : apply.IRRModel),
      ⌜rq' = apply.withHeader (irrTxn tw) hm⌝ ∗ appliedErr E rq' F err) ∨
    (propFailIs err ∗ srvMaybeDeposited ρ (irrTxn tw))))

/-- The future revision at the log `log` (`txn.rangeResult`'s first case): the request's revision
above the log's last. -/
def rangeFutureAt (o : OpFull) (log : mvcc.Log) (_crev : Int) : Prop :=
  sint.Z (W64 ((log.length : Int) - 1)) < sint.Z o.base.rev

/-- The compacted revision at the log `log` and compaction revision `crev` (`txn.rangeResult`'s
fourth case): the revision read below `crev`. (In `ReadOn` until 2026-11-10, moved here for the
client's `etcdRangeSpecE`.) -/
def rangeCompactedAt (o : OpFull) (log : mvcc.Log) (crev : Int) : Prop :=
  sint.Z o.base.rev ≤ sint.Z (W64 ((log.length : Int) - 1)) ∧
    sint.Z (mvcc.rangeRev (W64 ((log.length : Int) - 1)) o.base.rev) < crev

/-- The server's KV invariants, of the read side (`isServerRead`'s; G2's follow-up, 2026-10-30: the server's law,
until then the client's). -/
theorem srvKVInvs_of_read (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isServerRead (GF := GF) s E γr ⊢ srvKVInvsOff E γr := by
  iintro #Hsrd
  iunfold isServerRead at Hsrd
  icases Hsrd with ⟨%v, Hsrd⟩
  iunfold srvReadFieldsAt at Hsrd
  icases Hsrd with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hk, -⟩
  iexact Hk

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [_root_.Perennial.errors.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- A read call's auth reader resource, lent out (2026-10-14, unit A2). -/
theorem srvRdCall_rd (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (c : w64) :
    srvRdCall s E γr c ⊢ E.RD ∗ (E.RD -∗ srvRdCall s E γr c) := by
  unfold srvRdCall
  iintro ⟨Hmr, Hlr, Hc, Hrr, Hrd, Hbr⟩
  iframe Hrd
  iintro Hrd
  iframe

/-- `readLogOk` holds of every extension of the log. -/
theorem readLogOk_if_mono (b : Bool) (γr : ReadNames) (c : w64) (log log' : mvcc.Log)
    (h : log <+: log') :
    (if b then iprop(True) else readLogOk (GF := GF) γr c log) ⊢
      (if b then iprop(True) else readLogOk γr c log') := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iunfold readLogOk
    iintro ⟨#Hri, %ci₀, %L₀, %Hc, #HL, %Hp⟩
    iframe Hri
    iexists ci₀, L₀
    iframe HL
    ipureintro; exact ⟨Hc, Hp.trans h⟩
  · simp only [↓reduceIte]
    iintro -; itrivial

/-- **The linearizable read's log** (`Range`'s and the read-only `Txn`'s, after
`LinearizableReadNotify`): from the read index and the applied index's invariant, a floor
extending both the reader's `log₀` and the log applied through some index `ci₀ ≥ c`, which
the read takes as its lower bound (`log₀`). (Strict M1: over the floors `kvLogLb`, two of which
are comparable, `mono_list_lb_valid`.) -/
theorem readIndexOk_logR [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (log₀ : mvcc.Log) :
    ⊢ srvAppliedInv s E γr -∗ readIndexOk γr c -∗ srvApi.kvLogLb E.γs log₀ ={⊤}=∗
      ∃ logR : mvcc.Log, srvApi.kvLogLb E.γs logR ∗ ⌜log₀ <+: logR⌝ ∗ readLogOk γr c logR := by
  iintro #Hinv #Hri #Hc0
  imod readIndexOk_log s E γr c $$ Hinv Hri with ⟨%ci₀, %L₀, %Hci, #HL, #HcL⟩
  ihave #Hc0' := Hc0
  ihave #HcL' := HcL
  iunfold srvApi.kvLogLb at Hc0'
  iunfold srvApi.kvLogLb at HcL'
  ihave %Hpre := mono_list_lb_valid E.γs.slog log₀ L₀ $$ Hc0' HcL'
  imodintro
  rcases Hpre with h | h
  · iexists L₀
    iframe HcL
    isplitr
    · ipureintro; exact h
    iunfold readLogOk
    iframe Hri
    iexists ci₀, L₀
    iframe HL
    ipureintro; exact ⟨Hci, List.prefix_refl _⟩
  · iexists log₀
    iframe Hc0
    isplitr
    · ipureintro; exact List.prefix_refl _
    iunfold readLogOk
    iframe Hri
    iexists ci₀, L₀
    iframe HL
    ipureintro; exact ⟨Hci, h⟩

/-- **A context error is one the gRPC layer can take** (`applyErrIs`): `context.Canceled`'s value
(`errVarLeaf`) or `context.DeadlineExceeded`'s (`ctxDeadlineLeaf`), the read package's facts, as
`applyErrIs_of_ctxErr`'s. -/
theorem applyErrIs_of_isCtxErr :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
      □ ∀ c : GoInterface, context.isCtxErr c -∗ applyErrIs c := by
  iintro #Hpkg !> %c #Hc
  ihave #Hprd : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.read $$ []
  · iPkgInit
  ihave Hinit : (go_etcd_io.etcd.server.v3.etcdserver.read.readInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hprd
  icases Hinit with ⟨-, -, -, -, -, -, -, #HCan, #HDE⟩
  iunfold context.isCtxErr at Hc
  icases Hc with (⟨#Hcv, %x, %Hx, -⟩ | ⟨#Hcv, %Hx⟩)
  · obtain ⟨ce, rfl⟩ : ∃ ce, c = GoInterface.ok ce := by subst Hx; exact ⟨_, rfl⟩
    iapply errVar_applyErrIs _ (GoInterface.ok ce) $$ HCan
    iexists ce
    iframe Hcv
    ipureintro; rfl
  · icases HDE with ⟨%eD, #HeD, %HDl, #HDm⟩
    icombine Hcv HeD gives %Hce
    subst Hce
    obtain ⟨hl, hIs, hty, hkey, hG, hF⟩ := HDl
    -- (errors-is-deadline) `DeadlineExceeded`'s value is `deadlineExceededError{}`
    ihave #PctxD : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
    · iPkgInit
    ihave %HdeD := deadlineExceeded_deTypedErr _ $$ PctxD HeD
    -- (reflect-ext) `DeadlineExceeded`'s value is `deadlineExceededError{}`: `errReflOk`
    ihave %HvD := deadlineExceeded_value _ $$ PctxD HeD
    iapply applyErrIs_valLeaf _ hl hIs hty hkey hG hF HdeD
      (by cases HvD; exact go_etcd_io.etcd.cache.v3.errReflOk_deadline _) $$ HDm

/-- **`rangeKeys`' context error (and its `%w` wrappings) is one the gRPC layer can take**
(`applyErrIs`; errorf-wrap, 2026-11-06, in place of `applyErrIs_errorf`, which learnt from
Perennial's model that it was a leaf), given the method-set fact of `*errors.errorString` (the
model's side of `fmt.ErrorfWrap`) and the context errors' (`applyErrIs_of_isCtxErr`). -/
theorem applyErrIs_ctxErrorf (err : GoInterface)
    (hleaf : ∀ x : Loc, errLeaf ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩) :
    mvcc.ctxErrorf (GF := GF) err ⊢
      (□ ∀ c : GoInterface, context.isCtxErr c -∗ applyErrIs c) -∗ applyErrIs err := by
  iunfold mvcc.ctxErrorf
  iapply applyErrIs_ctxWrap err hleaf

end lemmas

end EtcdGrove
end Perennial
