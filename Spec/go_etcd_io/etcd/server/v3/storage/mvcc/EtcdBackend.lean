/-
**mvcc over etcd's backend** (the design "mvcc's API over its storage abstraction", approved by the
user, 2026-11-06; `notes/mvcc-api-invariants.md`): mvcc's API (`Api.lean`) is stated over its
storage abstraction (`MvccStorage`, `mvccStorageFor`, `storageHook`, `storageReq`, `storageRest`,
`mvccReaderN`); this module makes etcd's backend one storage (`etcdStorage`) and states what is
etcd's backend's: the equations of the abstraction at it, the backend's open (`etcdStorage_open.law`,
with the store's layout `bridgeParams`), the backend data's image of a history (`mvccImage`), the
snapshot (`mvccImage_snapshot.law`: mvcc's code takes none, the server does, on its backend) and
the stopped backend (`mvccImage_stop.law`: what `backend.Close` gives back), the
registration of the store's write resource (`mvccW`), the client's rest of an opened backend
(`backendRest`) and the lease bucket's delete inside a write transaction. What the server imports;
inside mvcc's tree because it reads the abstraction's sealed definitions. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Snapshot
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Close
import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.SnapImage

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc
namespace api

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc

/-- **etcd's backend of the real instance `bk`, as a storage.** -/
@[no_expose] def etcdStorage (bk : KBReal) : MvccStorage := bk

theorem etcdStorage_inj {bk bk' : KBReal} (h : etcdStorage bk = etcdStorage bk') : bk = bk' := h

section imageOk
variable [GooseExts]

/-- **The backend data `D`'s buckets are the mvcc restore image of the history `L` compacted at `c`, recording an
unfinished compaction iff `u`** (I-B: what `restore()` reads back, `kvstore.go:330-423`): `mvccImage`'s pure part,
without the receipt (ledger 2026-12-11, "kveq skel reaches mvcc's internals"). Sealed; what a client may use of it
are the laws below. -/
@[no_expose] def mvccImageOk (D : backend.Data) (L : Log) (c : Int) (u : Bool) : Prop := snap.imageOk D L c u

/-- **A fresh backend's buckets are the image of the empty history** (no `Key` entry, no compaction record:
`restore()` of a new store, `kvstore.go:330-345`). -/
theorem mvccImageOk_fresh (D : backend.Data)
    (hk : ∀ k, backend.dget D go_etcd_io.etcd.server.v3.storage.schema.keyName k = none)
    (hs : backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName go!"scheduledCompactRev" = none)
    (hf : backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName go!"finishedCompactRev" = none) :
    mvccImageOk D mvccStart.log mvccStart.crev false :=
  snap.imageOk_fresh D hk hs hf

end imageOk

section vocabG
variable [GooseExts] [GooseInterp]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]

/-- **The backend data `D` is the image of the history `L` compacted at `c`, recording an unfinished
compaction iff `u`** (the scheduled compaction above the finished one), **and every change of `L` was
made by a step of the program** (round 16, the user: the receipt `⧖ (logCh L)` hidden in this
predicate, traced from the sender's store, `mvccImage_snapshot`, through the server's image
certificate, to the receiver's `etcdStorage_open`; persistent; opaque; on adoption: the image
`keyImage L D` when `c = -1`, else `lean`'s restore image, with the receipt. Formerly the pure
`imageOf`). Its obligations (the review of round
13, `restore`, `kvstore.go:365-423`): when the scheduled compaction is above the finished one, `c`
is the scheduled revision (the restore resumes it, so the Key bucket may be partly compacted); and
`L`'s last revision is the largest of the Key bucket's last revision and the two compaction
revisions. (Defined at stage 2, M2, 2026-11-05: the receipt and the image's facts,
`Api/SnapImage.lean`'s `imageOk`.) (#84 S2, 2026-12-03: stated over the global ghost state
`GooseGlobalGS`, which is all its body reads, so that it is one predicate on every machine of a
distributed run and in every generation; under `[HeapGS]` the instance is `hG.goose_globalGS`.) -/
@[no_expose] def mvccImage (D : backend.Data) (L : Log) (c : Int) (u : Bool) : IProp GF :=
  iprop(⧖ (logCh L) ∗ ⌜snap.imageOk D L c u⌝)

instance mvccImage_persistent (D : backend.Data) (L : Log) (c : Int) (u : Bool) :
    Persistent (mvccImage (GF := GF) D L c u) := by
  unfold mvccImage; infer_instance

/-- (B4-R R4 step 4, 2026-12-05) Timeless: a persistent receipt and a pure fact. (The crash-mode backend's payload
`srvKBWF`, over images, must be timeless to leave its commit invariant, `cmtKc_take`.) -/
instance mvccImage_timeless (D : backend.Data) (L : Log) (c : Int) (u : Bool) :
    Timeless (mvccImage (GF := GF) D L c u) := by
  unfold mvccImage; infer_instance

/-- **An image's pure part** (`mvccImage` without its receipt). -/
theorem mvccImage_imageOk (D : backend.Data) (L : Log) (c : Int) (u : Bool) :
    mvccImage (GF := GF) D L c u ⊢ ⌜mvccImageOk D L c u⌝ := by
  unfold mvccImage mvccImageOk
  iintro ⟨-, %h⟩
  ipureintro
  exact h

/-- `mvccImage` depends only on the `Key` bucket and the two compaction meta keys. -/
theorem mvccImage_congr {D1 D2 : backend.Data} {L : Log} {c : Int} {u : Bool}
    (hk : ∀ k, backend.dget D1 go_etcd_io.etcd.server.v3.storage.schema.keyName k =
               backend.dget D2 go_etcd_io.etcd.server.v3.storage.schema.keyName k)
    (hf : backend.dget D1 go_etcd_io.etcd.server.v3.storage.schema.metaName go!"finishedCompactRev" =
          backend.dget D2 go_etcd_io.etcd.server.v3.storage.schema.metaName go!"finishedCompactRev")
    (hs : backend.dget D1 go_etcd_io.etcd.server.v3.storage.schema.metaName go!"scheduledCompactRev" =
          backend.dget D2 go_etcd_io.etcd.server.v3.storage.schema.metaName go!"scheduledCompactRev") :
    mvccImage (GF := GF) D1 L c u ⊢ mvccImage D2 L c u := by
  unfold mvccImage
  iintro ⟨Hr, %h⟩
  iframe Hr
  ipureintro
  obtain ⟨rc, ents, h1, h2, h3, hrest⟩ := h
  exact ⟨rc, ents, fun k => (hk k).symm.trans (h1 k), hf.symm.trans h2, hs.symm.trans h3, hrest⟩

end vocabG

section vocab
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-! ### The abstraction at etcd's backend -/

theorem etcdStorage_val (bk : KBReal) :
    storageVal (etcdStorage bk) =
      interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
        #bk.be := by rfl

theorem etcdStorage_hook (bk : KBReal) (dq : DFrac) (f : GoFunc) :
    storageHook (GF := GF) (etcdStorage bk) dq f = backend.plHookAt bk.γB dq f := by rfl

theorem etcdStorage_hookIs (bk : KBReal) (f : GoFunc) :
    hookIs (GF := GF) (etcdStorage bk) f = backend.plHookRO bk.γB f := by rfl

theorem etcdStorage_req (bk : KBReal) (Pk X Y : IProp GF) :
    storageReq (etcdStorage bk) Pk X Y =
      iprop(□ (X -∗ Y) ∨ ∃ (W Pkh Sv : IProp GF) (Hk : backend.Data → IProp GF) (Pr : GMap GoString backend.BktData → IProp GF),
        backend.isBackendS bk.γB bk.P W Pk Pkh Sv bk.be Pr Hk ∗ backend.commitReq bk.γB bk.P Pk Pkh Sv bk.be X Y Pr Hk) := by
  rfl

theorem etcdStorage_reqD (bk : KBReal) (Pk X : IProp GF) (Y : backend.Data → IProp GF) :
    storageReqD (etcdStorage bk) Pk X Y =
      iprop(□ (X -∗ ∀ D, Y D) ∨ ∃ (W Pkh Sv : IProp GF) (Hk : backend.Data → IProp GF) (Pr : GMap GoString backend.BktData → IProp GF),
        backend.isBackendS bk.γB bk.P W Pk Pkh Sv bk.be Pr Hk ∗ backend.commitReqD bk.γB bk.P Pk Pkh Sv bk.be X Y Pr Hk) := by
  rfl

/-- (D11 (b) layer 2) **The backend's request at its held resources is the storage's.** -/
theorem storageReq_of_commitReq (bk : KBReal) (W Pk Pkh Sv X Y : IProp GF)
    (Pr : GMap GoString backend.BktData → IProp GF) {Hk : backend.Data → IProp GF} :
    backend.isBackendS bk.γB bk.P W Pk Pkh Sv bk.be Pr Hk ∗ backend.commitReq bk.γB bk.P Pk Pkh Sv bk.be X Y Pr Hk ⊢
      storageReq (GF := GF) (etcdStorage bk) Pk X Y := by
  rw [etcdStorage_req]
  iintro ⟨#Hb, #Hr⟩
  iright
  iexists W, Pkh, Sv, Hk, Pr
  iframe Hb Hr

/-- (D11 (b) layer 2) **The backend's relational request at its held resources is the storage's.** -/
theorem storageReqD_of_commitReqD (bk : KBReal) (W Pk Pkh Sv X : IProp GF) (Y : backend.Data → IProp GF)
    (Pr : GMap GoString backend.BktData → IProp GF) {Hk : backend.Data → IProp GF} :
    backend.isBackendS bk.γB bk.P W Pk Pkh Sv bk.be Pr Hk ∗ backend.commitReqD bk.γB bk.P Pk Pkh Sv bk.be X Y Pr Hk ⊢
      storageReqD (GF := GF) (etcdStorage bk) Pk X Y := by
  rw [etcdStorage_reqD]
  iintro ⟨#Hb, #Hr⟩
  iright
  iexists W, Pkh, Sv, Hk, Pr
  iframe Hb Hr

theorem etcdStorage_synced (bk : KBReal) (D : backend.Data) :
    storageSynced (GF := GF) (etcdStorage bk) D = backend.bSynced bk.γB D := by rfl

theorem etcdStorage_rest (bk : KBReal) :
    storageRest (GF := GF) (etcdStorage bk) =
      iprop([∗list] _x ∈ List.replicate (backend.rdStockN - 2) (), backend.bOpen bk.γB backend.rdOpen) :=
  by rfl

theorem mvccReaderN_eq : mvccReaderN = backend.rdStockN - 7 := by rfl

/-! ### etcd's backend's own vocabulary -/

/-- **The write invariant a store's backend must be opened with**, at the registration name `gx`
(the `W` of `backend.New`/`storage.OpenSnapshotBackend`; sealed: the batch lock's late-bound
resource `lateW gx`, defined at stage 2, M3, 2026-11-05). -/
@[no_expose] def mvccW (gx : GName) : IProp GF := lateW gx

/-- **The right to register a store at `gx`** (exclusive; sealed: `lateReg gx`
and the right to register the batch predicate), allocated before the backend is opened (`mvccW_alloc`). -/
@[no_expose] def mvccWReg (gx : GName) : IProp GF :=
  iprop(lateReg gx ∗ savedPredOwn (prSlot gx) (DFrac.own 1) (fun _ : backend.Data => iprop(True)))

/-- **A compacting store is registered at `bk`'s registration name** (persistent; sealed: the
registration slot `bk.gx` set, discarded, to a store whose backend is `bk`, `bk.cm`; 2026-12-05, the
batch lock's image row, `notes/specs-only/ledger.md`). From `mvccRegd_open.law`, by the batch lock's
holder; what `mvccImage_commit.law` reads the store by. -/
@[no_expose] def mvccRegd (bk : KBReal) : IProp GF :=
  iprop(∃ (s : Loc) (γ : StoreNames), dghostVar bk.gx DFrac.discard (some (s, γ)) ∗
    ⌜γ.kb = some bk ∧ bk.cm = true⌝)

instance mvccRegd_persistent (bk : KBReal) : Persistent (mvccRegd (GF := GF) bk) := by
  unfold mvccRegd; infer_instance

/-- **The store registered at `bk` has committed the history `L`, compacted at least at `c`**
(persistent; a lower bound; sealed: the registered store's certificate of `L`, `idxCert`, and the
lower bound of its records' compaction revision; 2026-12-05). Two are of histories in prefix order
(`mvccStLb_prefix.law`). -/
@[no_expose] def mvccStLb (bk : KBReal) (L : Log) (c : Int) : IProp GF :=
  iprop(∃ (s : Loc) (γ : StoreNames), dghostVar bk.gx DFrac.discard (some (s, γ)) ∗
    idxCert γ.idx L ∗ monoNatLbOwn γ.rcl (mvcc.crevN c))

instance mvccStLb_persistent (bk : KBReal) (L : Log) (c : Int) :
    Persistent (mvccStLb (GF := GF) bk L c) := by
  unfold mvccStLb; infer_instance

/-- **What the client keeps of an opened backend** after the store's part: its stop channels, its
hook's exclusive half at `nil` (to set, or to freeze at `nil`), its other buckets' rights (lease,
alarm, auth, membership), the reader pool (`rdPool`), the auth store's share of the reader slots
(`rdAuth`, `lean`'s N4, at the `lean` merge 2026-11-06), and `K`. (The `lean` merge, 2026-11-06:
the stop channels at some client resources, `isStopChansE`, since `lean`'s `isStopChans` names the
batch lock's `W Pk`; MERGE-TODO(shutdown): a client that needs `Close`'s `bStopView` at the store's
own `W := mvccW gx` needs them at it: settled with the API's `Close`, the plan's risk 1.) (The store's reader slots' open
shares come back at the `Restore` that replaces the backend, and, after the store's `Close`, from
`mvccClosed_rest.law` with every reader token: the reader tokens, 2026-11-06.) Sealed; its parts by `backendRest_open.law` (the tester's migration, 2026-11-06, G1: until
then opaque at `True`, which left the client no hook to set, no lessor and no `K`). -/
@[no_expose] def backendRest (γB : backend.BNames) (P : backend.BParams) (K : backend.BNames → IProp GF)
    (b : Loc) (D : backend.Data) : IProp GF :=
  iprop(backend.isStopChansE γB P b ∗ K γB ∗ backend.plHook γB func.nil ∗
    backend.rbOwn γB (backend.rbData P D) ∗ backend.rdPool γB P b ∗ backend.rdAuth γB P b)

/-- (D67 step 3b) **The read the real backend's storage lends its hook** is its batch-lock read (`rtHeldBL`). -/
theorem storageBL_etcd (bk : KBReal) :
    storageBL (GF := GF) (etcdStorage bk) = backend.rtHeldBL bk.γB bk.P bk.be := by
  unfold storageBL etcdStorage; rfl

end vocab

section gen
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors}
variable [sem : go.Semantics]

/-- **`mvccImage` is the same at every generation** (both at the Go context `lctx` of the program's
instances) (D6-T7, the coordinator's option (a), 2026-11-25;
ledger, "T6's `snapDir_crash.law` keeps the image predicate `img` of the old generation"): its body, the
receipt `⧖` and a pure fact, reads only the global ghost state (`GooseGlobalGS`'s `AllG` and
`ReceiptGS`), never the generation's (`GooseLocalGS`). What a crash law needs to carry an image
certificate from the old generation to the new one; the predicate stays sealed. -/
theorem mvccImage_gen (G : GooseGlobalGS HasLC.hasLC GF) (L L' : GooseLocalGS GF) (D : backend.Data)
    (Lg : Log) (c : Int) (u : Bool) :
    mvccImage (Gg := (⟨G, { L with goose_go_local_context := lctx }⟩ : HeapGS HasLC.hasLC GF).goose_globalGS)
        D Lg c u ⊣⊢
      mvccImage (Gg := (⟨G, { L' with goose_go_local_context := lctx }⟩ : HeapGS HasLC.hasLC GF).goose_globalGS)
        D Lg c u :=
  .rfl

end gen

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **A registration name**, before the backend is opened, with the store's write invariant the
backend is opened at (`backend.New`'s `W := mvccW gx`; stage 2, 2026-11-05: the registration alone
left the client no `mvccW gx` to open the backend with). -/
abbrev mvccW_alloc.law : Prop := ⊢ |==> ∃ gx : GName, mvccWReg (GF := GF) gx ∗ mvccW gx

/-- **A backend share's backend is open at the store's write invariant** (the server's migration,
2026-11-05: decided by the coordinator, for `lessor.Revoke`'s batch-transaction calls): `B`'s
persistent `isBackend` at `mvccW bk.gx` (the registration name the backend was opened with) and the
batch lock's invariant `Pk`. -/
abbrev mvccBackend_isBackend.law : Prop :=
  ∀ (γ : MvccName) (q : Qp) (bk : KBReal) (Pk : IProp GF),
    mvccBackend (GF := GF) γ q (etcdStorage bk) Pk ⊢
      □ ∃ Pr : GMap GoString backend.BktData → IProp GF, backend.isBackend bk.γB bk.P (mvccW bk.gx) Pk bk.be Pr

/-- **What the client keeps of an opened backend, opened** (the tester's migration, 2026-11-06, G1:
decided by the coordinator): `backendRest`'s parts, `newPostKP`'s beyond the store's: the stop
channels, `K`, the hook's exclusive half at `nil` (`SetTxPostLockInsideApplyHook`, or freezing it),
the tracked buckets' rights (`NewLessor`'s `rbPart`), the reader pool and the auth store's share. -/
abbrev backendRest_open.law : Prop :=
  ∀ (γB : backend.BNames) (P : backend.BParams) (K : backend.BNames → IProp GF) (b : Loc)
    (D : backend.Data),
    backendRest (GF := GF) γB P K b D ⊢
      backend.isStopChansE γB P b ∗ K γB ∗ backend.plHook γB func.nil ∗
        backend.rbOwn γB (backend.rbData P D) ∗ backend.rdPool γB P b ∗ backend.rdAuth γB P b

/-- **The store's part of an opened backend** (decision 2, the user, 2026-11-03: over the store's
needs, at any opener; the review of round 13's decisions: at the pooled post): what a backend's
opener returns with its reader slots pooled (`backend.newPostKP`, at whatever the client
keeps, `K`: `backend.New`'s at boot, `K := bFresh`; `storage.OpenSnapshotBackend`'s when applying a
snapshot, `K := snapOpenK`), opened at the store's write invariant `W := mvccW gx` over data `D` that
is the image of the history `L` compacted at `c` (`mvccImage`, with its receipt), with the
registration, and the
store's part of the backend's payment rights, in the backend's own terms: two write-back tokens (for
`NewStore`'s own writes) and the receipt-paid supply every later write-back and the compaction's job
draw on (`□ (⧗ 1 ={⊤}=∗ wbTok)`: on `lean` one stock, shared with the server's own writes, backs
it), and the open shares of the store's counted reader slots (`rdStockN - 2` of `bOpen rdOpen`; the
pool, `rdPool`, stays the client's), gives the store's resources and the client's rest, and two of
the counted slots' tokens (`rdTok`) for the client's own long-lived readers (the server's request,
2026-11-06, decided by the coordinator: its apply thread's writes and its storage-version monitor,
each `rdTok ∗ bOpen rdOpen` with an open share the client keeps). At boot they
come from `bFresh`; the snapshot path supplies them from where its proof holds them. `keySized` (fewer than `2 ^ 62` keys) stays an assumption,
as today. (The design "mvcc's API over its storage abstraction", approved by the user,
2026-11-06: in place of the API's `mvccBackendFor_open.law`, here, at a real instance `bk` in
compaction mode whose configuration has mvcc's layout, `bridgeParams bk.P`, which the server
holds.) -/
abbrev etcdStorage_open.law : Prop :=
  ∀ (bk : KBReal) (Pk K : backend.BNames → IProp GF) (D : backend.Data) (L : Log) (c : Int) (u : Bool),
  bridgeParams bk.P → leaseParams bk.P → bk.cm = true →
  □ (∀ γ b', keySized (GF := GF) γ bk.P b') ∗ mvccImage D L c u ∗
    backend.newPostKP bk.γB bk.P (fun _ => mvccW bk.gx) Pk K bk.be D ∗ mvccWReg bk.gx ∗
    backend.wbTok bk.γB ∗ backend.wbTok bk.γB ∗ □ (⧗ 1 ={⊤}=∗ backend.wbTok bk.γB) ∗
    ([∗list] _x ∈ List.replicate (backend.rdStockN - 2) (), backend.bOpen bk.γB backend.rdOpen) ={⊤}=∗
    mvccStorageFor (etcdStorage bk) (Pk bk.γB) L c u ∗ backendRest bk.γB bk.P K bk.be D ∗
    backend.rdTok bk.γB bk.P bk.be ∗ backend.rdTok bk.γB bk.P bk.be

/-- **A fresh backend's data is the image of the empty history** (round 16: `New`'s and
`NewStore`'s backend, `etcdStorage_open` at `mvccStart`): no change, so the receipt `⧖ 0`,
which Perennial allocates under an update (`preceipt_zero`; the review of round 16, F3). -/
abbrev mvccImage_fresh.law : Prop :=
  ∀ D : backend.Data, (∀ k, backend.dget D mvcc.keyName k = none) →
    backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName mvcc.schedKeyBytes = none →
    backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName mvcc.finKeyBytes = none →
    ⊢ |==> mvccImage (GF := GF) D mvccStart.log mvccStart.crev false


/-- **The lease bucket's delete inside a write transaction** (round 14, A5: `lessor.Revoke` deletes
the lease's record on the backend's batch transaction between the range deleter's `Write` and the
transaction's `End`, so that the keys' deletes and the lease's commit together): while the write
transaction is open (it holds the batch lock), an `UnsafeDelete` of the Lease bucket on the
backend's batch transaction, over the bucket rights the client owns (`backend.rbPart`, the
lessor's), leaves the store's backend as it was and the transaction able only to end (the
backend's batch session admits only `Unlock` after an `UnsafeDelete`, and the delete forces a commit
at `End`: the review of round 14): what comes back is `End` for the transaction, as
`Txn.End.contract` states it at a write view, **once** (2026-11-06: a one-shot wand, until then a
Hoare triple, which is persistent: it would let `End` run twice on one transaction, whose second
`Unlock` of the batch lock panics, so the law was false; `lessor.Revoke` calls it once). ((O5), 2026-12-05) `End`'s batch-lock invariant comes from the caller's update
`Q -∗ |={⊤}=> Pk ∗ Z`, on the commit's `Q`, as in `Txn.End.contract` ((S), 2026-12-08). -/
abbrev mvccTxn_leaseDelete.law : Prop :=
  ∀ (tw : GoInterfaceOk) γ trace σ pend (q : Qp) (bk : KBReal) (Pk : IProp GF) (t : Loc)
    (b : GoInterface) (key : GoSlice) (k : GoString) (dq : DFrac) (S : GoString → Prop)
    (r : GMap GoString backend.BktData) (Φ : val → IProp GF),
  S leaseName →
  mvccTxn (GF := GF) (GoInterface.ok tw) γ trace (.write σ pend) ∗ mvccBackend γ q (etcdStorage bk) Pk ∗
    backend.bF go!"batchTx" bk.be ↦□ t ∗
    globalAddr go_etcd_io.etcd.server.v3.storage.schema.Lease ↦□ b ∗ key ↦*{dq} k ∗
    backend.rbPart bk.γB S r ∗
    ▷ (mvccBackend γ q (etcdStorage bk) Pk -∗ key ↦*{dq} k -∗ backend.rbPart bk.γB S (rbDel r leaseName k) -∗
        (∀ (Q Z : IProp GF) (Ψ : val → IProp GF),
          isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
              mvccBackend γ q (etcdStorage bk) Pk ∗ (Q -∗ |={⊤}=> Pk ∗ Z) ∗
              AU <{ ∃∃ (σ1 : MvccState), mvccState γ σ1 }> @ ⊤ \ ↑mvccN, ∅
                <{ ⌜σ1 = σ⌝ ∗ mvccState γ (σ1.notify pend) ∗ ⧖ (logCh (σ1.log ++ [pend])), COMM
                    AU <{ ∃∃ (σ2 : MvccState), mvccState γ σ2 }> @ ⊤ \ ↑mvccN, ∅
                      <{ ⌜σ2 = σ.notify pend⌝ ∗ mvccState γ σ2.commitPending, COMM Q }> }> -∗
            ▷ (mvccReaders γ 1 ∗ mvccBackend γ q (etcdStorage bk) Pk ∗ Z -∗ Ψ #()) -∗
            WP (App (Val #(methods tw.ty go!"End" tw.v)) (Val #())) {{ Ψ }}) -∗ Φ #()) ⊢
  WP (App (App (Val #(methods (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) go!"UnsafeDelete" #t))
      (Val #b)) (Val #key)) {{ Φ }}

end laws

section snapshot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **A snapshot of the store's backend is the image of the store's history** (round 16, G3: the
sender's side of `mvccImage`, `createMergedSnapshotMessage`'s `s.be.Snapshot()`; derived from
`backend.Snapshot`'s triple). With the whole backend share held through the call (no step that
changes the history runs: each takes a share), by the caller's update at the state (nothing
pending; the state unchanged), the snapshot's data `D` is the image of that state's history and
compaction, with the store's receipt inside (`mvccImage`), recording an unfinished compaction iff
`u`; and the caller's own observation `Q` of the backend's hook keys `d` and tracked buckets `r`,
from its `R` and the batch lock's invariant `Pk`, as `backend.Snapshot`'s. Not a pin predicate (the
server draft's proposal): the update at the state is the API's one shape for reading it.

**A compacted store too** (the user's decision, 2026-11-04, on the review of round 16's F1):
`backend.Snapshot`'s observation is handed the compaction keys' committed values (`fkdOwn`, the
client's half inside `fkOwn`, which the store's compaction keeps), so the image's compaction
revisions and `u` are the store's. (R8, 2026-11-08, the second `lean` merge: `backend.Snapshot`'s
restated pre, `notes/begin-tok-plan.md`: the caller's `threadTok`, held by the snapshot's reader
slot until `Close`, and `[ThreadBoundLe GF (2 ^ 29)]`, passed through.) (#102 item 11 stage 2,
2026-12-22) And at a backend opened over well-formed values (`hvV` at `true`), the snapshot's data has
well-formed values (`hvWfD`), the stored storage version's bound among them. -/
abbrev mvccImage_snapshot.law : Prop :=
  backend.backend.Snapshot.spec (GF := GF) (hG := hG) →
  ∀ [ThreadBoundLe GF (2 ^ 29)] (kv : GoInterface) (γ : MvccName) (bk : KBReal) (Pk : IProp GF)
    (qo : Qp) (R : IProp GF)
    (Q : GMap (GoString × GoString) GoString → GMap GoString backend.BktData → Prop)
    (Φ : MvccState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isMvcc kv γ ∗ mvccBackend γ 1 (etcdStorage bk) Pk ∗ backend.bOpen bk.γB qo ∗ backend.wbTok bk.γB ∗
      threadTok ∗ backend.rdTok bk.γB bk.P bk.be ∗ R ∗
      □ (∀ (d : GMap (GoString × GoString) GoString) (r : GMap GoString backend.BktData),
        R -∗ Pk -∗ backend.hkOwn bk.γB d -∗ backend.rbOwn bk.γB r -∗ ⌜Q d r⌝) ∗
      AU <{ ∃∃ (σ : MvccState), mvccState γ σ ∗ ⌜σ.pending = none⌝ }>
        @ ⊤ \ ↑mvccN, ∅ <{ mvccState γ σ, COMM Φ σ }> }}
    (App (Val (bk.be @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty
      @!! go!"Snapshot")) (Val #()))
  {{ (sp : Loc) (D : backend.Data),
      RET #(interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.snapshot.ty) #sp);
      backend.snapOpen sp D ∗ backend.bOpen bk.γB qo ∗ backend.rdTok bk.γB bk.P bk.be ∗ R ∗
      mvccBackend γ 1 (etcdStorage bk) Pk ∗ ⌜Q (backend.hkData bk.P D) (backend.rbData bk.P D)⌝ ∗
      (backend.hvV bk.γB true -∗ ⌜backend.hvWfD bk.P D⌝) ∗
      ∃ (σ : MvccState) (u : Bool), Φ σ ∗ mvccImage D σ.log σ.crev u }}

end snapshot

section stop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **The stopped backend's data is the image of the store's history** (2026-11-07: the stopped
counterpart of `mvccImage_snapshot.law`, for etcd's server at shutdown, `EtcdServer.Cleanup`'s
`s.be.Close()`). With what `backend.Close` gives back at the store's write invariant (`bStopView` at
`W := mvccW bk.gx`, as the backend was opened, `etcdStorage_open.law`: the stopped batch lock's
client resources and its ghost shares at the data `D` its file holds) and the whole backend share,
by the caller's update at the state (nothing pending; the state unchanged), `D` is the image of that
state's history and compaction, with the store's receipt inside (`mvccImage`), recording an
unfinished compaction iff `u`; the share and the stopped lock's resources given back. The store need
not be closed (`KV.Close`; after it the law holds too): the stopped lock's resource `mvccW bk.gx` is
the store's writer's, which the caller holds, so no write commits after `D`; the whole share pins the
store's backend to `bk` (no `Restore` runs). -/
abbrev mvccImage_stop.law : Prop :=
  ∀ (kv : GoInterface) (γ : MvccName) (bk : KBReal) (Pk : IProp GF) (D : backend.Data)
    (Φ : MvccState → IProp GF),
  isMvcc kv γ ∗ mvccBackend γ 1 (etcdStorage bk) Pk ∗
    backend.bStopView bk.γB bk.P (mvccW bk.gx) Pk D ∗
    AU <{ ∃∃ (σ : MvccState), mvccState γ σ ∗ ⌜σ.pending = none⌝ }>
      @ ⊤ \ ↑mvccN, ∅ <{ mvccState γ σ, COMM Φ σ }> ={⊤}=∗
  mvccBackend γ 1 (etcdStorage bk) Pk ∗ backend.bStopView bk.γB bk.P (mvccW bk.gx) Pk D ∗
    ∃ (σ : MvccState) (u : Bool), Φ σ ∗ mvccImage D σ.log σ.crev u

end stop

section commit
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-! ### The batch lock's image at a commit (2026-12-05, `notes/specs-only/ledger.md`)

The server's image certificate keeps, in its batch lock's invariant, the image of what the backend
holds while the lock is free: its holder reads it at each `Unlock` (`mvccImage_commit.law`) and the
certificate law only reads that row at the free point. -/

/-- **The batch lock's holder registers the store** (persistent result): with the store's backend
share and the lock's resource, the store over `bk` is registered (`mvccRegd`), the resources given
back. A store opened by `NewStore` or `Restore` is registered at its first `Unlock`; until then the
holder registers it here. -/
abbrev mvccRegd_open.law : Prop :=
  ∀ (kv : GoInterface) (γ : MvccName) (q : Qp) (bk : KBReal) (Pk : IProp GF),
  isMvcc kv γ ∗ mvccBackend γ q (etcdStorage bk) Pk ∗ mvccW bk.gx ={⊤}=∗
    mvccBackend γ q (etcdStorage bk) Pk ∗ mvccW bk.gx ∗ □ mvccRegd bk

/-- **At a commit, the backend's data is the image of the registered store's history** (the batch
lock's holder at `Unlock`: no write transaction open, as it holds the lock's resource): with the
lock's resource, its quarter of the readers' view `viewAtD` at the snapshot data of `S` with the
deleted entries `X`, its halves of `X` and of the compaction keys' values, `S` is the image of some
history `L` compacted at `c`, recording an unfinished compaction iff `u` (the store's receipt
inside), and the store has committed `L` (`mvccStLb`). -/
abbrev mvccImage_commit.law : Prop :=
  ∀ (bk : KBReal) (S : backend.Data) (X : backend.VData),
  □ mvccRegd (GF := GF) bk ∗ mvccW bk.gx ∗ backend.viewAtD bk.γB bk.P (backend.sData bk.P S) X ∗
    backend.dlsOwn bk.γB X ∗ backend.fkdOwn bk.γB (backend.fkVals S) ⊢
  ∃ (L : Log) (c : Int) (u : Bool), □ mvccImage S L c u ∗ mvccStLb bk L c

/-- **The registered store's committed histories are in prefix order.** -/
abbrev mvccStLb_prefix.law : Prop :=
  ∀ (bk : KBReal) (L : Log) (c : Int) (L' : Log) (c' : Int),
  mvccStLb (GF := GF) bk L c ∗ mvccStLb bk L' c' ⊢ ⌜L <+: L' ∨ L' <+: L⌝

/-- **At a commit, the backend's data is the image of the client's state, at any mask holding
mvcc's** (`mvccImage_commit.law` at the apply thread's state `σ`; 2026-12-05,
`notes/specs-only/ledger.md`): with a fraction `q` of the store's backend share (which excludes the
frozen and the restoring writer and pins the store's backend to `bk`) and the lock's resource (which
excludes an open write transaction), nothing is pending, the store is registered at `bk`, and `S` is
the image of `σ`'s history compacted at `σ.crev`; the resources given back. It runs inside bbolt's
commit accessor, whose mask leaves `mvccN` open. -/
abbrev mvccImage_commitE.law : Prop :=
  ∀ (E : CoPset) (kv : GoInterface) (γ : MvccName) (σ : MvccState) (q : Qp) (bk : KBReal)
    (Pk : IProp GF) (S : backend.Data) (X : backend.VData),
  ↑mvccN ⊆ E →
  isMvcc kv γ ∗ mvccState γ σ ∗ mvccBackend γ q (etcdStorage bk) Pk ∗ mvccW bk.gx ∗
    backend.viewAtD bk.γB bk.P (backend.sData bk.P S) X ∗ backend.dlsOwn bk.γB X ∗
    backend.fkdOwn bk.γB (backend.fkVals S) ={E}=∗
  mvccState γ σ ∗ mvccBackend γ q (etcdStorage bk) Pk ∗ mvccW bk.gx ∗
    backend.viewAtD bk.γB bk.P (backend.sData bk.P S) X ∗ backend.dlsOwn bk.γB X ∗
    backend.fkdOwn bk.γB (backend.fkVals S) ∗
    ⌜σ.pending = none⌝ ∗ □ mvccRegd bk ∗ ∃ u : Bool, □ mvccImage S σ.log σ.crev u

end commit


end api
end mvcc
end EtcdGrove
end Perennial
