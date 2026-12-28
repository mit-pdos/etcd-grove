/-
**The WAL, as the server uses it** (a trust-boundary API, 2026-11-03; approved by the user after
three review rounds, a `spec-reviewer` twice and the `axiom` skill: `notes/decisions.md`, "The WAL's
API"). Lean-first.

The contract over a `serverstorage.Storage` `st` writing the WAL `storage.walOf st`
(`isWalStorage`, sealed, one law per operation), and an opened WAL (`walOpened`, what `bootstrap`'s
contract gives). Its vocabulary (the records and their model, a directory's state, the purge's
right) is `storage/WalRecs.lean`.

NOT YET IN USE: R2b-1's next stage puts `isWalStorage` in place of today's `isRNWal`
(`InvRaftNode.lean`) in `NewStorage`'s contract (`rnNewStorageOk`), and `walOpened` in `bootstrap`'s
(`bootOk`), with the durability invariant the raft loop and the apply thread keep
(`InvWal.lean`), as the user approved (2026-11-03): (1) `NewStorage`'s contract gives this one;
(2) `bootstrap`'s first start takes the member's fresh areas (`wal.bootRes`; `dataDirFresh` until
2026-11-24) and gives `walOpened … walFresh` and
`walPurgeRight`, the restart takes `walFiles` and gives `walOpened … σ` and `walPurgeRight` (scope:
`ForceNewCluster` off); (3) `srvFiles` is `∃ cid, walFiles` of the WAL directory (since wal-link P2 the dedicated `srvWalDirOf dd`) `∗` the
backend file; (4) `storage.Release` takes `walBaseLb`; (5) `purgeFile` takes and returns
`walPurgeRight`; (6) the examples' members start with their WAL directories fresh.

**What the WAL is to the server.** The server writes raft's durable state through a
`serverstorage.Storage` over a `*wal.WAL`: `Save(hs, ents)`, `SaveSnap(snap)` (the raft loop for a
received snapshot, the apply thread for its own), `Sync`, `Close` (the raft loop's `onStop`),
`Release` (after a snapshot; the server's purge then removes the WAL files no lock keeps). A
restart's `bootstrap` opens the WAL at its snapshot record of the highest index at or below the
saved commit and reads it back (`ReadAll`). **Out of the API:** `MinimalEtcdVersion` (a downgrade's
check), `wal.Repair` (a torn write, never left by `Close`), `UnsafeNoFsync` (one process).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecs
public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecsH
public import Proof.go_etcd_io.etcd.server.v3.storage.WalAreaFresh
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftMsg
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.raft.v3.InvPbSnapSet
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWal
public import Proof.go_etcd_io.etcd.server.v3.storage.StorageRep
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter__ReleaseSnapDBs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A reader token of the storage `st`'s lock, over the open WAL `h`** (wal-link L3, 2026-11-19; exclusive):
`serverstorage`'s `Save`, `SaveSnap`, `Sync` and `Release` hold the storage's read lock (`storage.go:62-98`),
so each caller holds a reader token; `NewStorage` hands two (the raft loop's and the apply thread's:
`rnNewStorageOk`). -/
def walStorRd (st : GoInterface) (h : WalH GF) : IProp GF :=
  iprop(∃ p : Loc,
    ⌜st = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.storage.ty) #p⌝ ∗
    storage.storageRd p h.w)

/-- **What `Save` takes of an entry content `c`, into a WAL of flag `sized`** (wal-link L3): valid unknown
fields, a non-empty encoding below layer 1's record bound `2 ^ 40` (what the server's codec writes as the
wrap `walEntW c`, `walEntInW`), at `sized` of bounded size (`entSizeOk`), and an index below the largest
(layer 1's `Save` premise; raft's room `σ.last ≤ 2^61-1` gives it). -/
def walSaveEntOk (sized : Bool) (c : EntryC) : Prop :=
  ufWire entrySchema c.uf ∧ 0 < entrySize c ∧ entrySize c < 2 ^ 40 ∧ (sized = true → entSizeOk c) ∧
    uint.nat c.model.Index' < 2 ^ 64 - 1

/-- **The WAL contract** (sealed; proved, wal-link L3, 2026-11-19: `rnNewStorageOk` from `NewStorage` and the
storage's specs over the real WAL): the storage `st`, an interface value, over the open WAL `h` and the
snapshotter `ss`. Its operations are the laws below (`walSaveHist_spec`, `walSaveSnap_spec`, `walSync_spec`,
`walRelease_spec`, `walClose_spec`, and the crash-aware `Close` `walCloseK_spec`, with which a lent start's stop closes
the WAL in place). Every law takes a share of the WAL (`storage.walOpen h q`, the whole for
`Close`) and, but `Close`, a reader token of the storage's lock (`walStorRd`); the records move by an atomic
update at the WAL's client mask (`WalFs.walAuMask`); no I/O error arm (every inode is in the run's
no-I/O-error set, `h.cov`). `Save` saves frozen entry contents (`entRoC`, `walSaveEntOk`) after raft's
canonical hard state (`hsOptC`), or (fork fix 0009, approved by the user 2026-11-19) refuses a batch whose
`proto.Size`s plus 64 each pass `MaxSaveBatchBytes` before it commits anything (the share, the token and the
update back); `SaveSnap` a frozen metadata whose record bytes are the canonical ones (`walSnapCanon`, F2) and
gives the synced record's witness (`walSnapRec`), which `Release` takes; `Close` leaves the WAL's files
(`walFiles`). The storage is a `*storage` over the snapshotter `ss` (its field `s`: what ties the
snapshotter to the storage, `isWalStorage_ss_agree`, as `rnStorageOf` did until wal-link L3). -/
@[no_expose] def isWalStorage (st : GoInterface) (h : WalH GF) (ss : Loc) : IProp GF :=
  iprop((∃ p : Loc,
      ⌜st = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.storage.ty) #p⌝ ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.storage go!"s" p ↦□ ss) ∗
    ∃ si : GoInterfaceOk, ⌜st = GoInterface.ok si⌝ ∗
    □ (∀ (sized : Bool) (q : Qp) (hp : Loc) (hs : HardStateM) (sl : GoSlice) (esL : List Loc)
        (cs : List EntryC) (Q : WalHist → IProp GF),
      {{ storage.walOpen h q ∗ walStorRd st h ∗ hsOptC hp hs ∗ sl ↦*□ esL ∗
          ([∗list] l; c ∈ esL; cs, entRoC l c) ∗ ⌜∀ c ∈ cs, walSaveEntOk sized c⌝ ∗
          (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ Hs : WalHist, walHistH h Hs sized }>
            @ WalFs.walAuMask, ∅
            <{ walHistH h (Hs ++ [WalOpG.save hs (cs.map EntryC.model)]) sized,
              COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q Hs }>) }}
        (App (App (Val #(methods si.ty go!"Save" si.v)) (Val #hp)) (Val #sl))
      {{ (err : GoInterface), RET #err;
          (⌜err = GoInterface.nil⌝ ∗ storage.walOpen h q ∗ walStorRd st h ∗ ∃ Hs : WalHist, Q Hs ∗ (letI := h.W; WalFs.walLenLb h.w h.dir h.γ.inc (Hs.length + 1)) ∗
            (⌜walMustSync Hs hs (cs.map EntryC.model)⌝ -∗
              (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc (Hs.length + 1)))) ∨
          (⌜err ≠ GoInterface.nil ∧ maxSaveBatch < (cs.map (fun c => entrySize c + 64)).sum⌝ ∗ errReadable err ∗
            storage.walOpen h q ∗ walStorRd st h ∗
            (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ Hs : WalHist, walHistH h Hs sized }>
              @ WalFs.walAuMask, ∅
              <{ walHistH h (Hs ++ [WalOpG.save hs (cs.map EntryC.model)]) sized,
                COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q Hs }>)) }}) ∗
    □ (∀ (sized : Bool) (q : Qp) (sn mp : Loc) (dq : DFrac) (m : SnapMetaC) (al : Bool)
        (Q : WalHist → IProp GF),
      {{ storage.walOpen h q ∗ walStorRd st h ∗
          sn.[go_etcd_io.raft.v3.raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ metaRoC mp m ∗
          ⌜m.index.isSome ∧ m.term.isSome ∧ storage.metaWalC m = walSnapCanon m.model al⌝ ∗
          ⌜m.model.Index' = W64 0 ∨ m.confState.isSome = true⌝ ∗
          ⌜uint.nat m.model.Index' < 2 ^ 64 - 1 ∧ (walSrvMr.encSnap m.model al).length < 2 ^ 40⌝ ∗
          (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ Hs : WalHist, walHistH h Hs sized }>
            @ WalFs.walAuMask, ∅
            <{ walHistH h (Hs ++ [WalOpG.snap m.model al]) sized,
              COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q Hs }>) }}
        (App (Val #(methods si.ty go!"SaveSnap" si.v)) (Val #sn))
      {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ storage.walOpen h q ∗ walStorRd st h ∗
          sn.[go_etcd_io.raft.v3.raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗
          ∃ Hs : WalHist, Q Hs ∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc (Hs.length + 1)) ∗
            walSnapRec h Hs.length m.model }}) ∗
    □ (∀ (q : Qp) (n : Nat), {{ storage.walOpen h q ∗ walStorRd st h ∗ (letI := h.W; WalFs.walLenLb h.w h.dir h.γ.inc n) }}
        (App (Val #(methods si.ty go!"Sync" si.v)) (Val #()))
      {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ storage.walOpen h q ∗ walStorRd st h ∗
          (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n) }}) ∗
    □ (∀ (q : Qp) (sn mp : Loc) (dq dq' : DFrac) (md : SnapshotMetadataM) (sd : GoString) (γd γh : GName) (qh : Qp)
        (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) (i : Nat) (m : SnapshotMetadataM)
        (Q : IProp GF),
      ⌜m.Index' = md.Index'⌝ -∗
      {{ storage.walOpen h q ∗ walStorRd st h ∗
          sn.[go_etcd_io.raft.v3.raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOpt mp dq' md ∗
          snap.isSnapshotter ss sd ∗ snapDirInvG sd γd γh img Rm ∗ snapDirShare γh qh ∗
          □ (∀ j : w64, ⌜uint.Z j < uint.Z md.Index'⌝ -∗ Rm j) ∗
          walSnapRec h i m ∗
          (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
            AU <{ ∃∃ (Hs : WalHist) (s : Bool), walHistH h Hs s }> @ WalFs.walAuMask, ∅
              <{ walHistH h Hs s, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q }>) }}
        (App (Val #(methods si.ty go!"Release" si.v)) (Val #sn))
      {{ (err : GoInterface), RET #err; storage.walOpen h q ∗ walStorRd st h ∗
          sn.[go_etcd_io.raft.v3.raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOpt mp dq' md ∗ Q ∗
          snapDirShare γh qh ∗ ⌜err = GoInterface.nil ∨ ¬ snap.dirReadOk ss⌝ }}) ∗
    □ (∀ (sized : Bool) (σ : StorContents) (id cid : w64) (Hs : WalHist),
      {{ storage.walOpen h 1 ∗ walHistH h Hs sized ∗ walMetaIs h id cid ∗ walPurgeRight h ∗
          ⌜walFoldChkFrom walFresh (walLive Hs) = some σ ∧ walCommitLeFrom walFresh (walLive Hs) ∧ σ.b ≤ σ.commit⌝ }}
        (App (Val #(methods si.ty go!"Close" si.v)) (Val #()))
      {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ walFilesAt h.toWalA id cid σ Hs sized }}) ∗
    -- (etcd_safe P5, 2026-11-26) the crash-aware `Close`: the records stay where the caller keeps them
    □ (∀ (Q : IProp GF),
      {{ storage.walOpen h 1 ∗ walPurgeRight h ∗
          (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
            AU <{ ∃∃ (Hs : WalHist) (s : Bool), walHistH h Hs s }> @ WalFs.walAuMask, ∅
              <{ walHistH h Hs s, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q }>) }}
        (App (Val #(methods si.ty go!"Close" si.v)) (Val #()))
      {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ Q }}))

instance isWalStorage_persistent (st : GoInterface) (h : WalH GF) (ss : Loc) :
    Persistent (isWalStorage (GF := GF) st h ss) := by
  unfold isWalStorage; infer_instance

/-- **The WAL contract from its laws** (wal-link L3): each law, under a persistent context `R` (the storage's
facts, `rnNewStorageOk_holds`), gives the contract. -/
theorem isWalStorage_intro (R : IProp GF) [Persistent R] (st : GoInterface) (h : WalH GF) (ss : Loc)
    (si : GoInterfaceOk) (hst : st = GoInterface.ok si) (p : Loc)
    (hp : st = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.storage.ty) #p)
    (hss : R ⊢ structFieldRef go_etcd_io.etcd.server.v3.storage.storage go!"s" p ↦□ ss)
    (hSave : ∀ (sized : Bool) (q : Qp) (hp : Loc) (hs : HardStateM) (sl : GoSlice) (esL : List Loc)
        (cs : List EntryC) (Q : WalHist → IProp GF), R ⊢
      {{ storage.walOpen h q ∗ walStorRd st h ∗ hsOptC hp hs ∗ sl ↦*□ esL ∗
          ([∗list] l; c ∈ esL; cs, entRoC l c) ∗ ⌜∀ c ∈ cs, walSaveEntOk sized c⌝ ∗
          (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ Hs : WalHist, walHistH h Hs sized }>
            @ WalFs.walAuMask, ∅
            <{ walHistH h (Hs ++ [WalOpG.save hs (cs.map EntryC.model)]) sized,
              COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q Hs }>) }}
        (App (App (Val #(methods si.ty go!"Save" si.v)) (Val #hp)) (Val #sl))
      {{ (err : GoInterface), RET #err;
          (⌜err = GoInterface.nil⌝ ∗ storage.walOpen h q ∗ walStorRd st h ∗ ∃ Hs : WalHist, Q Hs ∗ (letI := h.W; WalFs.walLenLb h.w h.dir h.γ.inc (Hs.length + 1)) ∗
            (⌜walMustSync Hs hs (cs.map EntryC.model)⌝ -∗
              (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc (Hs.length + 1)))) ∨
          (⌜err ≠ GoInterface.nil ∧ maxSaveBatch < (cs.map (fun c => entrySize c + 64)).sum⌝ ∗ errReadable err ∗
            storage.walOpen h q ∗ walStorRd st h ∗
            (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ Hs : WalHist, walHistH h Hs sized }>
              @ WalFs.walAuMask, ∅
              <{ walHistH h (Hs ++ [WalOpG.save hs (cs.map EntryC.model)]) sized,
                COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q Hs }>)) }})
    (hSnap : ∀ (sized : Bool) (q : Qp) (sn mp : Loc) (dq : DFrac) (m : SnapMetaC) (al : Bool)
        (Q : WalHist → IProp GF), R ⊢
      {{ storage.walOpen h q ∗ walStorRd st h ∗
          sn.[go_etcd_io.raft.v3.raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ metaRoC mp m ∗
          ⌜m.index.isSome ∧ m.term.isSome ∧ storage.metaWalC m = walSnapCanon m.model al⌝ ∗
          ⌜m.model.Index' = W64 0 ∨ m.confState.isSome = true⌝ ∗
          ⌜uint.nat m.model.Index' < 2 ^ 64 - 1 ∧ (walSrvMr.encSnap m.model al).length < 2 ^ 40⌝ ∗
          (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ Hs : WalHist, walHistH h Hs sized }>
            @ WalFs.walAuMask, ∅
            <{ walHistH h (Hs ++ [WalOpG.snap m.model al]) sized,
              COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q Hs }>) }}
        (App (Val #(methods si.ty go!"SaveSnap" si.v)) (Val #sn))
      {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ storage.walOpen h q ∗ walStorRd st h ∗
          sn.[go_etcd_io.raft.v3.raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗
          ∃ Hs : WalHist, Q Hs ∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc (Hs.length + 1)) ∗
            walSnapRec h Hs.length m.model }})
    (hSync : ∀ (q : Qp) (n : Nat), R ⊢
      {{ storage.walOpen h q ∗ walStorRd st h ∗ (letI := h.W; WalFs.walLenLb h.w h.dir h.γ.inc n) }}
        (App (Val #(methods si.ty go!"Sync" si.v)) (Val #()))
      {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ storage.walOpen h q ∗ walStorRd st h ∗
          (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n) }})
    (hRel : ∀ (q : Qp) (sn mp : Loc) (dq dq' : DFrac) (md : SnapshotMetadataM) (sd : GoString) (γd γh : GName) (qh : Qp)
        (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) (i : Nat) (m : SnapshotMetadataM)
        (Q : IProp GF), R ⊢
      ⌜m.Index' = md.Index'⌝ -∗
      {{ storage.walOpen h q ∗ walStorRd st h ∗
          sn.[go_etcd_io.raft.v3.raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOpt mp dq' md ∗
          snap.isSnapshotter ss sd ∗ snapDirInvG sd γd γh img Rm ∗ snapDirShare γh qh ∗
          □ (∀ j : w64, ⌜uint.Z j < uint.Z md.Index'⌝ -∗ Rm j) ∗
          walSnapRec h i m ∗
          (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
            AU <{ ∃∃ (Hs : WalHist) (s : Bool), walHistH h Hs s }> @ WalFs.walAuMask, ∅
              <{ walHistH h Hs s, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q }>) }}
        (App (Val #(methods si.ty go!"Release" si.v)) (Val #sn))
      {{ (err : GoInterface), RET #err; storage.walOpen h q ∗ walStorRd st h ∗
          sn.[go_etcd_io.raft.v3.raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOpt mp dq' md ∗ Q ∗
          snapDirShare γh qh ∗ ⌜err = GoInterface.nil ∨ ¬ snap.dirReadOk ss⌝ }})
    (hClose : ∀ (sized : Bool) (σ : StorContents) (id cid : w64) (Hs : WalHist), R ⊢
      {{ storage.walOpen h 1 ∗ walHistH h Hs sized ∗ walMetaIs h id cid ∗ walPurgeRight h ∗
          ⌜walFoldChkFrom walFresh (walLive Hs) = some σ ∧ walCommitLeFrom walFresh (walLive Hs) ∧ σ.b ≤ σ.commit⌝ }}
        (App (Val #(methods si.ty go!"Close" si.v)) (Val #()))
      {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ walFilesAt h.toWalA id cid σ Hs sized }})
    (hCloseK : ∀ (Q : IProp GF), R ⊢
      {{ storage.walOpen h 1 ∗ walPurgeRight h ∗
          (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
            AU <{ ∃∃ (Hs : WalHist) (s : Bool), walHistH h Hs s }> @ WalFs.walAuMask, ∅
              <{ walHistH h Hs s, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q }>) }}
        (App (Val #(methods si.ty go!"Close" si.v)) (Val #()))
      {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ Q }}) :
    R ⊢ isWalStorage st h ss := by
  unfold isWalStorage
  iintro #HR
  isplitr
  · iexists p
    isplitr
    · ipureintro; exact hp
    iapply hss; iexact HR
  iexists si
  isplitr
  · ipureintro; exact hst
  isplitr
  · iintro !>
    iintro %sized %q %hp %hs %sl %esL %cs %Q
    iapply (hSave sized q hp hs sl esL cs Q)
    iexact HR
  isplitr
  · iintro !>
    iintro %sized %q %sn %mp %dq %m %al %Q
    iapply (hSnap sized q sn mp dq m al Q)
    iexact HR
  isplitr
  · iintro !>
    iintro %q %n
    iapply (hSync q n)
    iexact HR
  isplitr
  · iintro !>
    iintro %q %sn %mp %dq %dq' %md %sd %γd %γh %qh %img %Rm %i %m %Q
    iapply (hRel q sn mp dq dq' md sd γd γh qh img Rm i m Q)
    iexact HR
  isplitr
  · iintro !>
    iintro %sized %σ %id %cid %Hs
    iapply (hClose sized σ id cid Hs)
    iexact HR
  iintro !>
  iintro %Q
  iapply (hCloseK Q)
  iexact HR

/-- The storage is an interface value (spec review 2: what the laws' `si` is). -/
theorem isWalStorage_ok (st : GoInterface) (h : WalH GF) (ss : Loc) :
    isWalStorage (GF := GF) st h ss ⊢ ⌜∃ si : GoInterfaceOk, st = GoInterface.ok si⌝ := by
  unfold isWalStorage
  iintro ⟨-, %si, %Heq, -⟩
  ipureintro; exact ⟨si, Heq⟩

/-- (wal-link L3) **The storage is a `*storage`** (what `rnStorageOf` said until then). -/
theorem isWalStorage_ptr (st : GoInterface) (h : WalH GF) (ss : Loc) :
    isWalStorage (GF := GF) st h ss ⊢
      ⌜∃ p : Loc, st = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.storage.ty) #p⌝ := by
  unfold isWalStorage
  iintro ⟨⟨%p, %Heq, -⟩, -⟩
  ipureintro; exact ⟨p, Heq⟩

/-- **The snapshotter is the storage's** (wal-link L3): two contracts of one storage name one snapshotter. -/
theorem isWalStorage_ss_agree (st : GoInterface) (h h' : WalH GF) (ss ss' : Loc) :
    isWalStorage (GF := GF) st h ss ∗ isWalStorage st h' ss' ⊢ ⌜ss = ss'⌝ := by
  unfold isWalStorage
  iintro ⟨⟨⟨%p, %Hp, #Hs⟩, -⟩, ⟨⟨%p', %Hp', #Hs'⟩, -⟩⟩
  have hpp : p' = p := by
    rw [Hp] at Hp'
    exact (go.intoVal_inj ((interface_mkOk_inj _ _ _ _).1 Hp').2).symm
  subst hpp
  icombine Hs Hs' gives %Heq
  ipureintro
  first | exact Heq | exact Heq.2

/-- (raft-entsize §5; wal-link L3) **`Save`** (the contract's law): the entries as objects frozen at contents
the WAL can write (`walSaveEntOk`), (P5 (b)) the update over the history (`walHistH`), no fold. -/
theorem walSaveHist_spec (st : GoInterface) (h : WalH GF) (ss : Loc) (si : GoInterfaceOk)
    (hst : st = GoInterface.ok si) (sized : Bool) (q : Qp) (hp : Loc) (hs : HardStateM) (sl : GoSlice)
    (esL : List Loc) (cs : List EntryC) (Q : WalHist → IProp GF) :
    isWalStorage st h ss ⊢
      {{ storage.walOpen h q ∗ walStorRd st h ∗ hsOptC hp hs ∗ sl ↦*□ esL ∗
          ([∗list] l; c ∈ esL; cs, entRoC l c) ∗ ⌜∀ c ∈ cs, walSaveEntOk sized c⌝ ∗
          (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ Hs : WalHist, walHistH h Hs sized }>
            @ WalFs.walAuMask, ∅
            <{ walHistH h (Hs ++ [WalOpG.save hs (cs.map EntryC.model)]) sized,
              COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q Hs }>) }}
        (App (App (Val #(methods si.ty go!"Save" si.v)) (Val #hp)) (Val #sl))
      {{ (err : GoInterface), RET #err;
          (⌜err = GoInterface.nil⌝ ∗ storage.walOpen h q ∗ walStorRd st h ∗ ∃ Hs : WalHist, Q Hs ∗ (letI := h.W; WalFs.walLenLb h.w h.dir h.γ.inc (Hs.length + 1)) ∗
            (⌜walMustSync Hs hs (cs.map EntryC.model)⌝ -∗
              (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc (Hs.length + 1)))) ∨
          (⌜err ≠ GoInterface.nil ∧ maxSaveBatch < (cs.map (fun c => entrySize c + 64)).sum⌝ ∗ errReadable err ∗
            storage.walOpen h q ∗ walStorRd st h ∗
            (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ Hs : WalHist, walHistH h Hs sized }>
              @ WalFs.walAuMask, ∅
              <{ walHistH h (Hs ++ [WalOpG.save hs (cs.map EntryC.model)]) sized,
                COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q Hs }>)) }} := by
  unfold isWalStorage
  iintro ⟨-, %si', %Heq, #HS, -, -, -, -⟩
  rw [hst] at Heq; cases Heq
  ispecialize HS $$ %sized %q %hp %hs %sl %esL %cs %Q
  iexact HS

/-- (out_size C3, 2026-11-12) **The entry objects `esL` are frozen at contents of bounded size
holding `es`** (persistent): what a sized WAL `Save` (`walSaveRn_spec`) and the sized storage's
`Append` (`isRNMemStor`) take; a `Ready`'s entries are so in the server's cluster, which bounds
proposed data (`readyEnts_sized`). (wal-link L3) With what the WAL's codec needs of each content
(`walSaveEntOk true`). -/
def rnEntsSized (esL : List Loc) (es : List EntryModel) : IProp GF :=
  iprop(∃ cs : List EntryC, ([∗list] l;c ∈ esL;cs, entRoC l c) ∗
    ⌜cs.map EntryC.model = es.map EntryModel.toM ∧ ∀ c ∈ cs, entSizeOk c⌝)

instance rnEntsSized_persistent (esL : List Loc) (es : List EntryModel) :
    Persistent (rnEntsSized (GF := GF) esL es) := by
  unfold rnEntsSized; infer_instance

/-- The sized objects as `entsROz true` (`isRNMemStor`'s `Append` premise). -/
theorem rnEntsSized_entsROz (sl : GoSlice) (esL : List Loc) (es : List EntryModel) :
    sl ↦*□ esL ∗ rnEntsSized (GF := GF) esL es ⊢ entsROz true sl (es.map EntryModel.toM) := by
  unfold rnEntsSized
  iintro ⟨#Hs, %cs, #Hb, %Hcs⟩
  unfold entsROz entsPtsZ
  iexists esL
  iframe Hs
  rw [← Hcs.1]
  iapply entsBigC_entsBigZ true esL cs (fun _ => Hcs.2) $$ Hb

/-- (wal-link L3, 2026-11-19) **What `Save` takes of each entry content, from the batch's facts**: valid unknown
fields (`entRoC`'s), bounded size (`entSizeOk`), and, from a `Save` step of the records `σ` (`WalSaveOk`: the
first index past `σ.b`, the indices consecutive) and the batch's bound (`2^61`, `rnFits`), an index in
`[1, 2^61)`: a non-empty encoding (the index set) below the largest index. -/
theorem walSaveEntOk_of (cs : List EntryC) (es : List EntryM) (σ : StorContents)
    (hcs : cs.map EntryC.model = es) (hok : WalSaveOk σ es)
    (hfit : ∀ e0, es.head? = some e0 → uint.Z e0.Index' + (es.length : Int) ≤ 2 ^ 61)
    (huf : ∀ c ∈ cs, ufWire entrySchema c.uf) (hsz : ∀ c ∈ cs, entSizeOk c) :
    ∀ c ∈ cs, walSaveEntOk true c := by
  intro c hc
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hc
  have hjl : j < cs.length := (List.getElem?_eq_some_iff.1 hj).1
  have hej : es[j]? = some c.model := by rw [← hcs, List.getElem?_map, hj]; rfl
  have hlen : es.length = cs.length := by rw [← hcs, List.length_map]
  obtain ⟨e0, h0⟩ : ∃ e0, es.head? = some e0 := by
    cases hes : es with
    | nil => rw [hes] at hlen; simp at hlen; omega
    | cons a _ => exact ⟨a, rfl⟩
  obtain ⟨hb, -, hcon⟩ := hok e0 h0
  have hidx := hcon j c.model hej
  have hf := hfit e0 h0
  have hidx1 : 1 ≤ uint.nat c.model.Index' := by omega
  have hidx2 : uint.nat c.model.Index' < 2 ^ 61 := by
    have : ((uint.nat e0.Index' : Nat) : Int) = uint.Z e0.Index' := by word
    omega
  have hpos : 0 < entrySize c := by
    unfold entrySize optVarintSize
    cases hci : c.index with
    | none =>
      exfalso
      have : uint.nat c.model.Index' = 0 := by unfold EntryC.model; rw [hci]; rfl
      omega
    | some v => simp only [Option.map_some]; omega
  refine ⟨huf c hc, hpos, ?_, fun _ => hsz c hc, by omega⟩
  have := entrySize_lt_of_ok c (hsz c hc)
  omega

/-- (wal-link L3) **The raft loop's sized entries, as `Save` takes them** (`walSaveEntOk_of`). -/
theorem rnEntsSized_walSave (esL : List Loc) (es : List EntryModel) (σ : StorContents)
    (hok : WalSaveOk σ (es.map EntryModel.toM))
    (hfit : ∀ e0, es.head? = some e0 → uint.Z e0.index + (es.length : Int) ≤ 2 ^ 61) :
    rnEntsSized (GF := GF) esL es ⊢
      ∃ cs : List EntryC, ([∗list] l;c ∈ esL;cs, entRoC l c) ∗
        ⌜cs.map EntryC.model = es.map EntryModel.toM ∧ ∀ c ∈ cs, walSaveEntOk true c⌝ := by
  unfold rnEntsSized
  iintro ⟨%cs, #Hb, %Hcs⟩
  ihave %huf := entsRoC_uf esL cs $$ Hb
  iexists cs
  iframe Hb
  ipureintro
  refine ⟨Hcs.1, walSaveEntOk_of cs _ σ Hcs.1 hok ?_ huf Hcs.2⟩
  intro e0 h0
  cases hes : es with
  | nil => rw [hes] at h0; simp at h0
  | cons a t =>
    rw [hes] at h0; simp only [List.map_cons, List.head?_cons, Option.some.injEq] at h0
    subst h0
    have := hfit a (by rw [hes]; rfl)
    simpa [hes, EntryModel.toM] using this

/-- (out_size C3, MAJ-2) **The raft loop's `Save` into its sized WAL** (`walSaveHist_spec` over
`rnEntsSized`): the entries' objects at sized contents, the history staying sized. (wal-link L3) With the
codec's facts of each content (`walSaveEntOk true`'s other conjuncts: raft's `ufWire` and room). (P5 (b),
2026-11-26) Over the history (`walHistH`; until then over the records with their history, `walRecsH`, and
`WalSaveOk`); the refusal's update dropped (the loop panics there). (v6 §2.2 step 2, 2026-12-12) The update
crash-aware, as the contract's (the loop's, from the owner's access law). -/
theorem walSaveRn_spec (st : GoInterface) (h : WalH GF) (ss : Loc) (si : GoInterfaceOk)
    (hst : st = GoInterface.ok si) (q : Qp) (hp : Loc) (hs : HardStateM) (sl : GoSlice) (esL : List Loc)
    (es : List EntryModel) (Q : WalHist → IProp GF) :
    isWalStorage st h ss ⊢
      {{ storage.walOpen h q ∗ walStorRd st h ∗ hsOptC hp hs ∗ sl ↦*□ esL ∗
          (∃ cs : List EntryC, ([∗list] l;c ∈ esL;cs, entRoC l c) ∗
            ⌜cs.map EntryC.model = es.map EntryModel.toM ∧ ∀ c ∈ cs, walSaveEntOk true c⌝) ∗
          (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ Hs : WalHist, walHistH h Hs true }>
            @ WalFs.walAuMask, ∅
            <{ walHistH h (Hs ++ [WalOpG.save hs (es.map EntryModel.toM)]) true,
              COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q Hs }>) }}
        (App (App (Val #(methods si.ty go!"Save" si.v)) (Val #hp)) (Val #sl))
      {{ (err : GoInterface), RET #err;
          (⌜err = GoInterface.nil⌝ ∗ storage.walOpen h q ∗ walStorRd st h ∗ ∃ Hs : WalHist, Q Hs ∗ (letI := h.W; WalFs.walLenLb h.w h.dir h.γ.inc (Hs.length + 1)) ∗
            (⌜walMustSync Hs hs (es.map EntryModel.toM)⌝ -∗
              (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc (Hs.length + 1)))) ∨
          (⌜err ≠ GoInterface.nil⌝ ∗ errReadable err ∗ storage.walOpen h q ∗ walStorRd st h) }} := by
  iintro #Hw
  iintro !> %Φ ⟨Ho, Hr, Hh, #Hsl, ⟨%cs, #Hb, %Hcs⟩, HAU⟩ HΦ
  ihave #HS := walSaveHist_spec st h ss si hst true q hp hs sl esL cs Q $$ Hw
  rw [← Hcs.1]
  iapply HS $$ [Ho Hr Hh HAU]
  · iframe Ho Hr Hh Hsl Hb HAU
    ipureintro; exact Hcs.2
  iintro %err !> Hpost
  iapply HΦ
  icases Hpost with (Hok | ⟨⟨%Herr, -⟩, #Hrde, Ho, Hr, -⟩)
  · ileft; iexact Hok
  · iright; iframe Hrde Ho Hr; ipureintro; exact Herr

/-- (P5) **`walSaveRn_spec` over the records without their history** (the caller's update independent of
the history, `walRecs_au_toHist`; the refusal's update dropped: the loop panics there). (B2, 2026-11-28)
The update's premise also `WalSaveCommitLe` (the records' commit-le after the `Save`, as lean's `Save` law). -/
theorem walSaveRnR_spec (st : GoInterface) (h : WalH GF) (ss : Loc) (si : GoInterfaceOk)
    (hst : st = GoInterface.ok si) (q : Qp) (hp : Loc) (hs : HardStateM) (sl : GoSlice) (esL : List Loc)
    (es : List EntryModel) (Q : IProp GF) :
    isWalStorage st h ss ⊢
      {{ storage.walOpen h q ∗ walStorRd st h ∗ hsOptC hp hs ∗ sl ↦*□ esL ∗
          (∃ cs : List EntryC, ([∗list] l;c ∈ esL;cs, entRoC l c) ∗
            ⌜cs.map EntryC.model = es.map EntryModel.toM ∧ ∀ c ∈ cs, walSaveEntOk true c⌝) ∗
          AU <{ ∃∃ (σ : StorContents), walRecs h σ true ∗
                ⌜WalSaveOk σ (es.map EntryModel.toM) ∧ WalSaveCommitLe σ hs (es.map EntryModel.toM)⌝ }>
            @ WalFs.walAuMask, ∅ <{ walRecs h (walSave σ hs (es.map EntryModel.toM)) true, COMM Q }> }}
        (App (App (Val #(methods si.ty go!"Save" si.v)) (Val #hp)) (Val #sl))
      {{ (err : GoInterface), RET #err;
          (⌜err = GoInterface.nil⌝ ∗ storage.walOpen h q ∗ walStorRd st h ∗ Q) ∨
          (⌜err ≠ GoInterface.nil⌝ ∗ storage.walOpen h q ∗ walStorRd st h ∗ True) }} := by
  have hc := walRecs_au_toHist h true
    (fun σ => WalSaveOk σ (es.map EntryModel.toM) ∧ WalSaveCommitLe σ hs (es.map EntryModel.toM))
    (fun σ => walSave σ hs (es.map EntryModel.toM)) (WalOpG.save hs (es.map EntryModel.toM))
    WalFs.walAuMask Q (fun _ h => by cases h) (fun _ _ hf hcl hok =>
      have hf' := walFoldChkFrom_snoc_save hf hok.1
      ⟨hf', walCommitLeFrom_snoc hcl hf' hok.2⟩)
  iintro #Hw
  iintro !> %Φ ⟨Ho, Hr, Hh, #Hsl, Hcs, HAU⟩ HΦ
  ihave HAU := hc $$ HAU
  ihave HAU := walHistH_au_nc h true (WalOpG.save hs (es.map EntryModel.toM)) (fun _ => Q) $$ HAU
  ihave #HS := walSaveRn_spec st h ss si hst q hp hs sl esL es (fun _ => Q) $$ Hw
  iapply HS $$ [Ho Hr Hh Hcs HAU]
  · iframe Ho Hr Hh Hsl Hcs HAU
  iintro %err !> Hpost
  iapply HΦ
  icases Hpost with (⟨%He, Ho, Hr, %Hs, HQ, -⟩ | ⟨%Herr, -, Ho, Hr⟩)
  · ileft; iframe Ho Hr HQ; ipureintro; exact He
  · iright; iframe Ho Hr; ipureintro; exact Herr

/-- (P5) **`SaveSnap`** (the contract's law) over the history (P5 (b): `walHistH`, no fold): the snapshot record
appended at the history `Hs`, synced, its witness (`walSnapRec`). -/
theorem walSaveSnapHist_spec (st : GoInterface) (h : WalH GF) (ss : Loc) (si : GoInterfaceOk)
    (hst : st = GoInterface.ok si) (q : Qp) (sn mp : Loc) (dq : DFrac) (m : SnapMetaC) (al : Bool)
    (Q : WalHist → IProp GF) (sized : Bool := false) :
    isWalStorage st h ss ⊢
      {{ storage.walOpen h q ∗ walStorRd st h ∗
          sn.[go_etcd_io.raft.v3.raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ metaRoC mp m ∗
          ⌜m.index.isSome ∧ m.term.isSome ∧ storage.metaWalC m = walSnapCanon m.model al⌝ ∗
          ⌜m.model.Index' = W64 0 ∨ m.confState.isSome = true⌝ ∗
          ⌜uint.nat m.model.Index' < 2 ^ 64 - 1 ∧ (walSrvMr.encSnap m.model al).length < 2 ^ 40⌝ ∗
          (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ Hs : WalHist, walHistH h Hs sized }>
            @ WalFs.walAuMask, ∅
            <{ walHistH h (Hs ++ [WalOpG.snap m.model al]) sized,
              COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q Hs }>) }}
        (App (Val #(methods si.ty go!"SaveSnap" si.v)) (Val #sn))
      {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ storage.walOpen h q ∗ walStorRd st h ∗
          sn.[go_etcd_io.raft.v3.raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗
          ∃ Hs : WalHist, Q Hs ∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc (Hs.length + 1)) ∗
            walSnapRec h Hs.length m.model }} := by
  unfold isWalStorage
  iintro ⟨-, %si', %Heq, -, #HS, -, -, -⟩
  rw [hst] at Heq; cases Heq
  ispecialize HS $$ %sized %q %sn %mp %dq %m %al %Q
  iexact HS

/-- **`SaveSnap`** (the contract's law, over the records without their history: `walSaveSnapHist_spec`
with `walRecs_au_toHist`): the snapshot record saved, synced, its witness (`walSnapRec`). -/
theorem walSaveSnap_spec (st : GoInterface) (h : WalH GF) (ss : Loc) (si : GoInterfaceOk)
    (hst : st = GoInterface.ok si) (q : Qp) (sn mp : Loc) (dq : DFrac) (m : SnapMetaC) (al : Bool) (Q : IProp GF)
    (sized : Bool := false) :
    isWalStorage st h ss ⊢
      {{ storage.walOpen h q ∗ walStorRd st h ∗
          sn.[go_etcd_io.raft.v3.raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ metaRoC mp m ∗
          ⌜m.index.isSome ∧ m.term.isSome ∧ storage.metaWalC m = walSnapCanon m.model al⌝ ∗
          ⌜m.model.Index' = W64 0 ∨ m.confState.isSome = true⌝ ∗
          ⌜uint.nat m.model.Index' < 2 ^ 64 - 1 ∧ (walSrvMr.encSnap m.model al).length < 2 ^ 40⌝ ∗
          AU <{ ∃∃ (σ : StorContents), walRecs h σ sized ∗
                ⌜uint.nat m.model.Index' = σ.b → m.model.Term' = σ.base.term'⌝ }>
            @ WalFs.walAuMask, ∅ <{ walRecs h (walSaveSnap σ m.model) sized, COMM Q }> }}
        (App (Val #(methods si.ty go!"SaveSnap" si.v)) (Val #sn))
      {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ storage.walOpen h q ∗ walStorRd st h ∗
          sn.[go_etcd_io.raft.v3.raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ Q ∗
          ∃ i : Nat, walSnapRec h i m.model }} := by
  have hc := walRecs_au_toHist h sized (fun σ => uint.nat m.model.Index' = σ.b → m.model.Term' = σ.base.term')
    (fun σ => walSaveSnap σ m.model) (WalOpG.snap m.model al) WalFs.walAuMask Q (fun _ h => by cases h)
    (fun _ _ hf hcl _ => ⟨walFoldChkFrom_snoc_snap hf, walCommitLeFrom_snoc_snap hcl hf⟩)
  iintro #Hw
  iintro !> %Φ ⟨Ho, Hr, Hsn, #Hm, %h1, %h2, %h3, HAU⟩ HΦ
  ihave HAU := hc $$ HAU
  ihave HAU := walHistH_au_nc h sized (WalOpG.snap m.model al) (fun _ => Q) $$ HAU
  ihave #HS := walSaveSnapHist_spec st h ss si hst q sn mp dq m al (fun _ => Q) sized $$ Hw
  iapply HS $$ [Ho Hr Hsn HAU]
  · iframe Ho Hr Hsn Hm HAU
    ipureintro; exact ⟨h1, h2, h3⟩
  iintro %err !> ⟨%He, Ho, Hr, Hsn, %Hs, HQ, -, #Hrec⟩
  iapply HΦ
  iframe Ho Hr Hsn HQ
  isplitr
  · ipureintro; exact He
  iexists Hs.length
  iexact Hrec

/-- **`Sync`** (the contract's law; (P5) every record the WAL handle has written, by its length bound
`n` (`Save`'s post), synced); no error (`h.Sio`'s calls do not fail: `walCov`). -/
theorem walSync_spec (st : GoInterface) (h : WalH GF) (ss : Loc) (si : GoInterfaceOk)
    (hst : st = GoInterface.ok si) (q : Qp) (n : Nat) :
    isWalStorage (GF := GF) st h ss ⊢
      {{ storage.walOpen h q ∗ walStorRd st h ∗ (letI := h.W; WalFs.walLenLb h.w h.dir h.γ.inc n) }}
        (App (Val #(methods si.ty go!"Sync" si.v)) (Val #()))
      {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ storage.walOpen h q ∗ walStorRd st h ∗
          (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n) }} := by
  unfold isWalStorage
  iintro ⟨-, %si', %Heq, -, -, #HS, -, -⟩
  rw [hst] at Heq; cases Heq
  ispecialize HS $$ %q %n
  iexact HS

/-- **`Release`** (the contract's law; until wal-link L3 the trusted `storage.Release.spec` on the concrete
storage, with `walBaseLb`): at a snapshot `md` whose index is a synced snapshot record's (`walSnapRec`, from
`SaveSnap`'s law), the WAL's locks below it released (the records unchanged: an atomic update that reads
them) and the snapshotter's older `.snap.db` files removed; `nil`, or the snapshot directory's listing
failed. -/
theorem walRelease_spec (st : GoInterface) (h : WalH GF) (ss : Loc) (si : GoInterfaceOk)
    (hst : st = GoInterface.ok si) (q : Qp) (sn mp : Loc) (dq dq' : DFrac) (md : SnapshotMetadataM)
    (sd : GoString) (γd γh : GName) (qh : Qp) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) (i : Nat)
    (m : SnapshotMetadataM) (Q : IProp GF) (hm : m.Index' = md.Index') :
    isWalStorage st h ss ⊢
      {{ storage.walOpen h q ∗ walStorRd st h ∗
          sn.[go_etcd_io.raft.v3.raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOpt mp dq' md ∗
          snap.isSnapshotter ss sd ∗ snapDirInvG sd γd γh img Rm ∗ snapDirShare γh qh ∗
          □ (∀ j : w64, ⌜uint.Z j < uint.Z md.Index'⌝ -∗ Rm j) ∗
          walSnapRec h i m ∗
          (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
            AU <{ ∃∃ (Hs : WalHist) (s : Bool), walHistH h Hs s }> @ WalFs.walAuMask, ∅
              <{ walHistH h Hs s, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q }>) }}
        (App (Val #(methods si.ty go!"Release" si.v)) (Val #sn))
      {{ (err : GoInterface), RET #err; storage.walOpen h q ∗ walStorRd st h ∗
          sn.[go_etcd_io.raft.v3.raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOpt mp dq' md ∗ Q ∗
          snapDirShare γh qh ∗ ⌜err = GoInterface.nil ∨ ¬ snap.dirReadOk ss⌝ }} := by
  unfold isWalStorage
  iintro ⟨-, %si', %Heq, -, -, -, #HR, -⟩
  rw [hst] at Heq; cases Heq
  ispecialize HR $$ %q %sn %mp %dq %dq' %md %sd %γd %γh %qh %img %Rm %i %m %Q
  iapply HR
  ipureintro; exact hm

/-- **`Close`** (the contract's law): the WAL's files hold its records and metadata, at the history closed
(item 2, 2026-11-28: the history named, `walHistH`/`walFilesAt`). -/
theorem walClose_spec (st : GoInterface) (h : WalH GF) (ss : Loc) (si : GoInterfaceOk)
    (hst : st = GoInterface.ok si) (σ : StorContents) (id cid : w64) (Hs : WalHist) (sized : Bool := false) :
    isWalStorage (GF := GF) st h ss ⊢
      {{ storage.walOpen h 1 ∗ walHistH h Hs sized ∗ walMetaIs h id cid ∗ walPurgeRight h ∗
          ⌜walFoldChkFrom walFresh (walLive Hs) = some σ ∧ walCommitLeFrom walFresh (walLive Hs) ∧ σ.b ≤ σ.commit⌝ }}
        (App (Val #(methods si.ty go!"Close" si.v)) (Val #()))
      {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ walFilesAt h.toWalA id cid σ Hs sized }} := by
  unfold isWalStorage
  iintro ⟨-, %si', %Heq, -, -, -, -, #HC, -⟩
  rw [hst] at Heq; cases Heq
  ispecialize HC $$ %sized %σ %id %cid %Hs
  iexact HC

/-- (etcd_safe P5, 2026-11-26; `notes/etcd-dist-p5s.md` §2.3) **The crash-aware `Close`** (the contract's law):
`Close` reads the WAL's durable state and leaves it unchanged, through an identity update over the records with
their history, which the caller keeps in its invariant (the crash-aware durability `rnDurInvK`'s live body), so
that a crash during or after the stop still finds them there. No error arm (`h.cov`). -/
theorem walCloseK_spec (st : GoInterface) (h : WalH GF) (ss : Loc) (si : GoInterfaceOk)
    (hst : st = GoInterface.ok si) (Q : IProp GF) :
    isWalStorage (GF := GF) st h ss ⊢
      {{ storage.walOpen h 1 ∗ walPurgeRight h ∗
          (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
            AU <{ ∃∃ (Hs : WalHist) (s : Bool), walHistH h Hs s }> @ WalFs.walAuMask, ∅
              <{ walHistH h Hs s, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q }>) }}
        (App (Val #(methods si.ty go!"Close" si.v)) (Val #()))
      {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ Q }} := by
  unfold isWalStorage
  iintro ⟨-, %si', %Heq, -, -, -, -, -, #HK⟩
  rw [hst] at Heq; cases Heq
  ispecialize HK $$ %Q
  iexact HK

/-- **`serverstorage.NewStorage(lg, w, ss)`** (translated, wal-link L2): over the open WAL `h` at `w = h.w`
(the WAL `bootstrap` opened and read: `wal.bootOk`'s, `wal.restartOk`'s) and the snapshotter `ss`, the storage
`st` meets the WAL contract (`isWalStorage st h ss`), with two reader tokens of its lock (`walStorRd`: the raft
loop's and the apply thread's). (wal-link L3, 2026-11-19: proved, `rnNewStorageOk_holds`, from `NewStorage`'s
and the storage methods' specs over the real WAL; until then a premise of every closed theorem, over a WAL
location with the opaque `walReady w` and `walOf st = w`, and the snapshotter's opaque `storageSnap`.) -/
def rnNewStorageOk : IProp GF :=
  iprop(□ ∀ (lg ss : Loc) (sd : GoString) (h : WalH GF), {{ snap.isSnapshotter ss sd }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.NewStorage)) (Val #lg)) (Val #h.w))
      (Val #ss))
    {{ (st : GoInterface), RET #st; isWalStorage st h ss ∗ walStorRd st h ∗ walStorRd st h }})

instance rnNewStorageOk_persistent : Persistent (rnNewStorageOk (GF := GF)) := by
  unfold rnNewStorageOk; infer_instance

/-- **`NewStorage`'s contract as a law** (wal-item3, 2026-11-21; the import tiers' "a proof takes a linked
lemma as a law"): given the storage package's initialization, `rnNewStorageOk`. `rnNewStorageOk_law_holds`
(`RnNewStorageLinked.lean`) proves it under `os`'s `fileStat`/`file` field assumptions (the WAL's), and
`bootstrappedRaft.newRaftNode`'s proof takes it (wal-nostorageok, 2026-11-21: until then its spec's premise
`rnNewStorageOk`, and every closed theorem's; those now take the two field-assumption classes instead). The
semantic hypothesis `UntypedRuneSemantics` it also took went with Perennial `04b42a139` (2026-11-21). -/
abbrev rnNewStorageOk.law : Prop :=
  isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ⊢ rnNewStorageOk (GF := GF)

/-- **An opened WAL** (what `bootstrap`'s contract gives: a first start's `wal.Create(dir, metadata)` at
`walFresh`, a restart's `wal.Open` + `ReadAll` of the files `walFiles` at `σ`): open (its whole share), its
records `σ`, its metadata the member's, in the directory `dir`. (wal-link L3: over the open WAL `h`; until
then over a location with an opaque readiness, `walReady`, and directory, `walDirOf`.)

(raft-entsize §5, [r3g], 2026-11-09) **`sized`** (default `false`): the records' flag (`walRecs`'s). -/
def walOpened (h : WalH GF) (dir : GoString) (id cid : w64) (σ : StorContents) (sized : Bool := false) :
    IProp GF :=
  iprop(storage.walOpen h 1 ∗ walRecs h σ sized ∗ walMetaIs h id cid ∗ ⌜h.dir = dir⌝)

/-- `walOpened`'s parts (its intro is the definition's; this is what a client uses). -/
theorem walOpened_elim (h : WalH GF) (dir : GoString) (id cid : w64) (σ : StorContents)
    (sized : Bool := false) :
    walOpened (GF := GF) h dir id cid σ sized ⊢
      storage.walOpen h 1 ∗ walRecs h σ sized ∗ walMetaIs h id cid ∗ ⌜h.dir = dir⌝ := by
  unfold walOpened; iintro H; iexact H

/-- (P5, 2026-11-25) **`walOpened` with the records' history**: what `wal.Create` and a restart's
`ReadAll` leave, for the crash-aware durability invariant's allocation (`rnDurK_alloc`): the WAL's history
`Hs` (`walHistH`) and its eager fold, the records `σ`. (P5 (b), 2026-11-26) Written with `walHistH` and the
fold where it named the records with their history `walRecsH h σ Hs sized`, whose definition this is
(`walRecsH` is gone): the same predicate. -/
def walOpenedH (h : WalH GF) (dir : GoString) (id cid : w64) (σ : StorContents) (Hs : WalHist)
    (sized : Bool := false) : IProp GF :=
  iprop(storage.walOpen h 1 ∗ walHistH h Hs sized ∗ ⌜walFoldChkFrom walFresh Hs = some σ⌝ ∗
    walMetaIs h id cid ∗ ⌜h.dir = dir⌝)

/-- `walOpenedH`'s parts. -/
theorem walOpenedH_elim (h : WalH GF) (dir : GoString) (id cid : w64) (σ : StorContents) (Hs : WalHist)
    (sized : Bool := false) :
    walOpenedH (GF := GF) h dir id cid σ Hs sized ⊢
      storage.walOpen h 1 ∗ walHistH h Hs sized ∗ ⌜walFoldChkFrom walFresh Hs = some σ⌝ ∗
        walMetaIs h id cid ∗ ⌜h.dir = dir⌝ := by
  unfold walOpenedH; iintro H; iexact H

/-- `walOpenedH` forgets the history (B2, 2026-11-28: given its eager fold's commit-le, `walCommitLeFrom
walFresh Hs`, which `walRecs` carries since walcommitle: `wal.restartOk`'s, or the empty history's). -/
theorem walOpenedH_walOpened (h : WalH GF) (dir : GoString) (id cid : w64) (σ : StorContents)
    (Hs : WalHist) (sized : Bool := false) (hcl : walCommitLeFrom walFresh Hs) (hnd : walNoDrop Hs) :
    walOpenedH (GF := GF) h dir id cid σ Hs sized ⊢ walOpened h dir id cid σ sized := by
  unfold walOpenedH walOpened
  iintro ⟨Ho, Hr, %Hf, Hm, %Hd⟩
  iframe Ho Hm
  isplitl [Hr]
  · iapply walHistH_walRecs h σ Hs sized
    iframe Hr; ipureintro; rw [walLive_noDrop hnd]; exact ⟨Hf, hcl⟩
  · ipureintro; exact Hd

/-! ### The WAL's slots in the boot hub

(2026-11-03, the first slots of the convention the user approved: `notes/spec-first-plan.md`, "The
slot convention".) `bootstrap`'s contract, `bootOk` and `NewServer.spec` name the WAL only through
these, sealed: a change to what the WAL takes or gives at boot changes their bodies and laws, not
the hub's text. No `wal.bootCfg` (the WAL places no condition on the configuration); `wal.Names`
and `wal.srvInv` come with the raft loop's durability invariant (R2b-1 stages 3c/4). -/

/-- **What a caller of `bootstrap` (through `NewServer`) hands the WAL and the backend**: the
configuration's dedicated WAL directory the member's (`srvWalDirOf`, under the member's `fsExt` root
`walAreaOf`), and that WAL area fresh (`walAreaFresh`: what `wal.Create` takes of it, no WAL in the
directory; allocated at adequacy, `lib/etcdstart/WalAreas.lean`), with the data directory a root of its
own, empty, wholly the caller's (`dataAreaFresh`, in `memberAreasFresh` with the WAL area; 2026-11-19,
approved by the user via etcd-grove-03, `notes/datadir-relative-unsat.md`): what the backend's and the
snapshots' file claims `bootOk` gives are made of. (Sweep repairs 1, W3/W4, 2026-11-07: until then the
WAL directory's `walDirFresh`, which said nothing of the backend file a first start opens; wal-link P2,
2026-11-19: until then no dedicated WAL directory, the WAL in the data directory.) (2026-11-24, approved
for `putget_safe`, `notes/putget-dist-plan.md` §12: a deletion of trust) It no longer takes
the axiomatized token `dataDirFresh cfg.DataDir'` (the data directory absent or empty, so no backend
file at `config.backendPathOf`): `dataAreaFresh cfg.DataDir'` already says it, as a claim on every name
of the directory, none of which names an entry (`dataAreaFresh`'s definition, `storage/WalAreaFresh.lean`:
the caller's whole names claim on `d`'s root with `∀ b, h.cur !! b = none`, which the shared mode's
invariant keeps coherent with the tree), held whole by the caller, so no other thread can create one;
the token added nothing a faithful `bootstrap` needs. -/
@[no_expose] def wal.bootRes (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  iprop(⌜cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗ memberAreasFresh cfg.DataDir')

/-- `wal.bootRes`'s intro: a configuration whose data directory is `d` and whose dedicated WAL
directory is `d`'s takes the fresh areas of `d`. -/
theorem wal.bootRes_intro (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (d : GoString)
    (hd : cfg.DataDir' = d) (hw : cfg.DedicatedWALDir' = srvWalDirOf d) :
    memberAreasFresh (GF := GF) d ⊢ wal.bootRes cfg := by
  unfold wal.bootRes; subst hd; iintro Ha; iframe Ha; ipureintro; exact hw

/-- **`wal.bootRes` is the dedicated WAL directory's equation and the member's fresh areas** (since
2026-11-24 no data directory's token, `dataDirFresh`) (claim #34, 2026-11-23): the slot's body as a law, so that `bootstrap`'s
file-system laws (`BootFsLaws.lean`), which split the data area, need no `import all` of this sealed
module. It says what the slot is made of; the WAL's sealed records (`WalRecs`) are not involved. -/
theorem wal.bootRes_iff (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    wal.bootRes (GF := GF) cfg ⊣⊢
      ⌜cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗ memberAreasFresh cfg.DataDir' := by
  unfold wal.bootRes; exact .rfl

/-- **What `bootstrap` gives the WAL** (its contract's `bootOk`): the new WAL `w` opened in the
configuration's WAL directory with the member's metadata and no records (`walOpened … walFresh`),
and the right to close it with its files kept (the purge's, `walPurgeRight`). (raft-entsize §5,
[r3g], 2026-11-09) Sized (`true`): `wal.Create` writes the metadata, an empty snapshot record and no
entry record, so every entry record (none) is of a content of bounded size. (wal-fsfix2, 2026-11-20, approved
by the user via etcd-grove-03) The open WAL's area (`WalA`, `h.toWalA`; a faithful `bootstrap` hands on
`walAreaFresh`'s, though the post ties only `h.dir` to it) carries, besides the
no-I/O-error instance, the no-lock-error one (`satL`: its files' `flock` calls succeed whenever they can), the
WAL directory's `Fs.DirFits` (`fits`) and every path below it covered by path (`covP`: there `NoIoErr`'s path clauses apply, an `open`, `rename`,
`mkdir`, `unlink` or `rmdir` that can succeed does and a failing `unlink`/`rmdir` gives Linux's errno, `PathErrno`;
and `NoMapLockErr`'s `open` clause with no free fd). Old → new: covered by `NoIoErr` by inode only → also by `NoMapLockErr`, and by path in its
directory, which fits. (T1, 2026-12-02, approved by coordinator-E for Upamanyu on #50) And the WAL area's
crash token at the open WAL's generation (`walCrashTok (W := h.W)`): `walAreaFresh`'s, which `Create` hands on at
the WAL it opens over the area (`wal.Create.specSrv`), for the crash-aware keep (`srvWalKeep`). Old → new: no
token → the token at `h.W`. ((B'), 2026-12-02, approved provisionally by coordinator-E for Upamanyu on #50) And
the WAL's root geometry, from the area `wal.Create` opened it over (`h.toWalA = a`, `bootFs.walPart`'s): the data
directory a root of the WAL's roots (`(DataDir, jd) ∈ h.R`) other than the WAL area's root (`DataDir ≠ h.r`), the
WAL directory below that root (`IsUnder h.r h.dir`, `walAreaFreshA`'s `InArea`), and the WAL directory the data
directory's (`DedicatedWALDir = srvWalDirOf DataDir`, until then sealed in `wal.bootRes` only): what the crash-aware
keep row `srvKeepRow` states of the server's WAL. Old → new: no geometry → these four facts. -/
@[no_expose] def wal.bootOk (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64)
    (w : Loc) : IProp GF :=
  iprop(∃ h : WalH GF, ⌜h.w = w⌝ ∗
    walOpenedH h cfg.DedicatedWALDir' id cid walFresh [] true ∗ walPurgeRight h ∗
    (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walCrashTok (W := h.W)) ∗
    ⌜(∃ jd, (cfg.DataDir', jd) ∈ h.R) ∧ cfg.DataDir' ≠ h.r ∧ IsUnder h.r h.dir ∧
      cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗
    -- (AR-10 graceful rows, 2026-12-03) the WAL area's share (`wal.Create.specSrv` gives it back), for the
    -- graceful image
    (∃ qp, walAreaHeld h.toWalA qp))

/-- **`wal.bootOk`'s intro** (claim #34 stage 4, 2026-11-25): the WAL `wal.Create` opened in the
configuration's WAL directory (`wal.Create.specSrv`'s post), as `bootstrapNewWAL` hands it on, with ((B'),
2026-12-02) its root geometry. -/
theorem wal.bootOk_intro (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64)
    (w : Loc) :
    (∃ h : WalH GF, ⌜h.w = w⌝ ∗ walOpenedH h cfg.DedicatedWALDir' id cid walFresh [] true ∗
        walPurgeRight h ∗ (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walCrashTok (W := h.W)) ∗
        ⌜(∃ jd, (cfg.DataDir', jd) ∈ h.R) ∧ cfg.DataDir' ≠ h.r ∧ IsUnder h.r h.dir ∧
          cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗ (∃ qp, walAreaHeld h.toWalA qp)) ⊢
      wal.bootOk (GF := GF) cfg id cid w := by
  unfold wal.bootOk; exact .rfl

/-- **What the server takes from `wal.bootOk`** (narrow: the slot convention's elimination laws
give what their consumers take, never the slot's body; R2b-1 stage 3c, 2026-11-03, replacing
`wal.bootOk_storage`): the open WAL `h` at `w` (wal-link L3), the WAL's durability allocated over the
fresh records (`rnDur_alloc`: the invariant, the raft loop's view at the start and its "not failed" token,
the stop's claim, the apply thread's token, the handed log's lower bound), and what `NewStorage` and
`Close` take: the open WAL's whole share, its metadata and the purge's right. -/
theorem wal.bootOk_start (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64)
    (w : Loc) (cl : Cluster) :
    wal.bootOk (GF := GF) cfg id cid w ⊢
      |={⊤}=> ∃ (h : WalH GF) (ν : WalNames GF), ⌜h.w = w⌝ ∗ rnDurInv cl ν h ∗
        ghostVar ν.view (1 : Qp).half walView0 ∗
        token ν.ok ∗ token ν.stop ∗ token ν.app ∗ walCommitLb ν [] ∗
        storage.walOpen h 1 ∗ walMetaIs h id cid ∗ walPurgeRight h ∗
        -- (2026-11-04, R2b-3d) the WAL's directory, the configuration's (the stop image's `srvFiles`)
        ⌜h.dir = cfg.DedicatedWALDir'⌝ ∗
        -- (T1, 2026-12-02) the area's crash token at the WAL's generation (for `srvWalKeep`)
        (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walCrashTok (W := h.W)) := by
  unfold wal.bootOk
  iintro ⟨%h, %Hw, Hwo, Hp, Hc, -⟩
  icases walOpenedH_elim _ _ _ _ _ _ _ $$ Hwo with ⟨Ho, Hr, %Hf, Hm, %Hd⟩
  ihave Hr := walHistH_walRecs h _ _ _ $$ [Hr]
  · iframe Hr; ipureintro; exact ⟨Hf, walCommitLeFrom_nil walFresh (Nat.le_refl _)⟩
  imod rnDur_alloc cl h $$ Hr with ⟨%ν, #Hinv, Hv, Hok, Hst, Hap, #Hlb⟩
  imodintro
  iexists h, ν
  iframe Hinv Hv Hok Hst Hap Hlb Ho Hm Hp Hc
  ipureintro; exact ⟨Hw, Hd⟩

/-- **What a restart's read of the WAL returns, as facts of the records `σ`** (the interface's
I1-I4; pure): the entries consecutive from the base (I1, the history model's `walEntsWf`); the last index within raft's
room (I2, `σ.last ≤ 2^61 - 1`); the base at or below the commit and the commit at or below the last
index (I3: raft's `loadState` panics otherwise, `raft.go`'s "commit is out of range"); and (I4) either
the fresh base `(0, 0)` with no snapshot record, or a data-less snapshot record at the base
(`walSnapAtBase`'s form; both written out here, as `storage/WalHistLemmas.lean` states them: this
module does not import the history model). I4 gives `NodeStartSpecR`'s snapshot-term premise (F3, `walReadFacts_F3`).
I4 does not give `bootstrappedWAL.MemoryStorage.spec`'s premise that a base at index `0` has term
`0` (F2's third clause): the WAL model's `walSaveSnap` at index `0` sets the snapshot's term, any term
(`storage/WalRecs.lean`), so only the server's history (no `SaveSnap` at index `0`: `snapshot`'s
`0 < ai`, raft's snapshots past its commit) excludes it (CP2 review, minor (b)). `bootstrap` never checks these facts and Go's `ReadAll` does not
enforce I3, so (2026-11-27, the restart axiom's review R2; until then the restart contract's post asserted
them, false of Go) the restart contract takes them as a premise and the stop's image carries them
(`wal.stopImage`): I1, I4 of the files' read (`walFiles_readShape`), I3 from raft's durable log, I2 from
the cluster's room (`raftState_lastFits`, raft's `DurableLastFits.lean`). -/
def walReadFacts (σ : StorContents) : Prop :=
  (∀ (j : Nat) (e : EntryM), σ.ents[j]? = some e → uint.nat e.Index' = σ.b + 1 + j) ∧
    σ.last ≤ 2 ^ 61 - 1 ∧ σ.b ≤ σ.commit ∧ σ.commit ≤ σ.last ∧
    ((σ.snap = none ∧ σ.base = entryID.mk (W64 0) (W64 0)) ∨
      ∃ m, σ.snap = some (SnapshotM.mk [] m) ∧ σ.base = entryID.mk m.Term' m.Index')

/-- **The WAL's slot in the stopped member's image** (R2d review F7, 2026-11-06; DRAFT; the slot
convention, `notes/spec-first-plan.md`, "The slot convention": the WAL's facts move into their slot
as the WAL next changes the hub, which the certificate does). Sealed; `wal.stopImage_intro` builds
it. The WAL's records `σ` hold the node's durable state `S` (`StorageHoldsHF`, what `RestartNode`'s
update checks); (R3-34, 2026-11-29: until then also their snapshot at or below the backend's consistent
index `i`, now the image's snapshot row, `snapRowB2`: a revived dangling record can be above it) `i` at or
below their commit (etcd's order: a snapshot is of the applied state; and the raft loop, which hands a
batch to the apply thread before it saves the batch's `HardState` (`r.applyc <- ap`,
`server/etcdserver/raft.go:240`, before `r.storage.Save(rd.HardState, …)`, `:264`, at the pin
`673da07c8`), finishes that `Save` before it can observe `stopped`; `r.stop()` waits for the loop to
end (`:425-435`), and the stop commits the backend after it (`s.r.stop()` then `s.Cleanup()`,
`server.go:831-833`): so the order holds at a graceful stop, not at every instant); the first so
that `bootstrap` keeps the backend file; and their snapshot certificate (`walSnapCert`, Q14 (a)): at index `0`, or their snapshot, of no data at their base, valid; (restart S6) a committed log reaching their base, which `S`'s log agrees with.

**Margin.** The certificate is of the records' snapshot. `bootstrap` replaces that snapshot's
`ConfState` by the backend's at `i` (`bootstrap.go:107-115`, `buildConfStateFromV3store`) before
the restarted storage applies it, so it certifies the restarted storage's snapshot only when the
two conf states agree: in a static cluster (HS2's caveat (ii), `notes/restart-plan.md`). -/
@[no_expose] def wal.stopImage (cl : Cluster) (S : RaftState) (σ : StorContents) (i : w64) :
    IProp GF :=
  iprop(⌜StorageHoldsHF S σ ∧ uint.nat i ≤ σ.commit⌝ ∗
    -- (2026-11-27, the restart axiom's review R2) the records' read facts I1-I4, which the restart's
    -- `bootstrap` contract now takes as a premise
    ⌜walReadFacts σ⌝ ∗ walSnapCert cl σ ∗
    -- (restart S6, 2026-11-13; S1's, r2db §4.1) a committed log reaching the records' base, which
    -- the durable state's log agrees with (`raftNode.stop`'s `DurAgrees`): for `wal.restartOk_start`
    (∃ l', isCommittedLogLb cl l' ∗ ⌜σ.b ≤ l'.length ∧ DurAgrees S l'⌝))

/-- `wal.stopImage`'s intro, from the stop's facts. -/
theorem wal.stopImage_intro (cl : Cluster) (S : RaftState) (σ : StorContents) (i : w64)
    (hS : StorageHoldsHF S σ) (hc : uint.nat i ≤ σ.commit)
    (hr : walReadFacts σ) :
    walSnapCert (GF := GF) cl σ ∗
        (∃ l', isCommittedLogLb cl l' ∗ ⌜σ.b ≤ l'.length ∧ DurAgrees S l'⌝) ⊢
      wal.stopImage cl S σ i := by
  unfold wal.stopImage; iintro ⟨H, Hl⟩; iframe H Hl
  isplitr
  · ipureintro; exact ⟨hS, hc⟩
  · ipureintro; exact hr

/-- `wal.stopImage`'s elimination: the stop's facts, the snapshot certificate (the Freeze 1
review's F5, for its R2d' consumer, the restart's `bootstrap`) and the committed log the durable
state agrees with (restart S6). -/
theorem wal.stopImage_elim (cl : Cluster) (S : RaftState) (σ : StorContents) (i : w64) :
    wal.stopImage (GF := GF) cl S σ i ⊢
      ⌜StorageHoldsHF S σ ∧ uint.nat i ≤ σ.commit⌝ ∗ walSnapCert cl σ ∗
        (∃ l', isCommittedLogLb cl l' ∗ ⌜σ.b ≤ l'.length ∧ DurAgrees S l'⌝) := by
  unfold wal.stopImage; iintro ⟨H, -, Hc⟩; iframe H Hc

/-- `wal.stopImage`'s read facts (2026-11-27, review R2): what the restart contract takes. -/
theorem wal.stopImage_readFacts (cl : Cluster) (S : RaftState) (σ : StorContents) (i : w64) :
    wal.stopImage (GF := GF) cl S σ i ⊢ wal.stopImage cl S σ i ∗ ⌜walReadFacts σ⌝ := by
  unfold wal.stopImage; iintro ⟨H1, %H, H2⟩
  isplitl [H1 H2]
  · iframe H1 H2; ipureintro; exact H
  · ipureintro; exact H

/-! ### The WAL's slot in a restart's boot hub

(Restart S6, 2026-11-13; D2, approved by the user via etcd-grove-81, 2026-11-12;
`notes/wal-crash-handoff/restart-wal-interface.md` §2, §5.) What a restart's `bootstrap` gives the
WAL, sealed: the restart proofs use only its two laws (`wal.restartOk_facts`, `wal.restartOk_start`),
so that the crash-model WAL (C6, the WAL collaborator's) can replace the body and re-prove the laws
without touching them. -/

/-- I4 gives F3: a snapshot record's term is the base's. -/
theorem walReadFacts_F3 (σ : StorContents) (h : walReadFacts σ) :
    ∀ m' : SnapshotMetadataM, σ.snap = some (SnapshotM.mk [] m') → m'.Term' = σ.base.term' := by
  intro m' hm
  rcases h.2.2.2.2 with ⟨hn, -⟩ | ⟨m, hs, hb⟩
  · rw [hn] at hm; cases hm
  · rw [hs] at hm; cases hm; rw [hb]

/-- `DurAgrees` passes to a prefix of the committed log. -/
theorem durAgrees_prefix (S : RaftState) (l l' : List LogEntry) (hp : l <+: l')
    (h : DurAgrees S l') : DurAgrees S l := by
  intro i e hi he
  obtain ⟨t, rfl⟩ := hp
  exact h i e hi (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1]; exact he)

/-- **What a restart's `bootstrap` gives the WAL** (its contract's `bootOkR`; D2): `wal.Open` and
`ReadAll` of the stopped member's files (`srvFiles`' `walFiles`) leave the WAL `w` open in the
configuration's WAL directory, read (`walReady`), its records exactly `σ`, sized (the files' flag,
`walFiles … true`, kept: no `walRecs_unsize` on the restart path), with the member's metadata
(`id`, `cid`), and the right to close it with its files kept (`walPurgeRight`); and `σ` meets I1-I4
(`walReadFacts`). The graceful model's body: what `walFiles` describes, read back (the files of one
process's graceful stop). C6 replaces it by the crash model's (`ReadAll`'s post, `walCrashKeeps` and
the server's history invariant) and re-proves the two laws. -/
@[no_expose] def wal.restartOk (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64)
    (w : Loc) (σ : StorContents) (Hs : WalHist) : IProp GF :=
  -- (row 3, 2026-11-28, approved by coordinator-E on #50 with F1; `notes/axiom-review/row3-reader-packet.md`)
  -- the files' history `Hs` (the contract's pre, `srvFilesCH`), passed through: the reader's records
  -- (`walRead Hs = some σ`, what `ReadAll` computes; until then the eager fold `walOpenedH`'s), every
  -- record synced; the index bound and commit-le no longer asserted (the caller's, of `Hs`)
  -- (R3-38, 2026-11-30, approved on #50 7265107536) the history after bootstrap's `RecordSnapshotDrop`
  -- (`walRestartHist`: `Hs` with the drop record of the hard state read appended when the read left one
  -- pending), synced; the read is `Hs`'s (`walRead_restartHist`)
  iprop((∃ (h : WalH GF), ⌜h.w = w⌝ ∗ storage.walOpen h 1 ∗ walHistH h (walRestartHist Hs) true ∗
      ⌜walRead Hs = some σ⌝ ∗ walMetaIs h id cid ∗ ⌜h.dir = cfg.DedicatedWALDir'⌝ ∗ walPurgeRight h ∗
      (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc (walRestartHist Hs).length) ∗
      -- (AR-10 graceful rows, option A, 2026-12-03; coordinator-E #50 7392699907) the WAL area's share at the
      -- reopened handle's area (`wal.Reopen.specSrv.law` gives it), for the graceful image (as `wal.bootOk`)
      (∃ qp, walAreaHeld h.toWalA qp)) ∗
    ⌜walReadFacts σ⌝)

/-- (wal-hdl-room, 2026-12-06) **`wal.restartOk`'s intro**: its body, exactly (as `wal.bootOk_intro`), so that a proof
outside the package (`wal.Reopen.specSrv.law_holds`) builds the slot without unsealing it. It adds nothing to the
definition: no ghost variable of the WAL is updated by it. -/
theorem wal.restartOk_intro (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64)
    (w : Loc) (σ : StorContents) (Hs : WalHist) :
    iprop((∃ (h : WalH GF), ⌜h.w = w⌝ ∗ storage.walOpen h 1 ∗ walHistH h (walRestartHist Hs) true ∗
        ⌜walRead Hs = some σ⌝ ∗ walMetaIs h id cid ∗ ⌜h.dir = cfg.DedicatedWALDir'⌝ ∗ walPurgeRight h ∗
        (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc (walRestartHist Hs).length) ∗
        (∃ qp, walAreaHeld h.toWalA qp)) ∗
      ⌜walReadFacts σ⌝) ⊢
      wal.restartOk (GF := GF) cfg id cid w σ Hs := by
  unfold wal.restartOk; exact .rfl

/-- (B4-R R4 point 1, 2026-12-05; #50 7430584424 §2) **What a crash restart's `bootstrap` gives the WAL, its rows lent**:
`wal.restartOk` at the open WAL `h` (a parameter) without the history handle and the area's share, which stay with the
keep slot's rows (`srvRowsT`'s `.handle` phase) and the code-held share; sealed as `wal.restartOk`. The graceful slot
`wal.restartOk` (reached by `axiom bootstrap.wp_proofRestart`) is unchanged: it is these three bundled
(`wal.restartOkL_bundle`). -/
@[no_expose] def wal.restartOkL (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64)
    (w : Loc) (h : WalH GF) (σ : StorContents) (Hs : WalHist) : IProp GF :=
  iprop(⌜h.w = w⌝ ∗ storage.walOpen h 1 ∗ ⌜walRead Hs = some σ⌝ ∗ walMetaIs h id cid ∗
    ⌜h.dir = cfg.DedicatedWALDir'⌝ ∗ walPurgeRight h ∗
    (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc (walRestartHist Hs).length) ∗ ⌜walReadFacts σ⌝)

/-- (wal-hdl-room, 2026-12-06) **`wal.restartOkL`'s intro**: its body, exactly, so that a proof outside the package
(`bootstrap.walHandleStepK.law_holds`) builds it without unsealing it. It adds nothing to the definition. -/
theorem wal.restartOkL_intro (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64)
    (w : Loc) (h : WalH GF) (σ : StorContents) (Hs : WalHist) :
    iprop(⌜h.w = w⌝ ∗ storage.walOpen h 1 ∗ ⌜walRead Hs = some σ⌝ ∗ walMetaIs h id cid ∗
      ⌜h.dir = cfg.DedicatedWALDir'⌝ ∗ walPurgeRight h ∗
      (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc (walRestartHist Hs).length) ∗ ⌜walReadFacts σ⌝) ⊢
      wal.restartOkL (GF := GF) cfg id cid w h σ Hs := by
  unfold wal.restartOkL; exact .rfl

/-- **The lent restart's WAL, its history and the share bundled, are the graceful one's** (`wal.restartOk`). -/
theorem wal.restartOkL_bundle (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64)
    (w : Loc) (h : WalH GF) (σ : StorContents) (Hs : WalHist) (qp : Qp) :
    wal.restartOkL (GF := GF) cfg id cid w h σ Hs ∗ walHistH h (walRestartHist Hs) true ∗
      walAreaHeld h.toWalA qp ⊢ wal.restartOk cfg id cid w σ Hs := by
  unfold wal.restartOkL wal.restartOk
  iintro ⟨⟨%Hw, Ho, %Hrd, Hm, %Hd, Hp, #Hsy, %Hf⟩, Hr, Ha⟩
  isplitl [Ho Hr Hm Hp Ha]
  · iexists h
    iframe Ho Hr Hm Hp Hsy
    isplitr; · ipureintro; exact Hw
    isplitr; · ipureintro; exact Hrd
    isplitr; · ipureintro; exact Hd
    iexists qp; iexact Ha
  · ipureintro; exact Hf

/-- (restart walk piece 5, 2026-12-11, after d4-hsc's round 9, coordinator-E #84 7594322270) **`wal.restartOkL`'s
share** (I-W): the seal opened to the shared handle at share `1` and the purge right, with the rest of its body
(persistent and pure). Exposes what the seal holds (`wal.restartOkL_intro`'s converse). -/
theorem wal.restartOkL_share (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64)
    (w : Loc) (h : WalH GF) (σ : StorContents) (Hs : WalHist) :
    wal.restartOkL (GF := GF) cfg id cid w h σ Hs ⊣⊢
      storage.walOpen h 1 ∗ walPurgeRight h ∗
      (⌜h.w = w⌝ ∗ ⌜walRead Hs = some σ⌝ ∗ walMetaIs h id cid ∗ ⌜h.dir = cfg.DedicatedWALDir'⌝ ∗
        (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc (walRestartHist Hs).length) ∗ ⌜walReadFacts σ⌝) := by
  unfold wal.restartOkL
  constructor
  · iintro ⟨%Hw, Ho, %Hrd, Hm, %Hd, Hp, Hsy, %Hf⟩
    iframe Ho Hp Hm Hsy
    ipureintro; exact ⟨Hw, Hrd, Hd, Hf⟩
  · iintro ⟨Ho, Hp, %Hw, %Hrd, Hm, %Hd, Hsy, %Hf⟩
    iframe Ho Hp Hm Hsy
    ipureintro; exact ⟨Hw, Hrd, Hd, Hf⟩

/-- (hNS H3, 2026-12-07) **What a first start's crash-mode `bootstrap` gives the WAL, its rows lent** (`bootOkK`'s
crash-mode `Hwal`): `wal.bootOk` at the created WAL `h` (a parameter) without its history handle `walHistH h [] true`
(in the keep slot's `walNoSaveF`, its second arm), the area's crash token (in `srvWalKeep`) and the area's share (beside
it in `bootOkK`); sealed as `wal.bootOk`. `wal.bootOk` is unchanged: it is these bundled (`wal.bootOkL_bundle`). -/
@[no_expose] def wal.bootOkL (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64)
    (w : Loc) (h : WalH GF) : IProp GF :=
  iprop(⌜h.w = w⌝ ∗ storage.walOpen h 1 ∗ ⌜walFoldChkFrom walFresh [] = some walFresh⌝ ∗ walMetaIs h id cid ∗
    ⌜h.dir = cfg.DedicatedWALDir'⌝ ∗ walPurgeRight h ∗
    ⌜(∃ jd, (cfg.DataDir', jd) ∈ h.R) ∧ cfg.DataDir' ≠ h.r ∧ IsUnder h.r h.dir ∧
      cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝)

/-- (hNS H3) **`wal.bootOkL`'s intro**: its body, exactly (as `wal.restartOkL_intro`). -/
theorem wal.bootOkL_intro (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64)
    (w : Loc) (h : WalH GF) :
    iprop(⌜h.w = w⌝ ∗ storage.walOpen h 1 ∗ ⌜walFoldChkFrom walFresh [] = some walFresh⌝ ∗ walMetaIs h id cid ∗
      ⌜h.dir = cfg.DedicatedWALDir'⌝ ∗ walPurgeRight h ∗
      ⌜(∃ jd, (cfg.DataDir', jd) ∈ h.R) ∧ cfg.DataDir' ≠ h.r ∧ IsUnder h.r h.dir ∧
        cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝) ⊢
      wal.bootOkL (GF := GF) cfg id cid w h := by
  unfold wal.bootOkL; exact .rfl

/-- (hNS H3) **The lent first start's WAL, its history handle, crash token and area share bundled, is
`wal.bootOk`**. -/
theorem wal.bootOkL_bundle (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64)
    (w : Loc) (h : WalH GF) (qp : Qp) :
    wal.bootOkL (GF := GF) cfg id cid w h ∗ walHistH h [] true ∗
      (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walCrashTok (W := h.W)) ∗
      walAreaHeld h.toWalA qp ⊢ wal.bootOk cfg id cid w := by
  unfold wal.bootOkL wal.bootOk walOpenedH
  iintro ⟨⟨%Hw, Ho, %Hf, Hm, %Hd, Hp, %Hg⟩, Hr, Hc, Ha⟩
  iexists h
  iframe Ho Hr Hm Hp Hc
  isplitr; · ipureintro; exact Hw
  isplitr; · ipureintro; exact ⟨Hf, Hd⟩
  isplitr; · ipureintro; exact Hg
  iexists qp; iexact Ha

/-- (d4-hsc core, 2026-12-10) **`wal.bootOkL`'s parts**: what a lent first start's `NewServer` uses of the lent WAL
(`wal.bootOk_startK`'s outputs but for the history handle, its synced mark and the area's crash token, which the lender
holds): the open WAL at `w`, its metadata, the purge's right, its directory and root geometry. The converse of
`wal.bootOkL_intro`. -/
theorem wal.bootOkL_elim (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64)
    (w : Loc) (h : WalH GF) :
    wal.bootOkL (GF := GF) cfg id cid w h ⊢
      ⌜h.w = w⌝ ∗ storage.walOpen h 1 ∗ walMetaIs h id cid ∗ walPurgeRight h ∗ ⌜h.dir = cfg.DedicatedWALDir'⌝ ∗
        ⌜(∃ jd, (cfg.DataDir', jd) ∈ h.R) ∧ cfg.DataDir' ≠ h.r ∧ IsUnder h.r h.dir ∧
          cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ := by
  unfold wal.bootOkL
  iintro ⟨%Hw, Ho, -, Hm, %Hd, Hp, %Hg⟩
  iframe Ho Hm Hp
  ipureintro; exact ⟨Hw, Hd, Hg⟩

/-- **The read's pure facts** (I1-I4; the slot kept). -/
theorem wal.restartOk_facts (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64)
    (w : Loc) (σ : StorContents) (Hs : WalHist) :
    wal.restartOk (GF := GF) cfg id cid w σ Hs ⊢ wal.restartOk cfg id cid w σ Hs ∗ ⌜walReadFacts σ⌝ := by
  unfold wal.restartOk
  iintro ⟨Hw, %Hf⟩
  iframe Hw
  ipureintro; exact ⟨Hf, Hf⟩

-- (Row 3, 2026-11-28) `wal.restartOk_start` (the restart's allocation of the non-crash durability over
-- `walRecs`, from the eager fold) is deleted: the slot no longer gives the eager fold, and nothing used it
-- (the restart allocates the crash-aware durability, `wal.restartOk_startRK`).

/-- (P5, 2026-11-25) **What a first start's crash-aware durability takes from `wal.bootOk`**: the open WAL
`h` at `w`, its (empty) history (`rnDurK_alloc`'s), the empty prefix synced, what `NewStorage` and
`Close` take, and (T1, 2026-12-02) the area's crash token at `h.W`. -/
theorem wal.bootOk_startK (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64) (w : Loc) :
    wal.bootOk (GF := GF) cfg id cid w ⊢
      ∃ h : WalH GF, ⌜h.w = w⌝ ∗ walHistH h [] true ∗
        (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc 0) ∗
        storage.walOpen h 1 ∗ walMetaIs h id cid ∗ walPurgeRight h ∗ ⌜h.dir = cfg.DedicatedWALDir'⌝ ∗
        -- (T1, 2026-12-02) the area's crash token at the WAL's generation (for `srvWalKeep`)
        (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walCrashTok (W := h.W)) ∗
        -- ((B'), 2026-12-02) the WAL's root geometry (for `srvKeepRow`)
        ⌜(∃ jd, (cfg.DataDir', jd) ∈ h.R) ∧ cfg.DataDir' ≠ h.r ∧ IsUnder h.r h.dir ∧
          cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗
        -- (AR-10 graceful rows, 2026-12-03) the WAL area's share
        (∃ qp, walAreaHeld h.toWalA qp) := by
  unfold wal.bootOk
  iintro ⟨%h, %Hw, Hwo, Hp, Hc, %Hg, Ha⟩
  icases walOpenedH_elim _ _ _ _ _ _ _ $$ Hwo with ⟨Ho, Hr, -, Hm, %Hd⟩
  icases walHistH_synced0 h _ _ $$ Hr with ⟨Hr, #Hsy⟩
  iexists h
  iframe Hr Hsy Ho Hm Hp Hc Ha
  ipureintro; exact ⟨Hw, Hd, Hg⟩

/-- (P5, 2026-11-25) **What a restart's crash-aware durability takes from `wal.restartOk`**: the open WAL
`h` at `w`, its history `Hs` (row 3, 2026-11-28: the files' history, passed through; the reader's records
`walRead Hs = some σ`, no longer the eager fold, the index bound or the commit-le), the whole history
synced, the read's facts, and what `NewStorage` and `Close` take. -/
theorem wal.restartOk_startK (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64)
    (w : Loc) (σ : StorContents) (Hs : WalHist) :
    wal.restartOk (GF := GF) cfg id cid w σ Hs ⊢
      ∃ h : WalH GF, ⌜h.w = w⌝ ∗ walHistH h (walRestartHist Hs) true ∗
        (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc (walRestartHist Hs).length) ∗
        ⌜walRead (walRestartHist Hs) = some σ ∧ walReadFacts σ⌝ ∗
        storage.walOpen h 1 ∗ walMetaIs h id cid ∗ walPurgeRight h ∗ ⌜h.dir = cfg.DedicatedWALDir'⌝ ∗
        -- (AR-10 graceful rows, option A, 2026-12-03) the WAL area's share
        (∃ qp, walAreaHeld h.toWalA qp) := by
  unfold wal.restartOk
  iintro ⟨⟨%h, %Hw, Ho, Hr, %Hrd, Hm, %Hd, Hp, #Hsy, Ha⟩, %Hf⟩
  iexists h
  iframe Hr Hsy Ho Hm Hp Ha
  ipureintro; exact ⟨Hw, ⟨by rw [walRead_restartHist]; exact Hrd, Hf⟩, Hd⟩

end defs

end EtcdGrove
end Perennial
