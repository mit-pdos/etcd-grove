/-
**The stop's slot in the boot hub** (2026-11-05, the restart plan's R2b-3d; hub request H1, accepted
by the coordinator; the slot convention, `notes/spec-first-plan.md`, "The slot convention"). Lean-first.

`NewServer` keeps for the server's stop what no other part of its postcondition carries: the raft
loop's stop claim and the transport key's server (for `raftNode.stop`), the lessor's stop right and,
with auth off, the auth store's `Close` (for `Cleanup`), the store's readers it hands to nobody (for
the backend's `Close`, gap 4's census), and the storage registry's authority with the WAL's
directory (for the image). `NewServer.specG` names them only through `srvStop.keep s cfg E γrn γk`,
sealed (`etc/import-all.txt`), over the whole records it reads: the server, the configuration, the
apply environment (the store `E.s`, `E.γ`; the auth mode `E.authOn`), the raft wrapper's names and
the transport key's name. A later stop piece (auth on's closer, a lease slot's stop) changes the
sealed body and these laws, not the hub's text. Until 2026-11-05 the pieces were inline in the hub
(`srvStopKeep`, `srvTrKeyOf`, `□ (⌜on = false⌝ → srvCleanupOwn)`).

**Laws.** `srvStop.keep_intro` (`NewServer`'s proof); `srvStop.keep_split` into the four
consumers' parts (sealed too), each with one narrow elimination into what its consumer takes, all
used by `run`'s deferred shutdown (`run.spec`):
* `srvStop.raft_stop`: with the live transport, the raft loop's stop claim and the raft
  environment's `ST` (`srvTrStopK γk`), what `raftNode.stop.spec` takes;
* `srvStop.cleanup_pieces`: the lessor's stop right and the auth store's invariant at the server's field,
  what `Cleanup.spec` takes besides the apply thread's;
* `srvStop.census_readers`: the kept reader tokens, the compactor's included, at any retention;
* `srvStop.image_inputs`: at the data directory `dd`, the registry's authority and the WAL's
  directory, `<dd>/member/wal`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section slot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The raft side of the stop (sealed): the raft loop's stop claim, and the server the transport's
key names. -/
@[no_expose] def srvStop.raftPart (s : Loc) (γrn : RNNames GF) (γk : GName) : IProp GF :=
  iprop(rnStopClaim γrn ∗ srvTrKeyOf γrn.node γrn.id s γk)

/-- `Cleanup`'s part of the stop (sealed): the lessor's stop right, and the auth store's invariant at
the server's field (`srvCleanupOn`, for its `Close`; no-mode N3 m5a, 2026-12-06: until then, with auth
off, the store's `Close` at no resource, `srvCleanupOwn`), and (#102 item 6, C0, 2026-12-22)
the requests' readers (`srvReqRdStock`; 2026-12-27: `start` lends them, and `run` puts them back). -/
@[no_expose] def srvStop.cleanupPart (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(srvReqRdStock E.γ E.γlv ∗ (∃ lp : Loc, srvLessorAddr s ↦□ lease.lessorIface lp ∗ lease.lessorStopTok lp) ∗
    srvCleanupOn s E)

/-- The census's part (sealed): the store's reader tokens `NewServer` hands to nobody (`srvKeepRdN`; two of them lent to
the hash monitors while they run, `srvStop.slotL_lend`, and one before `Start` to the initial corruption check,
`srvStop.keep_borrow`), the configuration's retention field and the server's `compactor` field. (#102 item 6, C0, 2026-12-22) Until
then also the compactor's token (M6b-1, 2026-12-10: the compactor holds the store's `Rev` right instead), now one of
the requests' (`srvReqRdN`). -/
@[no_expose] def srvStop.censusPart (s : Loc) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  iprop(mvcc.api.mvccReaders E.γ srvKeepRdN ∗
    srvCfgFieldAddr s go!"AutoCompactionRetention" ↦□ cfg.AutoCompactionRetention' ∗
    (∃ cp : GoInterface, srvCompactorAddr s ↦□ cp))

/-- The image's part (sealed): the storage registry's authority with its storages' cells (AR-10
graceful, 2026-12-03: `memStorCells`, the witness of a restart's fresh storage), the configuration's data and WAL
directories, read-only, and the raft wrapper's storage, its WAL (`γrn.wal.h`, wal-link L3: until then
`walDirOf (storage.walOf st)`) the configuration's WAL directory (wal-link P2: the dedicated one). -/
@[no_expose] def srvStop.imagePart (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (γrn : RNNames GF) : IProp GF :=
  iprop((letI : MemStorReg GF := ⟨γrn.node.reg⟩; ∃ M : GMap Loc MemStorNamesRec, iprop(memStorRegAuth M ∗
        memStorCells M)) ∗
    srvCfgFieldAddr s go!"DataDir" ↦□ cfg.DataDir' ∗
    srvCfgFieldAddr s go!"DedicatedWALDir" ↦□ cfg.DedicatedWALDir' ∗
    (∃ st : GoInterface, rnStorageAddr (srvRAddr s) ↦□ st ∗
      ⌜γrn.wal.h.dir = cfg.DedicatedWALDir'⌝) ∗
    -- (AR-10 graceful rows, 2026-12-03; coordinator-E #50 7392699907) the WAL area's share at the raft
    -- wrapper's WAL, for the graceful image's files row
    (∃ qp, walAreaHeld γrn.wal.h.toWalA qp) ∗
    -- (AR-10 graceful rows, 2026-12-03; coordinator-E #50 7394149881) the data and member directories as a
    -- restart's `TouchDirAll`s take them (`bootOk`'s or `bootOkR`'s `HrDirs`), for the graceful image's row
    srvRestartDirs cfg.DataDir' ∗
    -- (row 6b-2, 2026-12-19) the snapshot directory's defragmentation names, which a graceful restart lends `bootstrap`
    -- (`bootstrapRestartContract`'s `g = true` arm) and gets back
    -- (2026-12-28) and the tracked share of its open directory
    srvSnapSlot γrn.node γrn.id (config.snapDirOf cfg.DataDir'))

/-- **What `NewServer` keeps for the server's stop** (sealed; see the file header). -/
@[no_expose] def srvStop.keep (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) : IProp GF :=
  iprop(srvStop.raftPart s γrn γk ∗ srvStop.cleanupPart s E ∗ srvStop.censusPart s E cfg ∗
    srvStop.imagePart s cfg γrn)

/-- **The slot, from what `NewServer` holds at its return.** -/
theorem srvStop.keep_intro (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) :
    rnStopClaim γrn ∗ srvTrKeyOf γrn.node γrn.id s γk ∗
      srvReqRdStock E.γ E.γlv ∗
      (∃ lp : Loc, srvLessorAddr s ↦□ lease.lessorIface lp ∗ lease.lessorStopTok lp) ∗
      srvCleanupOn s E ∗
      mvcc.api.mvccReaders E.γ srvKeepRdN ∗
      srvCfgFieldAddr s go!"AutoCompactionRetention" ↦□ cfg.AutoCompactionRetention' ∗
      (∃ cp : GoInterface, srvCompactorAddr s ↦□ cp) ∗
      (letI : MemStorReg GF := ⟨γrn.node.reg⟩; ∃ M : GMap Loc MemStorNamesRec, iprop(memStorRegAuth M ∗
        memStorCells M)) ∗
      srvCfgFieldAddr s go!"DataDir" ↦□ cfg.DataDir' ∗
      srvCfgFieldAddr s go!"DedicatedWALDir" ↦□ cfg.DedicatedWALDir' ∗
      (∃ st : GoInterface, rnStorageAddr (srvRAddr s) ↦□ st ∗
        ⌜γrn.wal.h.dir = cfg.DedicatedWALDir'⌝) ∗
      (∃ qp, walAreaHeld γrn.wal.h.toWalA qp) ∗
      srvRestartDirs cfg.DataDir' ∗ srvSnapSlot γrn.node γrn.id (config.snapDirOf cfg.DataDir') ⊢
    srvStop.keep (GF := GF) s cfg E γrn γk := by
  iintro ⟨Hc, Hk, Hg, Hl, Ha, Hr, Hret, Hcp, Hreg, Hdd, Hwd, Hst, Hwa, Hrd, Hdf⟩
  unfold srvStop.keep srvStop.raftPart srvStop.cleanupPart srvStop.censusPart srvStop.imagePart
  iframe

/-- **`Cleanup`'s and the census's sealed parts from their rows** (`keep_intro`'s rows for them; P10 piece 3,
2026-12-10): for a lent first start's keep, whose rows are not sealed (`srvStop.restL (some L)`, `StopCrash.lean`'s
`srvStop.image_inputsL`). -/
theorem srvStop.cleanupCensus_intro (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) :
    srvReqRdStock E.γ E.γlv ∗ (∃ lp : Loc, srvLessorAddr s ↦□ lease.lessorIface lp ∗ lease.lessorStopTok lp) ∗
      srvCleanupOn s E ∗
      mvcc.api.mvccReaders E.γ srvKeepRdN ∗
      srvCfgFieldAddr s go!"AutoCompactionRetention" ↦□ cfg.AutoCompactionRetention' ∗
      (∃ cp : GoInterface, srvCompactorAddr s ↦□ cp) ⊢
    srvStop.cleanupPart (GF := GF) s E ∗ srvStop.censusPart s E cfg := by
  iintro ⟨Hg, Hl, Ha, Hr, Hret, Hcp⟩
  unfold srvStop.cleanupPart srvStop.censusPart
  iframe

/-- (#102 item 6, C0, 2026-12-22) The keep's store reader tokens apart (`srvStop.keepML_lend`). -/
theorem srvStop.keep_readers (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) :
    srvStop.keep (GF := GF) s cfg E γrn γk ⊢ mvcc.api.mvccReaders E.γ srvKeepRdN ∗
      (mvcc.api.mvccReaders E.γ srvKeepRdN -∗ srvStop.keep s cfg E γrn γk) := by
  unfold srvStop.keep srvStop.censusPart
  iintro ⟨H1, H2, ⟨H, H3⟩, H4⟩
  iframe H
  iintro H
  iframe H1 H2 H H3 H4

/-- (#102 item 6, 2026-12-23) **What `start` takes out of the keep**: the requests' readers (`srvReqRdStock`) and the store reader tokens (`srvStop.keepML_lend`). -/
theorem srvStop.keep_lend (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) :
    srvStop.keep (GF := GF) s cfg E γrn γk ⊢ srvReqRdStock E.γ E.γlv ∗ mvcc.api.mvccReaders E.γ srvKeepRdN ∗
      (srvReqRdStock E.γ E.γlv ∗ mvcc.api.mvccReaders E.γ srvKeepRdN -∗ srvStop.keep s cfg E γrn γk) := by
  unfold srvStop.keep srvStop.cleanupPart srvStop.censusPart
  iintro ⟨H1, ⟨Hg, H2⟩, ⟨H, H3⟩, H4⟩
  iframe Hg H
  iintro ⟨Hg, H⟩
  iframe H1 Hg H2 H H3 H4

/-- **Every reader token of the store and the whole live flag, for `Cleanup`** (#102 item 6, 2026-12-27): the stop's
(`srvKeepRdN`, and half the flag), the apply thread's, and the requests', collected (`srvReqRd_collect`). -/
theorem srvReqRdStock_whole (hRdS : mvcc.api.mvccReaders_split.law (GF := GF)) (γ : mvcc.api.MvccName) (γlv : GName) :
    mvcc.api.mvccReaders (GF := GF) γ srvKeepRdN ∗ mvcc.api.mvccReaders γ 1 ∗ srvReqRdStock γ γlv ∗
        dghostVar γlv (DFrac.own (1 : Qp).half) false ⊢
      mvcc.api.mvccReaders γ mvcc.api.mvccReaderN ∗ dghostVar γlv (DFrac.own 1) false := by
  iintro ⟨H1, H2, H3, Hlv⟩
  iunfold srvReqRdStock at H3
  icases H3 with ⟨H3, Hlv2⟩
  isplitl [H1 H2 H3]
  · rw [← srvKeepRdN_total]
    iapply (hRdS γ _ _).2
    iframe H3
    iapply (hRdS γ _ _).2
    iframe H1 H2
  · ihave Hlv := (dgFalse_split γlv (1 : Qp).half (1 : Qp).half).2 $$ [Hlv Hlv2]
    · iframe Hlv Hlv2
    rw [Qp.half_add_half]
    iexact Hlv

/-- (#102 item 6, C0, 2026-12-22) **One store reader token out of the keep, and the keep back from it**: the initial corruption check's,
which runs before `Start` over the ungated hasher (`server.go:382`, `corrupt.go:99`). The keep is whole again before `start`
lends the monitors theirs, and before a stop. -/
theorem srvStop.keep_borrow (hRdS : mvcc.api.mvccReaders_split.law (GF := GF)) (s : Loc)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) :
    srvStop.keep (GF := GF) s cfg E γrn γk ⊢ mvcc.api.mvccReaders E.γ 1 ∗
      (mvcc.api.mvccReaders E.γ 1 -∗ srvStop.keep s cfg E γrn γk) := by
  obtain ⟨m, hm⟩ := srvKeepRdN_two
  iintro H
  icases srvStop.keep_readers s cfg E γrn γk $$ H with ⟨H, Hk⟩
  rw [hm]
  icases (hRdS E.γ (m + 1) 1).1 $$ H with ⟨H, H1⟩
  iframe H1
  iintro H1
  iapply Hk
  iapply (hRdS E.γ (m + 1) 1).2
  iframe H H1

/-- **The slot, split into its consumers' parts.** -/
theorem srvStop.keep_split (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) :
    srvStop.keep (GF := GF) s cfg E γrn γk ⊢
      srvStop.raftPart s γrn γk ∗ srvStop.cleanupPart s E ∗ srvStop.censusPart s E cfg ∗
        srvStop.imagePart s cfg γrn := by
  unfold srvStop.keep; exact .rfl

/-- **The server's configured retention** (persistent; the `cmp` removal's Stage A, 2026-12-06): the
slot's record of the configuration's `AutoCompactionRetention` field (etcdstart's `newServerMode` reads
it; until M6b-1, 2026-12-10, a stop request took it at 0). -/
theorem srvStop.retention (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) :
    srvStop.keep (GF := GF) s cfg E γrn γk ⊢
      srvCfgFieldAddr s go!"AutoCompactionRetention" ↦□ cfg.AutoCompactionRetention' ∗
        srvStop.keep s cfg E γrn γk := by
  unfold srvStop.keep srvStop.censusPart
  iintro ⟨Hr, Hc, ⟨Hrs, #Hret, Hcp⟩, Hi⟩
  iframe Hret
  iframe

/-- **`raftNode.stop`'s pieces**: with the server's live transport (the apply thread's, `srvApRes`),
the raft loop's stop claim and the transport's stop right at the key (`srvTrStopK γk`, the server's
raft environment's `ST`). -/
theorem srvStop.raft_stop (s : Loc) (γrn : RNNames GF) (γk : GName) :
    srvStop.raftPart (GF := GF) s γrn γk ∗ srvMemberIDAddr s ↦□ γrn.id ∗ srvTrStop γrn.node s ⊢ rnStopClaim γrn ∗ srvTrStopK γk := by
  unfold srvStop.raftPart
  iintro ⟨⟨Hc, #Hk⟩, #Hm, Ht⟩
  iframe Hc
  iapply srvTrStopK_of γrn.node γrn.id s γk
  iframe Hk Hm Ht

/-- **`Cleanup`'s pieces** (besides the apply thread's): the lessor's stop right, and the auth
store's invariant at the server's field (no-mode N3 m5a: until then, with auth off, its closer at no
resource). -/
theorem srvStop.cleanup_pieces (s : Loc) (E : apply.AEnv GF) :
    srvStop.cleanupPart (GF := GF) s E ⊢
      srvReqRdStock E.γ E.γlv ∗
      (∃ lp : Loc, srvLessorAddr s ↦□ lease.lessorIface lp ∗ lease.lessorStopTok lp) ∗
      srvCleanupOn s E := by
  unfold srvStop.cleanupPart
  iintro ⟨Hg, Hl, #Ha⟩
  iframe Hg Hl Ha

/-- **The census's readers**: the store readers kept for the stop. -/
theorem srvStop.census_readers (s : Loc) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    srvStop.censusPart (GF := GF) s E cfg ⊢ mvcc.api.mvccReaders E.γ srvKeepRdN := by
  unfold srvStop.censusPart
  iintro ⟨Hrs, -, -⟩
  iexact Hrs

/-- **The image's inputs** at the data directory `dd` with its dedicated WAL directory
(`srvDataDir`): the storage registry's authority, and the raft wrapper's storage writing the WAL in
`srvWalDirOf dd` (wal-link P2; until then `<dd>/member/wal`, no dedicated directory). -/
theorem srvStop.image_inputs (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (γrn : RNNames GF) (dd : GoString) :
    srvStop.imagePart (GF := GF) s cfg γrn ∗ srvDataDir s dd ⊢
      (letI : MemStorReg GF := ⟨γrn.node.reg⟩; ∃ M : GMap Loc MemStorNamesRec, iprop(memStorRegAuth M ∗
        memStorCells M)) ∗
      (∃ st : GoInterface, rnStorageAddr (srvRAddr s) ↦□ st ∗
        ⌜γrn.wal.h.dir = srvWalDirOf dd⌝) ∗
      -- (AR-10 graceful rows, 2026-12-03) the WAL area's share
      (∃ qp, walAreaHeld γrn.wal.h.toWalA qp) ∗
      -- (AR-10 graceful rows, 2026-12-03) the data and member directories, at `dd`
      srvRestartDirs dd ∗
      -- (row 6b-2) the defragmentation names
      srvSnapSlot γrn.node γrn.id (config.snapDirOf dd) := by
  unfold srvStop.imagePart
  iintro ⟨⟨Hreg, #Hdd, #Hwd, ⟨%st, #Hst, %Hw⟩, Hwa, Hrd, Hdf⟩, #Hdir⟩
  iunfold srvDataDir at Hdir
  icases Hdir with ⟨#Hdd', #Hwd'⟩
  icombine Hdd Hdd' gives %Heq1
  icombine Hwd Hwd' gives %Heq2
  ihave Hrd : srvRestartDirs (GF := GF) dd $$ [Hrd]
  · first
      | (rw [← Heq1]; iexact Hrd)
      | (rw [Heq1]; iexact Hrd)
  ihave Hdf : srvSnapSlot (GF := GF) γrn.node γrn.id (config.snapDirOf dd) $$ [Hdf]
  · first
      | (rw [← Heq1]; iexact Hdf)
      | (rw [Heq1]; iexact Hdf)
  iframe Hreg Hwa Hrd Hdf
  iexists st
  iframe Hst
  ipureintro
  rw [Hw, Heq2]

/-- **The stop's slot where `start` and `run` take it** (2026-11-05, the restart plan's R2c-3; the
user's Q5 (a), adapted: `questions.md` D-d): what `NewServer` kept for the stop (`srvStop.keep`) at
the raft wrapper's names `γrn`, at some configuration `cfg` and transport key `γk`, the key the one
the raft environment's transport stop right `Er.ST` names (a fact of the construction, `srvErM`'s:
D1, until then `run.specStop`'s premise). A conjunct of `start`'s construction premise
(`isServerBuiltC`) and, R2c-4, of `run`'s (`isServerRunC`), so that no caller of `Start` hands it
separately. (#102 item 6, 2026-12-22) And the environment's mode `Er.keep = false`: the stop takes raft's records out,
for the image. -/
def srvStop.slot (s : Loc) (E : apply.AEnv GF) (γrn : RNNames GF) (Er : RNEnv GF) : IProp GF :=
  iprop(∃ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γk : GName),
    srvStop.keep s cfg E γrn γk ∗ ⌜Er.ST = srvTrStopK γk ∧ Er.keep = false⌝)

/-- **The slot from what `NewServer` kept** (R2c review F4): its `srvStop.keep`, at the transport
key the raft environment's stop right names. -/
theorem srvStop.slot_intro (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) (Er : RNEnv GF) (h : Er.ST = srvTrStopK γk)
    (hk : Er.keep = false := by rfl) :
    srvStop.keep s cfg E γrn γk ⊢ srvStop.slot (GF := GF) s E γrn Er := by
  iintro H
  iunfold srvStop.slot
  iexists cfg, γk
  iframe H
  ipureintro; exact ⟨h, hk⟩

/-- **The configuration's data directory field** (persistent; R2c-4): the slot's `DataDir`, which
`start` records in the stop right (`srvStopRight`) so that the stop's image names it. -/
theorem srvStop.dataDirField (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) :
    srvStop.keep (GF := GF) s cfg E γrn γk ⊢
      srvCfgFieldAddr s go!"DataDir" ↦□ cfg.DataDir' ∗ srvStop.keep s cfg E γrn γk := by
  unfold srvStop.keep srvStop.imagePart
  iintro ⟨Hr, Hc, Hcs, Hreg, #Hdd, #Hwd, Hst, Hwa, Hrd⟩
  iframe Hdd
  iframe
  iexact Hwd

/-- **The server's data directory** (persistent; R2c-5, `questions.md` D2): with the data
directory's dedicated WAL directory (`srvWalDirOf dd`, wal-link P2; until then none), the slot's
configuration fields are the data directory's record (`srvDataDir`), which the stop request carries and
the image names. -/
theorem srvStop.dataDir (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : apply.AEnv GF) (γrn : RNNames GF) (γk : GName) (dd : GoString) (hdd : cfg.DataDir' = dd)
    (hw : cfg.DedicatedWALDir' = srvWalDirOf dd) :
    srvStop.keep (GF := GF) s cfg E γrn γk ⊢ srvDataDir s dd ∗ srvStop.keep s cfg E γrn γk := by
  subst hdd
  have heq : (srvCfgFieldAddr s go!"DedicatedWALDir" ↦□ cfg.DedicatedWALDir' : IProp GF) =
      (srvCfgFieldAddr s go!"DedicatedWALDir" ↦□ srvWalDirOf cfg.DataDir' : IProp GF) := by rw [hw]
  unfold srvStop.keep srvStop.imagePart
  iintro ⟨Hr, Hc, Hcs, Hreg, #Hdd, #Hwd, Hst, Hwa, Hrd⟩
  isplitr
  · iunfold srvDataDir
    iframe Hdd
    rw [← heq]
    iexact Hwd
  iframe
  iframe #

end slot

end EtcdGrove
end Perennial
