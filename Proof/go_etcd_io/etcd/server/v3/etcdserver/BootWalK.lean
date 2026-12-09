/-
(hNS H7, (d) + F1 (S1), 2026-12-09; ledger "hNS H7 (d) + F1", (S1); coordinator-E #84 7545876412) **The WAL part of a
first start at `wal.Create.specSrv`'s client**: the vocabulary of `bootstrapNewWAL.spec` and `bootstrapStorage.spec`,
which take the fresh area without its disk fragment and crash token (`bootFs.walPartK`), `specSrv`'s two client updates
(`wal.createUs`, verbatim) and give the opened WAL with the client's `Q2` (`wal.bootOkQ`). The plain start's client
(`wal.plainQ1`, `wal.plainQ2`: the client owns the WAL directory) gives back `bootFs.walPart` and `wal.bootOk`
(`bootFs.walPart_split`, `wal.bootOkQ_plain`); the crash-mode first start's keeps the disk in the WAL lend's invariant
and gives the history handle to the keep slot (`srvKeepFirst_createEnd`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateDefs
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Exist

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The WAL part of a first start at the area `a`, without the area's disk fragment and crash token**
(`bootFs.walPart` at `walAreaFreshAK a`): what a client of `wal.Create.specSrv` that keeps those hands on. -/
def bootFs.walPartK (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) : IProp GF :=
  iprop(⌜cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗ walAreaFreshAK a (srvWalDirOf cfg.DataDir') ∗
    ⌜∃ jd, (cfg.DataDir', jd) ∈ a.R ∧ cfg.DataDir' ≠ a.r⌝)

/-- **`wal.Create.specSrv`'s two client updates** at the area `a` and the metadata `walMetaEnc id cid`, verbatim: the
rename's (plain) and `pdir.Close`'s success (crash-aware). -/
def wal.createUs (a : WalA GF) (id cid : w64) (Q1 : Nat → IProp GF) (Q2 : WalH GF → IProp GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop((AU <{ ∃∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI a.dir i o ∗ ⌜wal.ExistFalseOk o⌝ }>
          @ WalFs.walAuMask, ∅
        <{ WalFs.walDiskAtI a.dir i (walDurFresh (walMetaEnc id cid)) ∗ WalFs.walCleanI a.dir i,
           COMM Q1 i }>) ∗
    (∀ (i : Nat) (h : WalH GF), ⌜h.toWalA = a ∧ h.γ.inc = i ∧ h.md = walMetaEnc id cid⌝ -∗ Q1 i -∗
      notCrashed -∗ AU <{ WalFs.walDiskAtI a.dir i (walDurFresh (walMetaEnc id cid)) }> @ WalFs.walAuMask, ∅
        <{ walHistH h [] true, COMM notCrashed ∗ Q2 h }>))

/-- **The opened WAL as `wal.Create.specSrv` leaves it**, in `bootOkK`'s crash-mode shape (`wal.bootOkL` and the area's
whole share), with the client's `Q2 h`. -/
def wal.bootOkQ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64) (w : Loc) (a : WalA GF)
    (Q2 : WalH GF → IProp GF) : IProp GF :=
  iprop(∃ h : WalH GF, ⌜h.toWalA = a⌝ ∗ wal.bootOkL cfg id cid w h ∗ walAreaHeld a 1 ∗ Q2 h)

/-- The plain start's `Q1`: the client owns the WAL directory, so the rename hands it the fresh WAL's fragment and the
clean record. -/
def wal.plainQ1 (a : WalA GF) (md : List w8) (i : Nat) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(WalFs.walDiskAtI a.dir i (walDurFresh md) ∗ WalFs.walCleanI a.dir i)

/-- The plain start's `Q2`: the history handle and the area's crash token. -/
def wal.plainQ2 (a : WalA GF) (h : WalH GF) : IProp GF :=
  iprop(walHistH h [] true ∗ (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := a.W)))

/-- **The plain client's updates from the fresh area** (until (S1) `createSrv_pre`, private to
`bootstrapNewWAL.wp_proof`): the rename's from `walAbsent` (`walAreaFreshA_iffK`), the end update from `Q1 i` and the
crash token. -/
theorem wal.createUs_plain (a : WalA GF) (dir : GoString) (id cid : w64) :
    walAreaFreshA a dir ⊢ walAreaFreshAK a dir ∗
      wal.createUs a id cid (wal.plainQ1 a (walMetaEnc id cid)) (wal.plainQ2 a) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Ha
  icases (walAreaFreshA_iffK a dir).1 $$ Ha with ⟨Hk, Hct, Hab⟩
  iframe Hk
  iunfold wal.createUs
  isplitl [Hab]
  · iauintro
    unfold atomic_acc
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iunfold WalFs.walAbsent at Hab
    iunfold WalFs.walDirIs at Hab
    icases Hab with ⟨%M, %I, HM, HI, %hM⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ WalFs.walAuMask from Std.LawfulSet.empty_subset)
    iintro Hclose
    iexists WalFs.incOf I a.dir, none
    isplitl [HM HI]
    · isplitl
      · iunfold WalFs.walDirIsI
        iexists M, I
        iframe HM HI
        ipureintro; exact ⟨hM, rfl⟩
      · ipureintro; exact Or.inl rfl
    isplit
    · iintro ⟨Hd, -⟩
      imod Hclose with -
      imodintro
      iunfold WalFs.walAbsent
      iunfold WalFs.walDirIs
      iunfold WalFs.walDirIsI at Hd
      icases Hd with ⟨%M', %I', HM, HI, %h1, -⟩
      iexists M', I'
      iframe HM HI
      ipureintro; exact h1
    · iintro Hpost
      imod Hclose with -
      imodintro
      unfold wal.plainQ1
      iexact Hpost
  · iintro %i %h %hh HQ Hnc
    obtain ⟨rfl, -, -⟩ := hh
    unfold wal.plainQ1
    icases HQ with ⟨Hd, -⟩
    iauintro
    unfold atomic_acc
    isimp only [texist_nil, tforall_nil, Std.Tele.app]
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ WalFs.walAuMask from Std.LawfulSet.empty_subset)
    iintro Hclose
    iframe Hd
    isplit
    · iintro Hd
      imod Hclose with -
      imodintro
      iframe
    · iintro Hh
      imod Hclose with -
      imodintro
      iframe Hnc
      unfold wal.plainQ2
      iframe Hh Hct

/-- **`bootFs.walPart` is `bootFs.walPartK` with the plain client's updates.** -/
theorem bootFs.walPart_split (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64) :
    bootFs.walPart (GF := GF) cfg ⊢ ∃ a : WalA GF, bootFs.walPartK cfg a ∗
      wal.createUs a id cid (wal.plainQ1 a (walMetaEnc id cid)) (wal.plainQ2 a) := by
  iintro Hwp
  iunfold bootFs.walPart at Hwp
  icases Hwp with ⟨%Hwd, %a, Hwa, %Hgeo⟩
  icases wal.createUs_plain a _ id cid $$ Hwa with ⟨Hk, Hus⟩
  iexists a
  iframe Hus
  iunfold bootFs.walPartK
  iframe Hk
  ipureintro; exact ⟨Hwd, Hgeo⟩

/-- **The plain client's opened WAL is `wal.bootOk`** (`wal.bootOkL_bundle`). -/
theorem wal.bootOkQ_plain (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64) (w : Loc)
    (a : WalA GF) :
    wal.bootOkQ cfg id cid w a (wal.plainQ2 a) ⊢ wal.bootOk cfg id cid w := by
  iintro Hq
  iunfold wal.bootOkQ at Hq
  icases Hq with ⟨%h, %Hha, Hok, Hheld, HQ⟩
  subst Hha
  unfold wal.plainQ2
  icases HQ with ⟨Hh, Hct⟩
  iapply wal.bootOkL_bundle cfg id cid w h 1
  iframe Hok Hh Hct Hheld

end defs

end EtcdGrove
end Perennial
