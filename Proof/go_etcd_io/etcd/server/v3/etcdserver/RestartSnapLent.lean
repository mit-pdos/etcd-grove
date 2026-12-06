/-
(B4-R R21, 2026-12-06, `notes/etcd-crash-b4r-r4.md`, "R20" and "R21"; DRAFT pending coordinator-E's OK) **The crash-mode
files form of `recoverSnapshot`'s `ValidSnapshotEntries`** (R13's step 5): the files form `srvFw` (R20's `Fw`) and its
torn outcome `srvFwT` (`FwT`) over the slot's lent rows, the two frame laws `specRestartAtM` takes, and the lent instance
of `wal.ValidSnapshotEntries.specFilesAt` over the restated torn law (`wal.ValidSnapshotEntries.tornLaw`, update form).

`srvFw Q` holds the WAL files' code-held part (`walFilesH`), the lent rows (`srvFilesLent` over `srvRowsT`) and the
frame's capability `fwCap Wt Q`: `Q` lends code's witness at `⟨.files false, b⟩` (for some backend phase `b`) and takes
it back. The rows are read at that phase through `srvRowsT_named` (the kept files with their facts at the rows' `B.Hs`
and their name), and given back unchanged. The torn outcome keeps the rows lent and adds the persistent torn mark
`walTornI B.a.dir B.iw`. The instance is over the torn law alone: its update form covers every arm (the error and
base-pair arms are the ones the proved `wal.ValidSnapshotEntries.spec` gives), as the plain `specFilesAt_T` is.

Defs tier (the torn law a hypothesis). Not linked yet: the consumer is the crash core's `specRestartAtM` instance.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.recoverSnapshot
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.ValidSnapshotEntriesTorn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The frame's capability**: the frame `Q` lends code's witness at the kept files' phase `⟨.files false, b⟩` and
takes it back. -/
def fwCap (Wt : RowPh → IProp GF) (Q : IProp GF) : IProp GF :=
  iprop(Q -∗ ∃ b : BkPh, Wt ⟨.files false, b⟩ ∗ (Wt ⟨.files false, b⟩ -∗ Q))

/-- **A frame holding code's witness at the kept files' phase has the capability** (the crash contract's `Qc0` and
`Qs`, at `w = .files false`, are of this form). -/
theorem fwCap_files (Wt : RowPh → IProp GF) (b : BkPh) (X : IProp GF) :
    ⊢ fwCap Wt iprop(Wt ⟨.files false, b⟩ ∗ X) := by
  unfold fwCap
  iintro ⟨Hw, Hx⟩
  iexists b
  iframe Hw
  iintro Hw
  iframe Hw Hx

/-- **The crash-mode files form** (R20's `Fw`), over the slot's lent rows (`srvFilesLent` over `srvRowsT id0 B KT KB`):
the files of `B` (`a`, `cid`, `σ`, `Hs` are the rows'), their code-held part, and the frame's capability. -/
def srvFw (Nk : Namespace) (Wt : RowPh → IProp GF) (id0 : w64) (B : SrvRowsB GF) (KT : IProp GF)
    (KB : GName → backend.Data → backend.Data → IProp GF) (RowsP : RowPh → IProp GF)
    (Q : IProp GF) (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) : IProp GF :=
  iprop(⌜a = B.a ∧ id = id0 ∧ cid = B.cid ∧ σ = B.σ ∧ Hs = B.Hs⌝ ∗ walFilesH a ∗
    srvFilesLent Nk Wt (srvRowsT id0 B KT KB) RowsP ∗ □ fwCap Wt Q)

/-- **The crash-mode torn outcome** (R20's `FwT`): the rows still lent, the code-held part, and the persistent torn
mark of the rows' incarnation. -/
def srvFwT (Nk : Namespace) (Wt : RowPh → IProp GF) (id0 : w64) (B : SrvRowsB GF) (KT : IProp GF)
    (KB : GName → backend.Data → backend.Data → IProp GF) (RowsP : RowPh → IProp GF)
    (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) : IProp GF :=
  iprop(⌜a = B.a ∧ id = id0 ∧ cid = B.cid ∧ σ = B.σ ∧ Hs = B.Hs⌝ ∗ walFilesH a ∗
    srvFilesLent Nk Wt (srvRowsT id0 B KT KB) RowsP ∗
    (letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W; WalFs.walTornI B.a.dir B.iw))

/-- **The frame law** (both of `specRestartAtM`'s `□ (Fw (openFrameM md0 Qc0) … -∗ Fw (openFrameM md0 Qs) …)` and
back): the files form moves to any frame that has the capability. -/
theorem srvFw_swap (Nk : Namespace) (Wt : RowPh → IProp GF) (id0 : w64) (B : SrvRowsB GF) (KT : IProp GF)
    (KB : GName → backend.Data → backend.Data → IProp GF) (RowsP : RowPh → IProp GF)
    (Q1 Q2 : IProp GF) (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist)
    (hcap : ⊢ fwCap Wt Q2) :
    ⊢ □ (srvFw Nk Wt id0 B KT KB RowsP Q1 a id cid σ Hs -∗ srvFw Nk Wt id0 B KT KB RowsP Q2 a id cid σ Hs) := by
  iintro !> Hf
  iunfold srvFw at Hf
  iunfold srvFw
  icases Hf with ⟨%heq, Hh, #Hlent, -⟩
  isplitr
  · ipureintro; exact heq
  iframe Hh Hlent
  imodintro
  iapply hcap

/-- **The kept files read out of the rows at `⟨.files false, b⟩`, with their name** (`srvRowsT_unl0`'s lens with the
same state put back, and the row's persistent `walNamed`). -/
theorem srvRowsT_named (id0 : w64) (B : SrvRowsB GF) (KT : IProp GF)
    (KB : GName → backend.Data → backend.Data → IProp GF) (b : BkPh) :
    srvRowsT id0 B KT KB ⟨.files false, b⟩ ⊢
      (letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
      iprop(∃ d : WalDur, WalFs.walDiskAtI B.a.dir B.iw d ∗ WalFs.walNamed B.a.dir B.iw ∗
        ⌜walFilesFactsC id0 B.cid B.σ B.Hs d ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗
        (WalFs.walDiskAtI B.a.dir B.iw d -∗ srvRowsT id0 B KT KB ⟨.files false, b⟩))) := by
  letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
  unfold srvRowsT
  simp only [srvWalRowT, walFilesK]
  iintro ⟨⟨⟨%d, Hd, #Hn, Hsy, %hf⟩, Htok⟩, Hb⟩
  iexists d
  isplitl [Hd]
  · iexact Hd
  isplitr
  · iexact Hn
  isplitr
  · ipureintro; simpa using hf
  iintro Hd
  iframe Hb Htok
  iexists d
  iframe Hd Hn Hsy
  ipureintro; exact hf

/-- **The lent `specFilesAt`** (crash mode, not `nt`): the files form `srvFw`, the torn outcome `srvFwT`, the member's
snapshot directory's handle and `snapSaved γd`, over the restated torn law. The client's update opens the lent rows
with the witness the frame lends (`fwCap`), reads the kept files with their facts and name (`srvRowsT_named`) and puts
them back unchanged, the witness back into the frame. -/
theorem wal.ValidSnapshotEntries.specFilesAt_lent
    (hT : wal.ValidSnapshotEntries.tornLaw (GF := GF) (hG := hG))
    (Nk : Namespace) (Wt : RowPh → IProp GF) (id0 : w64) (B : SrvRowsB GF) (KT : IProp GF)
    (KB : GName → backend.Data → backend.Data → IProp GF) (RowsP : RowPh → IProp GF)
    (hNk : (↑Nk : CoPset) ⊆ (letI := B.a.W; WalFs.walAuMask))
    (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) :
    wal.ValidSnapshotEntries.specFilesAt (GF := GF) (hG := hG) false (srvFw Nk Wt id0 B KT KB RowsP)
      (srvFwT Nk Wt id0 B KT KB RowsP)
      (fun dd => snapDirInvB (config.snapDirOf dd) γd img Rm) (snapSaved γd) := by
  intro _inj lg a id cid σ Hs qp dd beExist γA γB P bl be Q hnt hia hca hpf
  obtain ⟨rfl, hdir⟩ := hnt rfl
  simp only [↓reduceIte]
  iintro %Φ ⟨#Hpkg, Hzap, Hfw, HQ, Harea, #Hph, #Hbm⟩ HΦ
  iunfold srvFw at Hfw
  icases Hfw with ⟨%heq, Hh, #Hlent, #Hcap⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
  letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
  iunfold walFilesH at Hh
  icases Hh with ⟨Htok, Hcp⟩
  ihave Hau : iprop(notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      AU <{ ∃∃ o : Option WalDur, WalFs.walDirIsI B.a.dir B.iw o }> @ WalFs.walAuMask, ∅
      <{ WalFs.walDirIsI B.a.dir B.iw o, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
        ⌜∃ d : WalDur, o = some d ∧ walFilesFactsC id B.cid B.σ B.Hs d ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗
        WalFs.walNamed B.a.dir B.iw ∗ Q }>) $$ [HQ]
  · iintro Hnc
    iauintro
    unfold atomic_acc
    iunfold fwCap at Hcap
    ihave ⟨%b, Hw, Hback⟩ := Hcap $$ HQ
    iunfold srvFilesLent at Hlent
    imod Hlent $$ %WalFs.walAuMask %(⟨.files false, b⟩ : RowPh) %hNk Hw Hnc with ⟨Hnc, HT, HP, Hcl⟩
    ihave ⟨%d, Hd, #Hn, %hd, Hrb⟩ := srvRowsT_named id B KT KB b $$ HT
    iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
    iintro Hclose
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iexists (some d)
    iunfold WalFs.walDiskAtI at Hd
    iframe Hd
    isplit
    · iintro Hd
      imod Hclose with -
      ihave HT := Hrb $$ [Hd]
      · iunfold WalFs.walDiskAtI; iexact Hd
      imod Hcl $$ %(⟨.files false, b⟩ : RowPh) %(Std.IsPreorder.le_refl _) HT HP with Hw
      ihave HQ := Hback $$ Hw
      imodintro
      iframe Hnc HQ
    · iintro Hd
      imod Hclose with -
      ihave HT := Hrb $$ [Hd]
      · iunfold WalFs.walDiskAtI; iexact Hd
      imod Hcl $$ %(⟨.files false, b⟩ : RowPh) %(Std.IsPreorder.le_refl _) HT HP with Hw
      ihave HQ := Hback $$ Hw
      imodintro
      iframe Hnc HQ Hn
      ipureintro; exact ⟨d, rfl, hd⟩
  wp_apply (hT lg B.a id B.cid B.σ B.Hs qp dd γA γB P bl be γd img Rm B.iw (fun _ => Q) hdir hia hca hpf)
    $$ [Hzap Htok Hcp Hau Harea] as %sl %err ⟨Harea, Htok, Hcp, %o, HQ, Hr⟩
  · iframe; iframe #
  iapply HΦ
  iframe Harea HQ
  icases Hr with (%hne | ⟨%ps, %snaps, #Hsl, Hsn, %hsne, Hr⟩)
  · ileft
    isplitr
    · ipureintro; exact hne
    iunfold srvFw
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    iunfold walFilesH
    iframe Htok Hcp Hlent Hcap
  iright
  iexists ps, snaps
  iframe Hsl Hsn
  isplitr
  · ipureintro; exact hsne
  icases Hr with (%hb | ⟨%s, %hs, #Ht, Hs⟩)
  · ileft
    isplitr
    · ipureintro; exact hb
    iunfold srvFw
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    iunfold walFilesH
    iframe Htok Hcp Hlent Hcap
  · iright
    iexists s
    isplitr
    · ipureintro; exact ⟨trivial, hs.1, hs.2⟩
    iframe Hs
    iunfold srvFwT
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    iunfold walFilesH
    iframe Htok Hcp Hlent Ht

end spec

end EtcdGrove
end Perennial
