/-
(B4-R R13a, 2026-12-06, `notes/etcd-crash-b4r-r4.md`, R12's Task B) **`w.RecordSnapshotDrop()` over the lent rows**:
`openWALFromSnapshot`'s call after `Open` and `ReadAll` (`Code/…/etcdserver/chunk0.lean`, `:3384`), with the WAL's
durable state lent by `srvFilesLent` in place of owned. The client's update opens the lent rows inside the call's
commit step (with the token `WAL.RecordSnapshotDrop.spec` hands it), reads the WAL row at the files' phase before the
drop record, and closes the rows at the phase after it, with the history `d.H ++ walDropOps (walPendDrop Hs)`
(`walRowDrop`, R9's `walRowAt` with an updating lens; `walRowAt_auNc`'s pattern, closing at the higher phase). For
the restart's rows the lens is `srvRowsT_drop`: the WAL row from `.files false` to `.files true` (the facts at
`walRestartHist Hs`, check c2 `walFilesFactsC_restartHist`), the handle's pending name `srvHdlPending B.γhw`
untouched (the open's later step shoots it). Code's `pd` is `walPendDrop` of the history `ReadAll` read, which is
`walPendDrop Hs` at the row's `walSrvHist d.H = Hs` (`walPendDrop_srvHist`). Defs tier (the callee spec a
hypothesis); not linked yet.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__RecordSnapshotDrop
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__ReadAll

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- **Whether a read leaves a drop pending does not see the entries** (`walNeedsDrop` reads only the hard states and
the snapshot records). -/
theorem walNeedsDrop_map (f : EntryM → EntryM) (I : WalHist) :
    walNeedsDrop (I.map (walOpMapE f)) = walNeedsDrop I := by
  unfold walNeedsDrop walNeedsDropFrom
  rw [walLastHS_map]
  have hr : (I.map (walOpMapE f)).reverse = I.reverse.map (walOpMapE f) := by simp
  rw [List.drop_zero, List.drop_zero, hr, List.takeWhile_map, List.any_map]
  congr 1
  · congr 1
    funext o; cases o <;> rfl
  · funext o; cases o <;> rfl

/-- **The pending drop does not see the entries.** -/
theorem walPendDrop_map (f : EntryM → EntryM) (I : WalHist) :
    walPendDrop (I.map (walOpMapE f)) = walPendDrop I := by
  unfold walPendDrop
  rw [walNeedsDrop_map, walLastHS_map]

/-- **The pending drop of the server's read is the history's** (`walSrvHist` unwraps the entries only). -/
theorem walPendDrop_srvHist (H : List (WalOpG WalEnt)) :
    walPendDrop (walSrvHist H) = walPendDrop (H.map WalOpG.toM) :=
  walPendDrop_map _ _

/-- **The drop record of the server's read makes the restart history**, as the server reads it. -/
theorem walSrvHist_dropOps {H : List (WalOpG WalEnt)} {Hs : WalHist} (h : walSrvHist H = Hs) :
    walSrvHist (H ++ walDropOps (walPendDrop Hs)) = walRestartHist Hs := by
  subst h
  unfold walPendDrop walRestartHist
  split
  · simp [walSrvHist, walDropOps, WalOpG.toM, walOpMapE]
  · simp [walDropOps]

/-- **A drop record keeps the entries sized** (it has none). -/
theorem walEntsSized_dropOps {H : List (WalOpG WalEnt)} (h : walEntsSized H) (pd : Option HardStateM) :
    walEntsSized (H ++ walDropOps pd) := by
  intro hs es hm
  cases pd <;> exact h hs es (by simpa [walDropOps, WalOpG.toM] using hm)

end pure

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The rows of phase `o` hold the WAL** at the incarnation `iw`, sized, read by the server as `Hs`, and take it
back: unchanged at `o` (the update's abort), or with the drop record of `Hs`'s pending drop appended at `o'` (its
commit). `walRowAt` with an updating lens. -/
def walRowDrop {Ph : Type} (RowsT : Ph → IProp GF) (a : WalA GF) (iw : Nat) (Hs : WalHist) (o o' : Ph) : Prop :=
  RowsT o ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    iprop(∃ d : WalDur, WalFs.walDiskAtI a.dir iw d ∗ ⌜d.sized = true ∧ walSrvHist d.H = Hs⌝ ∗
      ((WalFs.walDiskAtI a.dir iw d -∗ RowsT o) ∧
       (WalFs.walDiskAtI a.dir iw { d with H := d.H ++ walDropOps (walPendDrop Hs) } -∗ RowsT o'))))

/-- **The restart's WAL row, `.files false` to `.files true`**: the kept files read out (their facts at `B.Hs`), and
put back with the drop record (their facts at `walRestartHist B.Hs`, `walFilesFactsC_restartHist`; named, synced to
`|B.Hs|` and unpurged as before); the crash token and the handle's pending name `srvHdlPending B.γhw` untouched. -/
theorem srvWalRowT_drop (id : w64) (B : SrvRowsB GF) :
    walRowDrop (srvWalRowT id B) B.a B.iw B.Hs (.files false) (.files true) := by
  letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
  unfold walRowDrop
  simp only [srvWalRowT, walFilesK]
  iintro ⟨⟨%d, Hd, Hn, Hsy, %hf⟩, Htok, Hp⟩
  obtain ⟨hfc, hcut, hpur⟩ := hf
  simp only [Bool.false_eq_true, ↓reduceIte] at hfc
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact ⟨hfc.2.2.2.2.2.2.1, hfc.1⟩
  isplit
  · iintro Hd
    iframe Htok Hp
    iexists d
    iframe Hd Hn Hsy
    ipureintro
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hfc, hcut, hpur⟩
  · iintro Hd
    iframe Htok Hp
    iexists { d with H := d.H ++ walDropOps (walPendDrop B.Hs) }
    iframe Hd Hn Hsy
    ipureintro
    simp only [↓reduceIte]
    exact ⟨walFilesFactsC_restartHist hfc (walSrvHist_dropOps hfc.1) rfl hfc.2.2.2.2.2.2.1
      (walEntsSized_dropOps hfc.2.2.2.2.2.2.2.1 _), hcut, hpur⟩

/-- **The restart's rows, `⟨.files false, b⟩` to `⟨.files true, b⟩`** (`srvWalRowT_drop`; the backend row
untouched). -/
theorem srvRowsT_drop (id : w64) (B : SrvRowsB GF) (KT : IProp GF)
    (KB : GName → backend.Data → backend.Data → IProp GF) (b : BkPh) :
    walRowDrop (srvRowsT id B KT KB) B.a B.iw B.Hs ⟨.files false, b⟩ ⟨.files true, b⟩ := by
  have h := srvWalRowT_drop id B
  letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
  unfold walRowDrop at h ⊢
  unfold srvRowsT
  iintro ⟨Hw, Hb⟩
  ihave ⟨%d, Hd, %hd, Hback⟩ := h $$ Hw
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact hd
  isplit
  · iintro Hd
    icases Hback with ⟨Hback, -⟩
    ihave Hw := Hback $$ Hd
    isplitl [Hw]
    · iexact Hw
    · iexact Hb
  · iintro Hd
    icases Hback with ⟨-, Hback⟩
    ihave Hw := Hback $$ Hd
    isplitl [Hw]
    · iexact Hw
    · iexact Hb

/-- The restart's rows' persistent part does not read the WAL phase. -/
theorem srvRowsP_drop (dd : GoString) (B : SrvRowsB GF) (KP : IProp GF)
    (KB : GName → backend.Data → backend.Data → IProp GF) (b : BkPh) :
    iprop(▷ □ srvRowsP dd B KP KB ⟨.files false, b⟩) ⊢ iprop(▷ □ srvRowsP dd B KP KB ⟨.files true, b⟩) := by
  show iprop(▷ □ (srvWalRowP dd B ∗ srvBkRowP B KP KB b)) ⊢ iprop(▷ □ (srvWalRowP dd B ∗ srvBkRowP B KP KB b))
  iintro H
  iexact H

/-- **The crash-aware update the lent rows give for the drop record**, from a phase `o` whose rows hold the WAL to
a phase `o' ≥ o` (`walRowDrop`; the persistent part carried, `hP`): built given the generation's token, it opens the
rows (`srvFilesLent`), reads the WAL row, and closes the rows unchanged at `o` (abort) or with the drop record at
`o'` (commit). Its commit says the history read is `Hs` and gives the witness at `o'`. The update
`WAL.RecordSnapshotDrop.spec` takes, at `pd = walPendDrop Hs` and `sized = true`. -/
theorem walRowDrop_auNc {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (a : WalA GF) (iw : Nat) (Hs : WalHist) (o o' : Ph) (hoo : o ≤ o') (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask)
    (hrow : walRowDrop RowsT a iw Hs o o') (hP : iprop(▷ □ RowsP o) ⊢ iprop(▷ □ RowsP o')) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    srvFilesLent Nk Wt RowsT RowsP ⊢ Wt o -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI a.dir iw d ∗ ⌜d.sized = true⌝ }> @ WalFs.walAuMask, ∅
        <{ WalFs.walDiskAtI a.dir iw { d with H := d.H ++ walDropOps (walPendDrop Hs) },
          COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ (⌜walSrvHist d.H = Hs⌝ ∗ Wt o') }>) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walRowDrop at hrow
  iintro #Hlent Hw Hnc
  iunfold srvFilesLent at Hlent
  iauintro
  unfold atomic_acc
  imod Hlent $$ %WalFs.walAuMask %o %hNk Hw Hnc with ⟨Hnc, HT, HP, Hcl⟩
  ihave ⟨%d, Hd, %hd, Hback⟩ := hrow $$ HT
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists d
  isplitl [Hd]
  · iframe Hd
    ipureintro; exact hd.1
  isplit
  · iintro ⟨Hd, -⟩
    imod Hclose with -
    icases Hback with ⟨Hback, -⟩
    ihave HT := Hback $$ Hd
    imod Hcl $$ %o %(Std.IsPreorder.le_refl o) HT HP with Hw
    imodintro
    iframe Hnc Hw
  · iintro Hd
    imod Hclose with -
    icases Hback with ⟨-, Hback⟩
    ihave HT := Hback $$ Hd
    ihave HP := hP $$ HP
    imod Hcl $$ %o' %hoo HT HP with Hw
    imodintro
    iframe Hnc Hw
    ipureintro; exact hd.2

/-- **`w.RecordSnapshotDrop()` on the lent rows** (the lent form of `WAL.RecordSnapshotDrop.spec`, beside it): the
handle `ReadAll` left with the pending drop `pd`, which is `walPendDrop Hs` of the history `Hs` the rows hold
(`walPendDrop_srvHist`), and the witness at a phase `o` whose rows hold the WAL (`walRowDrop` to `o'`). The update
commits in both outcomes, so the witness comes back at `o'` in both. *Success*: the handle with no drop pending, and
the history `d` the drop was appended to (read by the server as `Hs`) with, for a drop written, the synced and
length bounds at `|d.H| + 1`. *Error*: one a program can read, nothing more (the handle lost, as the plain spec's). -/
theorem wal.WAL.RecordSnapshotDrop.wp_filesLent
    (hRd : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.WAL.RecordSnapshotDrop.spec (GF := GF) walSrvP walSrvMr)
    [go.BasicIntoValInj] {Ph : Type} [LE Ph] [Std.IsPreorder Ph] (Nk : Namespace) (Wt RowsT RowsP : Ph → IProp GF)
    (a : WalA GF) (iw : Nat) (Hs : WalHist) (w : Loc) (pd : Option HardStateM) (o o' : Ph)
    (hpd : pd = walPendDrop Hs) (hoo : o ≤ o') (hNk : (↑Nk : CoPset) ⊆ WalFs.walAuMask)
    (hrow : walRowDrop RowsT a iw Hs o o') (hP : iprop(▷ □ RowsP o) ⊢ iprop(▷ □ RowsP o')) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    {{ WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.walOpenWFD walSrvP walSrvMr w a.dir iw pd ∗
        Wt o ∗ srvFilesLent Nk Wt RowsT RowsP }}
      (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!!
        go!"RecordSnapshotDrop")) (Val #()))
    {{ (err : GoInterface), RET #err; Wt o' ∗
        ((⌜err = GoInterface.nil⌝ ∗ WalFs.walOpenWFI walSrvP walSrvMr w a.dir iw ∗
            ∃ d : WalDur, ⌜walSrvHist d.H = Hs⌝ ∗
              (match pd with
               | some _ => WalFs.walSyncedLb a.dir iw (d.H.length + 1) ∗ WalFs.walLenLb w a.dir iw (d.H.length + 1)
               | none => True)) ∨
          (⌜err ≠ GoInterface.nil⌝ ∗ errReadable err)) }}) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  subst hpd
  iintro %Φ ⟨#Hao, Hwfd, Hw, #Hlent⟩ HΦ
  ihave Hau := walRowDrop_auNc Nk Wt RowsT RowsP a iw Hs o o' hoo hNk hrow hP $$ Hlent Hw
  wp_apply (hRd a.R a.jr a.r w a.dir iw (walPendDrop Hs) true
      (fun d => iprop(⌜walSrvHist d.H = Hs⌝ ∗ Wt o'))) $$ [Hwfd Hau] as %err Hdr
  · iframe; iframe #
  iapply HΦ
  icases Hdr with (⟨%he, Hwfi, %d, ⟨%hd, Hw⟩, Hlb⟩ | ⟨%hne, #Hrde, %d, ⟨-, Hw⟩⟩)
  · iframe Hw
    ileft
    iframe Hwfi
    isplitr
    · ipureintro; exact he
    iexists d
    iframe Hlb
    ipureintro; exact hd
  · iframe Hw
    iright
    iframe Hrde
    ipureintro; exact hne

end spec

end EtcdGrove
end Perennial
