/-
**The lent `openWALFromSnapshot`/`bootstrapWALFromSnapshot`** (B4-R R18, 2026-12-06; `notes/etcd-crash-b4r-r4.md`,
"R18"; ledger 2026-12-06 "new lent forms `openWALFromSnapshot.wp_filesLent`, …"). Defs tier (the callee specs and
`bootstrap.walHandleStepK.law` hypotheses); not linked yet.

So far: the handle step on the lent rows (`walHandleStepLent`, `.files true → .handle`): open `srvFilesLent` at
`⟨.files true, b⟩`, the lens `srvWalRow_filesHandle`, the law, `srvHdl_shoot`, close at `⟨.handle, b⟩` (the persistent
rows read no WAL phase). The two lent forms (R18's statements) are next.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CrashCoreLaws

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- The WAL phase moves from the dropped files to the handle, the backend phase kept. -/
theorem rowPh_filesTrue_handle (b : BkPh) : (⟨.files true, b⟩ : RowPh) ≤ ⟨.handle, b⟩ :=
  ⟨by show (WalPh.files true).rank ≤ WalPh.handle.rank; simp [WalPh.rank], Std.IsPreorder.le_refl b⟩

/-- The restart's rows' persistent part does not read the WAL phase. -/
theorem srvRowsP_handle (dd : GoString) (B : SrvRowsB GF) (KP : IProp GF)
    (KB : GName → backend.Data → backend.Data → IProp GF) (b : BkPh) :
    iprop(▷ □ srvRowsP dd B KP KB ⟨.files true, b⟩) ⊢ iprop(▷ □ srvRowsP dd B KP KB ⟨.handle, b⟩) := by
  show iprop(▷ □ (srvWalRowP dd B ∗ srvBkRowP B KP KB b)) ⊢ iprop(▷ □ (srvWalRowP dd B ∗ srvBkRowP B KP KB b))
  iintro H
  iexact H

/-- **The handle step on the lent rows** (`.files true → .handle`, R13's (H2) applied): code holding the witness at
`⟨.files true, b⟩`, the generation's `notCrashed` and the open WAL `RecordSnapshotDrop` left (its handle parts, the synced
and length bounds at the dropped history's length, the area's pieces) takes the rows, reads the kept files and the
pending handle name (`srvWalRow_filesHandle`), makes the handle (`bootstrap.walHandleStepK.law`), shoots the name
(`srvHdl_shoot`) and puts the rows back at `⟨.handle, b⟩`: the witness there, the shot handle `h` with the tie, and
`wal.restartOkL` at it; the area's pieces back. -/
theorem walHandleStepLent (hStep : bootstrap.walHandleStepK.law (GF := GF) (hG := hG))
    [inj : go.BasicIntoValInj] (Nk : Namespace) (Wt : RowPh → IProp GF) (id : w64) (B : SrvRowsB GF)
    (KT KP : IProp GF) (KB : GName → backend.Data → backend.Data → IProp GF) (dd : GoString) (b : BkPh)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (w : Loc) (qp : Qp) (E : CoPset)
    (hE : (↑Nk : CoPset) ⊆ E) (hdir : B.a.dir = cfg.DedicatedWALDir') (hrf : walReadFacts B.σ) :
    srvFilesLent Nk Wt (srvRowsT id B KT KB) (srvRowsP dd B KP KB) ∗ Wt ⟨.files true, b⟩ ∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      (letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
       iprop(WalFs.walOpenWFI walSrvP walSrvMr w B.a.dir B.iw ∗ WalFs.walPurgeW w B.a.dir ∗
         WalFs.walSyncedLb B.a.dir B.iw (walRestartHist B.Hs).length ∗
         WalFs.walLenLb w B.a.dir B.iw (walRestartHist B.Hs).length ∗
         WalFs.walAreaOk walCodec walSrvMr B.a.R B.a.jr B.a.r ∗ Fs.osCallPerm (Fs.callKey B.a.R B.a.r) (1 : Qp).half ∗
         Fs.osPathS B.a.R B.a.r (DFrac.own qp) B.a.jr ∗ WalFs.walAreaRes B.a.jr)) ⊢
    |={E}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Wt ⟨.handle, b⟩ ∗
      (∃ h : WalH GF, srvHdlShot B.γhw h ∗ ⌜h.toWalA = B.a ∧ h.γ.inc = B.iw ∧ h.md = walMetaEnc id B.cid⌝ ∗
        wal.restartOkL cfg id B.cid w h B.σ B.Hs) ∗
      (letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
       iprop(Fs.osPathS B.a.R B.a.r (DFrac.own qp) B.a.jr ∗ WalFs.walAreaRes B.a.jr)) := by
  letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; letI := B.a.W
  iintro ⟨#Hlent, Hw, Hnc, Hwfi, Hpw, #Hsy, Hlen, #Hao, Hcp, Hpath, Hres⟩
  iunfold srvFilesLent at Hlent
  imod Hlent $$ %E %(⟨.files true, b⟩ : RowPh) %hE Hw Hnc with ⟨Hnc, HT, HP, Hcl⟩
  iunfold srvRowsT at HT
  icases HT with ⟨HWr, HB⟩
  ihave ⟨Hk, Hpend, Hback⟩ := srvWalRow_filesHandle id B $$ HWr
  imod hStep cfg B.a id B.cid B.iw w B.σ B.Hs qp (E \ ↑Nk) hdir hrf $$ [Hk Hwfi Hpw Hlen Hcp Hpath Hres]
    with ⟨%h, Hh, %hh, Hok, Hpath, Hres⟩
  · iframe Hk Hwfi Hpw Hlen Hcp Hpath Hres Hsy Hao
  imod srvHdl_shoot B.γhw h $$ Hpend with #Hsh
  ihave HWr := Hback $$ %h Hsh Hh Hsy %hh
  ihave HP := srvRowsP_handle dd B KP KB b $$ HP
  imod Hcl $$ %(⟨.handle, b⟩ : RowPh) %(rowPh_filesTrue_handle b) [HWr HB] HP with Hw
  · iunfold srvRowsT
    isplitl [HWr]
    · iexact HWr
    · iexact HB
  imodintro
  iframe Hnc Hw Hpath Hres
  iexists h
  iframe Hsh Hok
  ipureintro; exact hh

end spec

end EtcdGrove
end Perennial
