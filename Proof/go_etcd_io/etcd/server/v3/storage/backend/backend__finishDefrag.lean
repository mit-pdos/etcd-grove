/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__finishDefrag.lean` (#92 landing 2a, plain mode):
bbolt's `Close` of the live database (holder `caller`, all of bbolt's state at `Dc`), the temporary database's
`Sync` and `Close` (its file holds `Dc`), `os.Rename` of the temporary file onto `dbp` (the path claim lent at a
fresh ghost name for its `inoCur` share: the backend's two halves stay with the proof and move to the renamed file),
`syncParentDir`, bbolt's `Open` of `dbp` at the backend's namespace and level, the swap's advance
(`swap_advance`: the new generation, the commit invariant back to its open case), `b.db`'s store, the two
`unsafeBegin`s and `readTx.reset()`, the sizes (`backend.begin`'s), the histogram and the log. The file system's
errors are refuted by `FsNoErrAll`; the directory sync's error ends in `lg.Fatal`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__finishDefrag
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__unsafeBegin
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__reset
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.syncParentDir
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Size
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__SizeInUse
public import Spec.go_etcd_io.bbolt.DB__Close
public import Spec.go_etcd_io.bbolt.DB__Sync
public import Spec.go_etcd_io.bbolt.Open
public import Spec.go_etcd_io.bbolt.Tx__Size
public import Spec.go_etcd_io.bbolt.Tx__DB
public import Spec.go_etcd_io.bbolt.DB__Stats
public import Spec.go_etcd_io.bbolt.DB__Info
public import Spec.os.Rename
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Fatal
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Duration
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.String
public import Spec.github_com.dustin.go_humanize.Bytes
public import Spec.time.Duration__Seconds_ptr
public import Perennial.Spec.time.Since
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBatch
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BeginCtx

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs go_etcd_io.etcd.server.v3.storage.backend backend go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [go_etcd_io.bbolt.Assumptions] [go_uber_org.zap.Assumptions] [_root_.Perennial.time.Assumptions]
variable [github_com.dustin.go_humanize.Assumptions]

/-! ### The backend's vocabulary at the instances -/

section inst
variable [S : ExtSemantics fsExt] [ok : FsSemOk] [has : HasExt fsExt] [ne : FsNoErrAll]

private theorem fd_genAt_isBolt (γv : VDB) (k : Nat) (gd : Gen) :
    genAt (GF := GF) γv k gd ⊢ bbolt.isBolt gd.db gd.names := by
  unfold genAt
  rw [onFs_eq]
  iintro ⟨-, -, H⟩
  iexact H

private theorem fd_bPathQ_split (γv : VDB) (p : GoString) (J : Ino) :
    bPathQ (GF := GF) γv p 1 J ⊢ ∃ i : Ino, inoCur γv (1 : Qp).half i ∗ nameAtFQJ p 1 i J := by
  unfold bPathQ
  rw [onFs_eq]

private theorem fd_bPathQ_mk (γv : VDB) (p : GoString) (i J : Ino) :
    inoCur (GF := GF) γv (1 : Qp).half i ∗ nameAtFQJ p 1 i J ⊢ bPathQ γv p 1 J := by
  unfold bPathQ
  rw [onFs_eq]
  iintro ⟨H1, H2⟩
  iexists i
  iframe H1 H2

private theorem fd_fileAtQ (p : GoString) (i : Ino) (D : Data) :
    nameAtFQ (GF := GF) p 1 i ∗ bbolt.fileHoldsM i D ⊢ fileAtQ p 1 (fun i => onFs (bbolt.fileHoldsM i D)) := by
  unfold fileAtQ
  simp only [onFs_eq]
  iintro ⟨H1, H2⟩
  iexists i
  iframe H1 H2

private theorem fd_onFs_fh (i : Ino) (D : Data) :
    onFs (GF := GF) (bbolt.fileHoldsM i D) ⊢ bbolt.fileHoldsM i D := by
  rw [onFs_eq]

private theorem fd_fileAtI (p : GoString) (i J : Ino) (D : Data) :
    fileAtI (GF := GF) p 1 i J (fun i => onFs (bbolt.fileHoldsM i D)) ⊢ nameAtFQJ p 1 i J ∗ bbolt.fileHoldsM i D := by
  unfold fileAtI
  rw [onFs_eq]
  iintro ⟨H1, H2⟩
  iframe H1
  iapply fd_onFs_fh i D
  iexact H2

private theorem fd_renamed (src dst : GoString) :
    renamed (GF := GF) src dst ⊢ ∃ n : Nat, osLogLb n := by
  unfold renamed
  rw [onFs_eq]
  iintro ⟨%x, -, Hlb⟩
  iexists (x + 1)
  iexact Hlb

private theorem fd_dbRestS (γv : VDB) (gd : Gen) :
    dbRestS (GF := GF) γv gd ⊢ ∃ i : Ino, inoCur γv (1 : Qp).half.half i ∗ bbolt.boltIno gd.names i ∗
      bbolt.boltCloserQ gd.names (1 : Qp).half ∗ ⌜gd.names.lvl = 0⌝ ∗ genHist γv := by
  unfold dbRestS
  iintro H
  iexact H

private theorem fd_wrTok (nm : DBNames) :
    bbolt.boltWr (GF := GF) nm 1 false ⊢ wrTok nm := by
  unfold wrTok
  rw [onFs_eq]

/-- (#92 landing 2b-1) **The current file moved whole**: the path claim's half, `dbRestS`'s quarter and the plain
mode's invariant's quarter (`inoInvP`), set to the renamed file `i`. -/
private theorem fd_inoCur_upd3 (γv : VDB) (i a1 a2 : Ino) :
    inoInvP (GF := GF) γv ∗ inoCur γv (1 : Qp).half a1 ∗ inoCur γv (1 : Qp).half.half a2 ⊢
      |={⊤}=> inoCur γv (1 : Qp).half i ∗ inoCur γv (1 : Qp).half.half i := by
  unfold inoInvP
  iintro ⟨#Hinv, H1, H2⟩
  iinv Hinv with Hb Hclose
  icases Hb with >Hb
  icases Hb with ⟨%a3, H3⟩
  unfold inoCur
  icombine H2 H3 gives %h23
  obtain ⟨-, rfl⟩ := h23
  ihave H23 := (ghostVar_split_half γv.ino (1 : Qp).half a2).2 $$ [H2 H3]
  · iframe H2 H3
  imod ghostVar_update_halves (GF := GF) i γv.ino a1 a2 $$ H1 H23 with ⟨H1, H23⟩
  icases (ghostVar_split_half γv.ino (1 : Qp).half i).1 $$ H23 with ⟨H2, H3⟩
  imod Hclose $$ [H3] with -
  · inext; iexists i; iexact H3
  imodintro
  iframe H1 H2

private theorem fd_inoCur_of (γv : VDB) (γi : GName) (q : Qp) (i : Ino) :
    ghostVar (GF := GF) γi q i ⊢ inoCur { γv with ino := γi } q i := by
  unfold inoCur
  exact .rfl

end inst

open Fs in
/-- **The claim after `Open`'s create names the file it opened** (`newBackend.lean`'s, private there). -/
private theorem fd_crOut_file [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [os.Assumptions] (j : Ino)
    (b : GoString) (h : NamesH) (dq : DFrac) (oc : Option (Nat × Nat × Ino)) (i : Ino) (hi : crIno b h oc i) :
    crOut (GF := GF) j (.only [b]) b h dq oc ⊢ ∃ h' : NamesH, osNames j (.only [b]) dq h' ∗
      ⌜h'.cur !! b = some (.file i)⌝ := by
  rcases oc with _ | ⟨x, s, i0⟩
  · simp only [crOut]
    iintro H
    iexists h
    iframe H
    ipureintro; exact hi
  · simp only [crOut]
    iintro ⟨-, -, H⟩
    iexists _
    iframe H
    ipureintro
    simp only [crIno] at hi
    subst hi
    simp only [NamesH.log]
    exact GMap.lookup_insert _ _ _

/-! ### bbolt's transaction specs in the backend's vocabulary (`backend__begin.lean`'s glue) -/

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
private theorem fd_TxSize (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
    bbolt.Tx.Size.spec (GF := GF) (hG := hG)) :
  ∀ (tx : Loc) (γ : DBNames) (q : Qp) (T : bbolt.TxView),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ txLive tx γ q T }}
    (App (Val (tx @!! go.GoType.PointerType go_etcd_io.bbolt.Tx.ty @!! go!"Size")) (Val #()))
  {{ (n : w64), RET #n; txLive tx γ q T }} := by
  intro tx γ q T
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.txLive, onFs_none hfs]
    iintro %Φ ⟨-, H⟩ HΦ
    iexfalso; iexact H
  · simp only [backend.txLive, onFs_some hfs]
    iintro %Φ ⟨-, Hl⟩ HΦ
    wp_apply (h tx γ q T) $$ [$Hl] as %n ⟨Hl, -⟩
    iapply HΦ; iframe

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
private theorem fd_TxDB (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
    bbolt.Tx.DB.spec (GF := GF) (hG := hG)) :
  ∀ (tx db : Loc) (γ : DBNames) (q : Qp) (T : bbolt.TxView),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ txLive tx γ q T ∗ backend.txDB tx γ db }}
    (App (Val (tx @!! go.GoType.PointerType go_etcd_io.bbolt.Tx.ty @!! go!"DB")) (Val #()))
  {{ RET #db; txLive tx γ q T }} := by
  intro tx db γ q T
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.txLive, backend.txDB, onFs_none hfs]
    iintro %Φ ⟨-, ⟨H, -⟩⟩ HΦ
    iexfalso; iexact H
  · simp only [backend.txLive, backend.txDB, onFs_some hfs]
    iintro %Φ ⟨-, Hl, #Hd⟩ HΦ
    wp_apply (h tx db γ q T) $$ [$Hl $Hd] as Hl
    iapply HΦ; iframe

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
private theorem fd_DBStats (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
    bbolt.DB.Stats.spec (GF := GF) (hG := hG)) :
  ∀ (db tx : Loc) (γ : DBNames) (T : bbolt.TxView),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ isDB db γ ∗ txLive tx γ 1 T }}
    (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Stats")) (Val #()))
  {{ (s : Stats), RET #s; txLive tx γ 1 T }} := by
  intro db tx γ T
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.isDB, backend.txLive, onFs_none hfs]
    iintro %Φ ⟨-, ⟨H, -⟩⟩ HΦ
    iexfalso; iexact H
  · simp only [backend.isDB, backend.txLive, onFs_some hfs]
    iintro %Φ ⟨-, #Hb, Hl⟩ HΦ
    have h' := h db γ (some (tx, T))
    simp only [bbolt.statSlot.eq_2] at h'
    wp_apply h' $$ [$Hb $Hl] as %s Hl
    iapply HΦ; iexact Hl

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
private theorem fd_DBInfo (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
    bbolt.DB.Info.spec (GF := GF) (hG := hG)) :
  ∀ (db tx : Loc) (γ : DBNames) (q : Qp) (T : bbolt.TxView),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ isDB db γ ∗ backend.txDB tx γ db ∗ txLive tx γ q T }}
    (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Info")) (Val #()))
  {{ (i : Loc), RET #i; (∃ v : Info, i ↦ v) ∗ txLive tx γ q T }} := by
  intro db tx γ q T
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.isDB, backend.txLive, backend.txDB, onFs_none hfs]
    iintro %Φ ⟨-, ⟨H, -⟩⟩ HΦ
    iexfalso; iexact H
  · simp only [backend.isDB, backend.txLive, backend.txDB, onFs_some hfs]
    iintro %Φ ⟨-, #Hb, #Hd, Hl⟩ HΦ
    wp_apply (h db tx γ q T) $$ [$Hb $Hd $Hl] as %i ⟨Hl, %v, Hi⟩
    iapply HΦ; iframe Hl; iexists v; iexact Hi

/-- `b.finishDefrag(...)`: see the file header. -/
theorem backend.backend.finishDefrag.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [os.Assumptions]
    (hClose : bbolt.DB.Close.spec (GF := GF) (hG := hG))
    (hSync : bbolt.DB.Sync.spec (GF := GF) (hG := hG))
    (hRename : EtcdGrove.os.Rename.spec (GF := GF) (hG := hG))
    (hSPD : backend.syncParentDir.spec (GF := GF) (hG := hG))
    (hOpen : bbolt.Open.spec (GF := GF) (hG := hG))
    (hUB : backend.backend.unsafeBegin.spec (GF := GF) (hG := hG))
    (hReset : backend.readTx.reset.spec (GF := GF) (hG := hG))
    (hSize : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], bbolt.Tx.Size.spec (GF := GF) (hG := hG))
    (hDB : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], bbolt.Tx.DB.spec (GF := GF) (hG := hG))
    (hStats : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], bbolt.DB.Stats.spec (GF := GF) (hG := hG))
    (hInfo : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], bbolt.DB.Info.spec (GF := GF) (hG := hG))
    (hBSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hBSizeInUse : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hSince : _root_.Perennial.time.Since.spec (GF := GF) (hG := hG))
    (hSeconds : time.Duration.Seconds_ptr.spec (GF := GF) (hG := hG))
    (hZErr : zap.Error.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (hLInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hString : zap.String.spec (GF := GF) (hG := hG))
    (hInt64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hDuration : zap.Duration.spec (GF := GF) (hG := hG))
    (hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG)) :
    backend.backend.finishDefrag.spec (GF := GF) (hG := hG) := by
  replace hSize := fd_TxSize hSize
  replace hDB := fd_TxDB hDB
  replace hStats := fd_DBStats hStats
  replace hInfo := fd_DBInfo hInfo
  intro S ok has ne hT hR γ P W Pk Pr b t rt bo tmpdb tx0 dqo o gd Dc J it γt νt st tdbp dbp now size1 sizeInUse1
    R cm wg Q qn ql hok hpar hsd hdgp
  wp_start as ⟨#Hb, #Hcmt, #HinoI, #Ht, #Hrt, #Hbo, Hopts, #Hlog, #Hga, Hopn, Hc1, Hc2, Hsw, Hst, Hrest, Hlt, Hclo, Hdb1, Hdb2,
    Hpath, #Htdb, #Htino, Htcl, Htwr, HtSt, Htn, Htxf, HRB, Hcm, Hrtx, Hwg, Htok, Hres⟩
  obtain ⟨Sio, hino, hpS, hs1, hs2⟩ := ne.ok
  have hfne : FsNoErr := fsNoErr_of Sio hino hpS
  ihave #Hbc := isBackend_beginCtx γ P W Pk b Pr $$ Hb
  ihave #Hbc' := Hbc
  iunfold beginCtx at Hbc'
  icases Hbc' with ⟨%lg, #Hlg, #Hlgok, #Hmi⟩
  icases isBackend_cmtInvE γ P W Pk b Pr $$ Hb with ⟨-, %path0, %hns0⟩
  ihave #Hbbolt : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt $$ []
  · iPkgInit
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hatpkg : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  imod machineClockLb_min with #Hmclk
  icases genAt_facts γ.db gd.k gd $$ Hga with %hgf
  icases genAt_path γ.db gd.k gd $$ Hga with %hgp
  ihave #Hisb := fd_genAt_isBolt γ.db gd.k gd $$ Hga
  icases fd_dbRestS γ.db gd $$ Hrest with ⟨%i0, Hino0, #Hbino0, Hcl0, %hl0, Hhist⟩
  -- (gap 6) the closer whole: the batch lock's half and the lent half
  ihave Hcl0 := (bbolt.boltCloser_halves gd.names).2 $$ [$Hcl0 $Hclo]
  -- the path claim: `dbp = d/b`, its directory `J`
  icases fd_bPathQ_split γ.db dbp J $$ Hpath with ⟨%ip, Hinop, Hnp⟩
  iunfold nameAtFQJ at Hnp
  icases Hnp with ⟨%Rr, %d, %bnm, %dq, %qc, %hh, %hp, #Hosinv, #Hsh, Hpp, Hcp, Hnm⟩
  obtain ⟨hdbp, hbnm, hip, hfit⟩ := hp
  try wp_auto
  -- (3) `b.db.Close()`, bbolt's holder `caller`: all of its state
  have hC := hClose (bbolt.CloseHold.caller false) gd.db gd.names i0 Dc
  simp only [bbolt.closeTok, bbolt.closeHold, bbolt.closeGot, bbolt.closeErr, Bool.false_eq_true, ↓reduceIte] at hC
  wp_apply hC $$ [$Hisb $Hbino0 $Hcl0 Hst] as %err ⟨-, Hcres⟩
  · iframe Hst
  icases Hcres with (⟨%He, -⟩ | %Hbad)
  rotate_left
  · exact absurd hfne Hbad
  subst He
  try wp_auto
  -- (4) `tmpdb.Sync()`, `tmpdb.Close()`: its file `it` holds `Dc`
  wp_apply (hSync tmpdb γt st) $$ [$Htdb $Htcl $Htwr] as %err ⟨Htcl, Hsres⟩
  icases Hsres with (⟨%He, -⟩ | ⟨%Hbad, -⟩)
  rotate_left
  · exact absurd hfne Hbad.2
  subst He
  try wp_auto
  have hC2 := hClose (bbolt.CloseHold.caller false) tmpdb γt it Dc
  simp only [bbolt.closeTok, bbolt.closeHold, bbolt.closeGot, bbolt.closeErr, Bool.false_eq_true, ↓reduceIte] at hC2
  ihave HtSt := (bbolt.boltState_eq_V γt 1 Dc).2 $$ [HtSt]
  · iexists νt; iexact HtSt
  wp_apply hC2 $$ [$Htdb $Htino $Htcl HtSt] as %err ⟨-, Htres⟩
  · iframe HtSt
  icases Htres with (⟨%He, Hfh⟩ | %Hbad)
  rotate_left
  · exact absurd hfne Hbad
  subst He
  try wp_auto
  -- (5) `os.Rename(tdbp, dbp)`: the path claim lent at a fresh `inoCur` (the backend's halves stay here)
  imod ghostVar_alloc (GF := GF) ip with ⟨%γi, Hgi⟩
  icases (ghostVar_split_half (GF := GF) γi 1 ip).1 $$ Hgi with ⟨Hgi, -⟩
  ihave Hfa := fd_fileAtQ tdbp it Dc $$ [$Htn $Hfh]
  ihave Hbp := fd_bPathQ_mk { γ.db with ino := γi } dbp ip J $$ [Hgi Hpp Hcp Hnm]
  · isplitl [Hgi]
    · iapply fd_inoCur_of γ.db γi _ ip $$ Hgi
    iunfold nameAtFQJ
    iexists Rr, d, bnm, dq, qc, hh
    iframe Hosinv Hsh Hpp Hcp Hnm
    ipureintro; exact ⟨hdbp, hbnm, hip, hfit⟩
  ihave Hrs := renStep_plain (GF := GF) tdbp dbp { γ.db with ino := γi } J (fun i => onFs (bbolt.fileHoldsM i Dc))
  wp_apply (hRename tdbp dbp (fun i => onFs (bbolt.fileHoldsM i Dc)) { γ.db with ino := γi } 1 1 none none J
    (fun i => onFs (bbolt.fileHoldsM i Dc)) hpar hsd rfl rfl) $$ [$Hfa $Hbp $Hrs] as %err ⟨%He, %is, Hfi, Hfree, Hren⟩
  subst He
  icases fd_renamed tdbp dbp $$ Hren with ⟨%nlb, #Hlb⟩
  icases fd_fileAtI dbp is J Dc $$ Hfi with ⟨Hnp, Hfh⟩
  iunfold nameAtFQJ at Hnp
  icases Hnp with ⟨%Rr', %d', %bnm', %dq', %qc', %hh', %hp', #Hosinv', #Hsh', Hpp, Hcp, Hnm⟩
  obtain ⟨hdbp', hbnm', hip', hfit'⟩ := hp'
  subst hdbp'
  try wp_auto
  -- (5') `syncParentDir(dbp)`: an error is `lg.Fatal`
  wp_apply (hSPD d' bnm' Rr' J dq' qc' nlb hbnm') $$ [$Hosinv' $Hsh' $Hpp $Hcp $Hlb] as %err ⟨-, Hpp, Hcp, -⟩
  rcases err with ei | _
  · wp_auto
    wp_apply hZErr as %f -
    wp_apply wp_slice_literal
    try (isplitr; (ipureintro; rfl))
    try iintro %_ ⟨_, -⟩
    try wp_auto
    wp_apply hFatal lg $$ [] as %v Hf
    · iexact Hlgok
    iexfalso
    iexact Hf
  try wp_auto
  -- (6) `bolt.Open(dbp, 0o600, b.bopts)` at the backend's namespace and level: the file holds `Dc`
  have hO := hOpen (bbolt.OpenHold.caller false) γ.db.ns γ.db.lvl Rr' d' bnm' dq' J qc' hh' (W32 384) bo dqo o Dc
    hbnm' (by decide) trivial
  dsimp only [bbolt.openHold, bbolt.openOpts, bbolt.openOut, bbolt.openGot, bbolt.openFits] at hO
  ihave Hnh : (bbolt.nameHolds hh' bnm' Dc ∨ ⌜∃ J', hh'.cur !! bnm' = some (.dir J')⌝ ∨
      ⌜¬ PathFits (child d' bnm')⌝) $$ [Hfh]
  · ileft
    unfold bbolt.nameHolds
    ileft
    iexists is
    iframe Hfh
    ipureintro; exact hip'
  ihave Hopts := bbolt.optsAtNoErr_S bo dqo o $$ Hopts
  wp_apply hO $$ [$Hbbolt $Hosinv' $Hsh' $Hpp $Hcp $Hnm $Hnh $Hopts $Hlog] as %db' %err
      ⟨Hopts, Hpp, Hcp, %oc, Hcr, Hores⟩
  · iframe %hok
    ipureintro; rw [hns0]; exact dbNs_osN _
  ihave Hopts := bbolt.optsAtNoErrS_drop bo dqo o false $$ Hopts
  icases Hores with (⟨%He, %γn, %inew, %hnc, #Hdb', #Hinon, ⟨Hnst, Hncl, Hnwr, -⟩⟩ | %Hbad)
  rotate_left
  · exact (Hbad.2 (fun J' hJ => by rw [hip'] at hJ; cases hJ)).elim (absurd hfne) (absurd hfit')
  subst He
  obtain ⟨hnns, hnl, hci, -, hnpth⟩ := hnc
  icases fd_crOut_file J bnm' hh' (DFrac.own 1) oc inew hci $$ Hcr with ⟨%hh'', Hnm, %hh''i⟩
  -- the path claim on `dbp`, naming the reopened file `inew`; the current file's two halves moved to it
  imod fd_inoCur_upd3 γ.db inew ip i0 $$ [$HinoI $Hinop $Hino0] with ⟨Hino2, Hino1⟩
  ihave Hpath := fd_bPathQ_mk γ.db (child d' bnm') inew J $$ [Hino2 Hpp Hcp Hnm]
  · iframe Hino2
    iunfold nameAtFQJ
    iexists Rr', d', bnm', dq', qc', hh''
    iframe Hosinv' Hsh' Hpp Hcp Hnm
    ipureintro; exact ⟨rfl, hbnm', hh''i, hfit'⟩
  -- (7) the swap's advance: the new generation, the commit invariant open again
  have hl0' : γn.lvl = 0 := by rw [hnl, ← hgf.2.2]; exact hl0
  have hnp : γn.ns = dbNs γn.path := by
    rw [hnpth, hdgp, hnns, ← hgf.2.1]; exact hgp
  icases (bbolt.boltCloser_halves γn).1 $$ Hncl with ⟨Hncl, Hncl2⟩
  imod swap_advance γ P W Pk qn db' γn inew Dc hnns hnl hl0' hnp $$ [$Hcmt $Hopn $Hc1 $Hc2 $Hsw $Hhist $Hdb' $Hnst
    Hino1 $Hinon $Hncl] with ⟨%gd', %hgd', #Hga', Hopn, Hown, Hgq⟩
  · iexact Hino1
  obtain ⟨hgd1, hgd2⟩ := hgd'
  -- `b.db`, whole, for the store
  ihave Hdbw : bF go!"db" b ↦{DFrac.own (bmQ 1 + (1 : Qp).half.half)} gd.db $$ [Hdb1 Hdb2]
  · iapply (typedPointsto_frac_add _ gd.db (bmQ 1) (1 : Qp).half.half).2
    iframe Hdb1 Hdb2
  rw [bmQ_one_quarter]
  try wp_auto
  -- (8) the new transactions
  ihave Hwt := fd_wrTok γn $$ Hnwr
  wp_apply (hUB γ.db γn b db' 1 Dc true) $$ [$Hdbw $Hown Hwt] as %txw ⟨Hdbw, Hown, #Hisdb', #Htxdbw, Hwtx⟩
  · iframe #
    simp only [↓reduceIte]
    iexact Hwt
  try wp_auto
  wp_apply (hReset rt R cm Loc.null wg) $$ [$HRB $Hcm $Hrtx $Hwg] as %cm' %wg' ⟨HRB, Hcm, Hcmm, Hrtx, Hwg, Hwgz⟩
  try wp_auto
  wp_apply (hUB γ.db γn b db' 1 Dc false) $$ [$Hdbw $Hown Htok] as %txr ⟨Hdbw, Hown, -, #Htxdbr, Hrd⟩
  · iframe #
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Htok
  ihave Hrd2 : iprop(txLive txr γn 1 (bbolt.TxView.ro Dc) ∗ rdRest γn) $$ [Hrd]
  · iexact Hrd
  icases Hrd2 with ⟨Hrd, Hrs⟩
  try wp_auto
  -- the sizes
  wp_apply (hSize txr γn 1 (bbolt.TxView.ro Dc)) $$ [$Hrd] as %sz Hrd
  wp_apply (hDB txr db' γn 1 (bbolt.TxView.ro Dc)) $$ [$Hrd $Htxdbr] as Hrd
  try wp_auto
  wp_apply (wp_metricStore b go!"size" sz (by simp)) $$ [$Hmi]
  wp_apply (hStats db' txr γn (bbolt.TxView.ro Dc)) $$ [$Hisdb' $Hrd] as %stats Hrd
  wp_apply (hInfo db' txr γn 1 (bbolt.TxView.ro Dc)) $$ [$Hisdb' $Htxdbr $Hrd] as %iv ⟨⟨%ivv, Hiv⟩, Hrd⟩
  iStructNamed Hiv
  try wp_auto
  wp_apply (wp_metricStore b go!"sizeInUse" _ (by simp)) $$ [$Hmi]
  -- the histogram, the log
  wp_apply (hSince _) $$ [$Hmclk] as %dur -
  try wp_auto
  wp_apply (hSeconds _ dur) $$ [$took] as %secs ⟨took, -⟩
  -- (2a-bis B4) `defragSec`: a package fact
  ihave Hi : (backendInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, -, ⟨%hd, #Hdg, #Hds⟩, -⟩
  unfold histSpec
  try wp_auto
  wp_apply Hds
  try wp_auto
  wp_apply (hBSize b) $$ [$Hmi] as %sz2 -
  wp_apply (hBSizeInUse γ P W Pk Pr b) $$ [$Hb] as %su2 -
  try wp_auto
  wp_apply hString as %f0 -
  try wp_auto
  wp_apply hInt64 as %f1 -
  try wp_auto
  wp_apply hInt64 as %f2 -
  try wp_auto
  wp_apply hBytes as %s3 -
  try wp_auto
  wp_apply hString as %f3 -
  try wp_auto
  wp_apply hInt64 as %f4 -
  try wp_auto
  wp_apply hInt64 as %f5 -
  try wp_auto
  wp_apply hBytes as %s6 -
  try wp_auto
  wp_apply hString as %f6 -
  try wp_auto
  wp_apply hDuration as %f7 -
  try wp_auto
  wp_apply wp_slice_literal
  try (isplitr; (ipureintro; rfl))
  try iintro %_ ⟨_, -⟩
  try wp_auto
  iapply wp_fupd
  wp_apply hLInfo lg $$ []
  · iexact Hlgok
  -- the resume
  imod Hres $$ %db' %γn %txw %txr %cm' %wg' Hown [] Htxf Hwtx Htxdbw Hrtx Hrd Hrs Hisdb' HRB Hcm Hcmm Hwg Hwgz
    with HQ
  · unfold bDB
    iexists gd'.k, gd'
    iframe Hga'
    ipureintro; exact hgd1
  -- (gap 6) the lend given back at the new generation, with the new closer's half
  icases (genCur_quarter γ.db (some gd')).1 $$ Hgq with ⟨Hm8, Hm16, Hmi⟩
  ihave Hncl2 : onFs (GF := GF) (bbolt.boltCloserQ gd'.names (1 : Qp).half) $$ [Hncl2]
  · rw [onFs_eq, hgd2]; iexact Hncl2
  imod df_return γ ql gd' $$ [$Hlt $Hmi $Hncl2] with ⟨Htok, Hql⟩
  icases (typedPointsto_frac_add _ db' (bmQ 1) (1 : Qp).half.half).1 $$ [Hdbw] with ⟨Hdb1, Hdb2⟩
  · rw [bmQ_one_quarter]; iexact Hdbw
  imodintro
  iapply HΦ
  iframe HQ Hopts Hopn Hpath Hfree Hql
  isplitr
  · ipureintro; rfl
  -- (2a-bis B1; gap 6) `b.mu`'s guard (an eighth of `genCur`) and `defragMu`'s resource (a sixteenth, the lend token)
  -- at the new generation
  isplitl [Hdb1 Hm8]
  · unfold bmGuard; iexists db'; iframe Hdb1; rw [← hgd1]; iapply genCurAt_mk γ.db _ gd'; iframe Hm8 Hga'
  unfold defragRes; iexists db'; iframe Hdb2; unfold dfGen; iframe Htok
  rw [← hgd1]; iapply genCurAt_mk γ.db _ gd'; iframe Hm16 Hga'

end proof

end EtcdGrove
end Perennial
