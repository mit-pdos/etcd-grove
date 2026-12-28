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

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragTmpRename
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
public import Perennial.Spec.time.Duration__Seconds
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

/-- (#92 landing 2b-3 stage 3a) `fd_bPathQ_split` at any fraction of the claim. -/
private theorem fd_bPathQ_splitQ (γv : VDB) (p : GoString) (q : Qp) (J : Ino) :
    bPathQ (GF := GF) γv p q J ⊢ ∃ i : Ino, inoCur γv q.half i ∗ nameAtFQJ p q i J := by
  unfold bPathQ
  rw [onFs_eq]

/-- `fd_bPathQ_mk` at any fraction of the claim. -/
private theorem fd_bPathQ_mkQ (γv : VDB) (p : GoString) (q : Qp) (i J : Ino) :
    inoCur (GF := GF) γv q.half i ∗ nameAtFQJ p q i J ⊢ bPathQ γv p q J := by
  unfold bPathQ
  rw [onFs_eq]
  iintro ⟨H1, H2⟩
  iexists i
  iframe H1 H2

/-- `fileAtQ` at the temporary name’s half, over any file predicate. -/
private theorem fd_fileAtQF (p : GoString) (i : Ino) (F : Ino → IProp GF) :
    nameAtFQ (GF := GF) p (1 : Qp).half i ∗ F i ⊢ fileAtQ p (1 : Qp).half F := by
  unfold fileAtQ
  rw [onFs_eq]
  iintro ⟨H1, H2⟩
  iexists i
  iframe H1 H2

/-- `fileAtI` taken apart, at any fraction and file predicate. -/
private theorem fd_fileAtIQ (p : GoString) (q : Qp) (i J : Ino) (F : Ino → IProp GF) :
    fileAtI (GF := GF) p q i J F ⊢ nameAtFQJ p q i J ∗ F i := by
  unfold fileAtI
  rw [onFs_eq]

private theorem fd_inoCur_of (γv : VDB) (γi : GName) (q : Qp) (i : Ino) :
    ghostVar (GF := GF) γi q i ⊢ inoCur { γv with ino := γi } q i := by
  unfold inoCur
  exact .rfl

end inst

/-! ### The crash path's moved file (#92 landing 2b-3 stage 3a) -/

/-- The name `b` is in the claim's names `{b}`. -/
private theorem fd_mem_only (b : GoString) : (Fs.NameSet.only [b]).Mem b := by
  simp [Fs.NameSet.Mem]

/-- Code's quarter of the claim kept by `Open`, the update's `¼ + ½` (code's lent quarter and the caller's half). -/
private theorem fd_split_quarter : (1 : Qp).half.half + ((1 : Qp).half.half + (1 : Qp).half) = 1 := by
  apply Subtype.ext
  simp only [Qp.val_add, Qp.val_half, Qp.val_one]
  grind

/-- **Code's moved file at the rename** (`renStep`'s `F`, through the caller's hook): the temporary file durable at `Dc`
and code's part of the swap's exchange (`swap_renameK`): the open flag's share, the swapper's quarter of the generation
at `none`, its half of the swap's data closed, and the path claim's and `dbRestS`'s quarters of the current file. -/
private def fdMovF (γ : BNames) (qn : Qp) (gd : Gen) (Dc : Data) (a c is : Ino) : IProp GF :=
  iprop(dbFileDurC is Dc ∗ dghostVar γ.opn (DFrac.own qn) false ∗ genCur γ.db (1 : Qp).half.half none ∗
    swpGen γ.db (1 : Qp).half Dc gd true ∗ inoCur γ.db (1 : Qp).half.half a ∗ inoCur γ.db (1 : Qp).half.half c)

/-- Code retains the two inode quarters and half its swap share.
The caller holds the other shares while both files can survive a crash. -/
private def fdMovQ (γ : BNames) (gd : Gen) (Dc : Data) (is : Ino) : IProp GF :=
  iprop(swpGen γ.db (1 : Qp).half.half Dc gd true ∗ inoCur γ.db (1 : Qp).half.half is ∗
    inoCur γ.db (1 : Qp).half.half is)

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
    (hSeconds : time.Duration.Seconds.spec (GF := GF) (hG := hG))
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
  intro S ok has ne hT hR γ P W Pk Pkh Pr Hk md U b t rt bo tmpdb tx0 dqo o gd Dc J it γt νt st tdbp dbp now size1
    sizeInUse1
    R cm wg Q qn ql m td tn hb h2 hm hsrc hbnok hok hpar hsd hdgp
  cases md with
  | plain =>
    obtain rfl : m = none := by cases m <;> simp_all only [BMode.tagOf, Option.isSome_none, Option.isSome_some, reduceCtorEq]
    simp only [tmpQ]
    wp_start as ⟨#Hb, #Hcmt0, #Ht, #Hrt, #Hbo, Hopts, #Hlog, #Hga, Hopn, Hc1, Hc2, Hsh, Hst, Hrest, Hlt, Hclo, Hdb1, Hdb2,
      Hpath, #Htdb, #Htino, Htcl, Htwr, HtSt, Htn, Htmp, Htxf, HRB, Hcm, Hrtx, Hwg, Htok, Hres⟩
    isimp only [dfPathOut, BMode.tagOf, Option.isSome_none] at HΦ
    isimp only [BMode.tagOf, Option.isSome_none] at Hopts
    icases cmtInvMH_plain γ P W Pk Pkh Pr Hk $$ Hcmt0 with ⟨#Hcmt, #HinoI⟩
    isimp only [swpHeld] at Hsh
    icases Hsh with ⟨Hsw, Hst2⟩
    isimp only [onFs_eq] at Hst2
    ihave Hst := (backend.boltState_halves gd.names Dc).2 $$ [$Hst $Hst2]
    isimp only [dfPath] at Hpath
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
    ihave Hrs := renStep_give tdbp dbp _ 1 none none J _ _ _ $$ Hrs
    wp_apply (hRename tdbp dbp (fun i => onFs (bbolt.fileHoldsM i Dc)) { γ.db with ino := γi } 1 1 none none J
      (fun i => iprop(onFs (bbolt.fileHoldsM i Dc) ∗ fileFreeQ tdbp 1)) hpar hsd rfl rfl) $$ [$Hfa $Hbp $Hrs]
      as %err ⟨%He, %is, Hfi, Hren⟩
    subst He
    icases fileAtI_sep _ _ _ _ _ _ $$ Hfi with ⟨Hfi, Hfree⟩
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
    wp_apply hO $$ [$Hbbolt $Hosinv' $Hsh' $Hpp $Hcp $Hnm $Hnh $Hopts $Hlog] as %db' %err
        ⟨Hopts, Hpp, Hcp, %oc, Hcr, Hores⟩
    · iframe %hok
      ipureintro; rw [hns0]; exact dbNs_osN _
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
    wp_apply (hSeconds dur) as %secs -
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
    isplitl [Htmp]
    · iexists hb; iexact Htmp
    -- (2a-bis B1; gap 6) `b.mu`'s guard (an eighth of `genCur`) and `defragMu`'s resource (a sixteenth, the lend token)
    -- at the new generation
    isplitl [Hdb1 Hm8]
    · unfold bmGuard; iexists db'; iframe Hdb1; rw [← hgd1]; iapply genCurAt_mk γ.db _ gd'; iframe Hm8 Hga'
    unfold defragRes; iexists db'; iframe Hdb2; unfold dfGen; iframe Htok
    rw [← hgd1]; iapply genCurAt_mk γ.db _ gd'; iframe Hm16 Hga'
  | crash i0 KB IC Out gic gout γk gq hh hKBt =>
    cases hh
    obtain ⟨γtmp, rfl⟩ : ∃ γtmp, m = some γtmp := by
      cases m with
      | none => simp [BMode.tagOf] at hm
      | some g => exact ⟨g, rfl⟩
    simp only [tmpQ]
    wp_start as ⟨#Hb, #Hcmt, #Ht, #Hrt, #Hbo, Hopts, #Hlog, #Hga, Hopn, Hc1, Hc2, Hsh, Hst, Hrest, Hlt, Hclo, Hdb1, Hdb2,
      Hpath, #Htdb, #Htino, Htcl, Htwr, HtSt, Htn, Htmp, Htxf, HRB, Hcm, Hrtx, Hwg, Htok, Hres⟩
    isimp only [dfPathOut, BMode.tagOf, Option.isSome_some] at HΦ
    isimp only [BMode.tagOf, Option.isSome_some] at Hopts
    isimp only [cmtInvMH] at Hcmt
    isimp only [swpHeld] at Hsh
    icases Hsh with ⟨Hsw, Hrtk⟩
    isimp only [dfPath] at Hpath
    icases Hpath with ⟨Hpath, HU, Hhook⟩
    isimp only [dfHookK] at Hhook
    icases Hhook with ⟨%Receipt, Hren, Hsync⟩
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
    -- the swapped generation's level (`dbRestS`'s), kept for the new one
    iunfold dbRestS at Hrest
    icases Hrest with ⟨%ir, Hir, #Hbir, Hclr, %hl0, Hhr⟩
    ihave Hrest : dbRestS γ.db gd $$ [Hir Hclr Hhr]
    · iunfold dbRestS
      iexists ir
      iframe Hir Hbir Hclr Hhr
      ipureintro; exact hl0
    -- the path claim at code's half: `dbp = d/b`, its directory `J`
    icases fd_bPathQ_splitQ γ.db dbp (1 : Qp).half J $$ Hpath with ⟨%ip, Hinop, Hnp⟩
    iunfold nameAtFQJ at Hnp
    icases Hnp with ⟨%Rr, %d, %bnm, %dq, %qc, %hh, %hp, #Hosinv, #Hsh, Hpp, Hcp, Hnm⟩
    obtain ⟨hdbp, hbnm, hip, hfit⟩ := hp
    try wp_auto
    -- (3) `b.db.Close()`, through the commit invariant's swapping case (bbolt's `Close` at `.inv`)
    wp_apply (swap_closeK hClose γ P W Pk Pkh Pr Hk KB IC Out gic gout γk qn gd Dc) $$
        [$Hcmt $Hopn $Hga $Hc1 $Hsw $Hst $Hrest $Hclo] as %err ⟨%He, Hopn, Hc1, Hsw, ⟨%i0', Hino0, -⟩, Hhist⟩
    subst He
    try wp_auto
    -- (4) `tmpdb.Sync()`, `tmpdb.Close()` (synced: its file `it` durable at `Dc`)
    wp_apply (hSync tmpdb γt st) $$ [$Htdb $Htcl $Htwr] as %err ⟨Htcl, Hsres⟩
    icases Hsres with (⟨%He, Htwr⟩ | ⟨%Hbad, -⟩)
    rotate_left
    · exact absurd hfne Hbad.2
    subst He
    try wp_auto
    have hC2 := hClose (bbolt.CloseHold.caller true) tmpdb γt it Dc
    simp only [bbolt.closeTok, bbolt.closeHold, bbolt.closeGot, bbolt.closeErr, ↓reduceIte] at hC2
    ihave HtSt := (bbolt.boltState_eq_V γt 1 Dc).2 $$ [HtSt]
    · iexists νt; iexact HtSt
    wp_apply hC2 $$ [$Htdb $Htino $Htcl HtSt Htwr] as %err ⟨-, Htres⟩
    · iframe HtSt Htwr
    icases Htres with (⟨%He, Hfh⟩ | %Hbad)
    rotate_left
    · exact absurd hfne Hbad
    subst He
    try wp_auto
    -- (5) `os.Rename(tdbp, dbp)`, through the caller's hook: code's moved file carries its part of the swap's exchange
    -- (`swap_renameK`); the path claim lent at a fresh `inoCur` (code's quarter stays here, for the exchange)
    imod ghostVar_alloc (GF := GF) ip with ⟨%γi, Hgi⟩
    icases (ghostVar_split_half (GF := GF) γi 1 ip).1 $$ Hgi with ⟨Hgi, -⟩
    icases (ghostVar_split_half (GF := GF) γi (1 : Qp).half ip).1 $$ Hgi with ⟨Hgi, -⟩
    ihave Hbp := fd_bPathQ_mkQ { γ.db with ino := γi } dbp (1 : Qp).half ip J $$ [Hgi Hpp Hcp Hnm]
    · isplitl [Hgi]
      · iapply fd_inoCur_of γ.db γi _ ip $$ Hgi
      iunfold nameAtFQJ
      iexists Rr, d, bnm, dq, qc, hh
      iframe Hosinv Hsh Hpp Hcp Hnm
      ipureintro; exact ⟨hdbp, hbnm, hip, hfit⟩
    ihave #Hlaw : dfMoveLaw γ Dc gd qn (fdMovF γ qn gd Dc ip i0') (fdMovQ γ gd Dc) $$ []
    · iunfold dfMoveLaw
      iintro !> %io %gqo %γto %Po %Wo %Pko %Pkho %Pro %KBo %ICo %Outo %gico %gouto %Hko #Hcmto
        %is %i %E %hE HF Hho Htokm
      iunfold fdMovF at HF
      icases HF with ⟨Hf, Hopn, Hb', Hs, Hqa, Hqb⟩
      imod swap_renameK γ Po Wo Pko Pkho Pro Hko KBo ICo Outo gico gouto γto qn gd Dc io gqo i ip i0' is E hE $$
          [$Hcmto $Hopn $Hb' $Hs $Hho $Hqa $Hqb $Hf $Htokm] with ⟨Htokm, -, Hopn, Hb', Hs, Hho, Hqa, Hqb, Hold⟩
      -- The member keeps a quarter of the swap data through directory sync.
      iunfold swpGen at Hs
      icases (ghostVar_split_half (GF := GF) γ.db.swp (1 : Qp).half ((Dc, gd, true) : Data × Gen × Bool)).1 $$ Hs
        with ⟨Hs, Hs4⟩
      imodintro
      iframe Htokm Hho Hold Hopn Hb'
      isplitl [Hs4]
      · unfold swpGen; iexact Hs4
      iunfold fdMovQ
      iframe Hqa Hqb
      unfold swpGen; iexact Hs
    ihave Hrs := Hren $$ %tdbp %Dc %gd %qn %(fdMovF γ qn gd Dc ip i0') %(fdMovQ γ gd Dc) Hlaw HU
    ihave Hfa := fd_fileAtQF tdbp it (fdMovF γ qn gd Dc ip i0') $$ [Htn Hfh Hopn Hc1 Hsw Hinop Hino0]
    · iframe Htn
      iunfold fdMovF
      iframe Hopn Hc1 Hsw Hinop Hino0
      iunfold dbFileDurC
      rw [onFs_eq]; iexact Hfh
    ihave Hrs := defragTmp_rename tdbp dbp γ.db { γ.db with ino := γi } J
      (fdMovF γ qn gd Dc ip i0') (fun i => iprop(fdMovQ γ gd Dc i ∗ Receipt i Dc gd qn)) γtmp td tn hb h2 hsrc hbnok $$ [$Hrs $Htmp]
    ihave Hrs := renStep_give tdbp dbp _ (1 : Qp).half _ _ J _ _ _ $$ Hrs
    wp_apply (hRename tdbp dbp (fdMovF γ qn gd Dc ip i0') { γ.db with ino := γi } (1 : Qp).half (1 : Qp).half (some (1 : Qp).half)
      (some (1 : Qp).half) J (fun i => iprop(((fdMovQ γ gd Dc i ∗ Receipt i Dc gd qn) ∗ ∃ h, tmpRest (some γtmp) J tn h h2) ∗
        fileFreeQ tdbp (1 : Qp).half)) hpar hsd (Qp.half_add_half 1) (Qp.half_add_half 1)) $$ [$Hfa $Hbp $Hrs] as %err
      ⟨%He, %is, Hfi, -⟩
    subst He
    icases fileAtI_sep _ _ _ _ _ _ $$ Hfi with ⟨Hfi, Hfree⟩
    icases fd_fileAtIQ dbp (1 : Qp).half is J _ $$ Hfi with ⟨Hnp, ⟨HQm, Hreceipt⟩, Htmp⟩
    iunfold fdMovQ at HQm
    icases HQm with ⟨Hsw, Hqp, Hqr⟩
    iunfold nameAtFQJ at Hnp
    icases Hnp with ⟨%Rr', %d', %bnm', %dq', %qc', %hh', %hp', #Hosinv', #Hsh', Hpp, Hcp, Hnm⟩
    obtain ⟨hdbp', hbnm', hip', hfit'⟩ := hp'
    subst hdbp'
    try wp_auto
    -- (5') `syncParentDir(dbp)`: an error is `lg.Fatal`
    -- Sync through the entire history of this particular name claim.
    imod osNames_next Rr' J _ _ hh' CoPset.subseteq_top $$ Hsh' Hnm with ⟨Hnm, #Hlb⟩
    imod osNames_histCoh Rr' J (.only [bnm']) (DFrac.own (1 : Qp).half) hh' CoPset.subseteq_top
      $$ Hsh' Hnm with ⟨Hnm, %hcoh⟩
    wp_apply (hSPD d' bnm' Rr' J dq' qc' hh'.next hbnm') $$ [$Hosinv' $Hsh' $Hpp $Hcp $Hlb] as %err
      ⟨-, Hpp, Hcp, Hsyr⟩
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
    icases Hsyr with (%hne | ⟨-, #Hcmx⟩)
    · exact absurd rfl hne
    try wp_auto
    -- Settle the matching receipt at the actual durable name.
    ihave Hname : nameAtFQJD (GF := GF) (child d' bnm') (1 : Qp).half is J $$ [Hpp Hcp Hnm]
    · iunfold nameAtFQJD
      iexists Rr', d', bnm', dq', qc', hh'
      iframe Hosinv' Hsh' Hpp Hcp Hnm
      isplitr
      · ipureintro; exact ⟨rfl, hbnm', hip', hfit'⟩
      iunfold nameCrash
      iexists hh'.next; iframe Hcmx
      ipureintro
      exact crashLeaves_mono (crashLeaves_of_coh hcoh (by simp [NameSet.Mem]) hcoh.1)
        (fun v hv => hv.trans hip')
    iunfold dfSyncStep at Hsync
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    imod Hsync $$ %is %Dc %gd %qn Hreceipt Hname Hnc with ⟨Hnc, Hnp, Hopn, Hc1, Hsw4, Hostep⟩
    ihave Hsw := (ghostVar_split_half (GF := GF) γ.db.swp (1 : Qp).half
      ((Dc, gd, true) : Data × Gen × Bool)).2 $$ [Hsw Hsw4]
    · iunfold swpGen at Hsw Hsw4; iframe Hsw Hsw4
    -- Reopen with the returned path and the caller's share of the current claim.
    iunfold nameAtFQJ at Hnp
    icases Hnp with ⟨%Rr2, %d2, %bn2, %dq2, %qc2, %hh2, %hp2, #Hosinv2, #Hsh2, Hpp, Hcp, Hnm⟩
    obtain ⟨hdbp2, hb2, hi2, hf2⟩ := hp2
    obtain ⟨rfl, rfl⟩ := Fs.child_eq hbnm' hb2 hdbp2
    ihave Hnm : Fs.osNames J (.only [bnm']) (DFrac.own ((1 : Qp).half.half + (1 : Qp).half.half)) hh2 $$ [Hnm]
    · rw [Qp.half_add_half]; iexact Hnm
    icases (Fs.osNames_frac J (.only [bnm']) (1 : Qp).half.half (1 : Qp).half.half hh2).1 $$ Hnm with ⟨Hn1, Hn2⟩
    iunfold dfOpenStep at Hostep
    imod Hostep $$ %d' %bnm' %hh2 %((1 : Qp).half.half) [] Hn2 Hnc with ⟨Hnc, Hoau⟩
    · ipureintro; exact ⟨rfl, hbnm'⟩
    imodintro
    iframe Hnc
    ihave Hsw : swpGen γ.db (1 : Qp).half Dc gd true $$ [Hsw]
    · iunfold swpGen; iexact Hsw
    ihave Hupd := swap_reopenK γ P W Pk Pkh Pr Hk KB IC Out gic gout γk qn gd Dc is J bnm' hh2 path0 U hns0 hi2 hKBt $$
      [$Hcmt $Hopn $Hc1 $Hsw $Hqp $Hoau]
    ihave Hopts := dfOpts_syncs bo dqo o $$ Hopts
    have hO := hOpen (bbolt.OpenHold.inv (.only [bnm']) (some (1 : Qp).half.half) ((1 : Qp).half.half + (1 : Qp).half)
        (fun γn i => reopenQ γ qn gd Dc is J bnm' hh2 γn i U)) γ.db.ns γ.db.lvl Rr2 d' bnm' dq2 J qc2 hh2 (W32 384) bo dqo
      o Dc hbnm' (by decide) ⟨hfne, fd_mem_only bnm', (fun J' hJ => by rw [hi2] at hJ; cases hJ), fd_split_quarter⟩
    dsimp only [bbolt.openHold, bbolt.openOpts, bbolt.openOut, bbolt.openGot, bbolt.openFits] at hO
    wp_apply hO $$ [$Hbbolt $Hosinv2 $Hsh2 $Hpp $Hcp $Hn1 $Hupd $Hopts $Hlog] as %db' %err
        ⟨Hopts, Hpp, Hcp, %oc, Hcr, Hores⟩
    · iframe %hok
      ipureintro; rw [hns0]; exact dbNs_osN _
    ihave Hopts := dfOpts_ofSyncs bo dqo o $$ Hopts
    icases Hores with (⟨%He, %γn, %inew, %hnc, #Hdb', #Hinon, ⟨Hnst, Hncl, Hnwr, -, HQ⟩⟩ | %Hbad)
    rotate_left
    · exact (Hbad.2 (fun J' hJ => by rw [hi2] at hJ; cases hJ)).elim (absurd hfne) (absurd hf2)
    subst He
    obtain ⟨hnns, hnl, hci, hnrest⟩ := hnc
    have hnpth : γn.path = child d' bnm' := by first | exact hnrest.2 | exact hnrest
    iunfold reopenQ at HQ
    icases HQ with ⟨Hopn, Hc1, Hsw, Hqp, %hie, Hn2, HU⟩
    subst hie
    -- the claim on `dbp` at code's half again (the name unchanged: no create), naming the reopened file
    rcases oc with _ | ⟨x, s, i'⟩
    rotate_left
    · simp only [crOut]
      icases Hcr with ⟨%hn, -⟩
      rw [hi2] at hn
      exact absurd hn.1 (by simp)
    simp only [crOut]
    have hq : (1 : Qp).half.half + (1 : Qp).half.half = (1 : Qp).half := Qp.half_add_half _
    ihave Hnm : Fs.osNames J (.only [bnm']) (DFrac.own (1 : Qp).half) hh2 $$ [Hcr Hn2]
    · ihave H := (Fs.osNames_frac J (.only [bnm']) (1 : Qp).half.half (1 : Qp).half.half hh2).2 $$ [$Hcr $Hn2]
      isimp only [hq] at H
      iexact H
    ihave Hpath := fd_bPathQ_mkQ γ.db (child d' bnm') (1 : Qp).half inew J $$ [Hqp Hpp Hcp Hnm]
    · iframe Hqp
      iunfold nameAtFQJ
      iexists Rr2, d', bnm', dq2, qc2, hh2
      iframe Hosinv2 Hsh2 Hpp Hcp Hnm
      ipureintro; exact ⟨rfl, hbnm', hi2, hf2⟩
    -- (7) the swap's advance in crash mode: the new generation, the commit invariant live again
    have hl0' : γn.lvl = 0 := by rw [hnl, ← hgf.2.2]; exact hl0
    have hnp : γn.ns = dbNs γn.path := by
      rw [hnpth, hdgp, hnns, ← hgf.2.1]; exact hgp
    icases (bbolt.boltCloser_halves γn).1 $$ Hncl with ⟨Hncl, Hncl2⟩
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    imod swap_liveK γ P W Pk Pkh Pr Hk KB IC Out gic gout γk qn db' γn ⟨gd.k, gd.db, γn⟩ inew Dc rfl hnns hnl hl0' hnp
      $$ [$Hcmt $Hopn $Hc1 $Hc2 $Hsw $Hrtk $Hhist $Hdb' $Hnst $Hqr $Hinon $Hncl] Hnc with
      ⟨Hnc, %gd', %hgd', #Hga', Hopn, Hown, Hgq⟩
    imodintro
    iframe Hnc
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
    wp_apply (hSeconds dur) as %secs -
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
    iframe HQ Hopts Hopn Hpath Hfree Hql HU Htmp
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
