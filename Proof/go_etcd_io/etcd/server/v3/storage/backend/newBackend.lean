/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/newBackend.lean`: bbolt's options through
`BboltOptions.lean`'s laws, `Open`, the backend's structure and the invariants
`newBatchTxBuffered` needs (`b.mu`'s guard, the metrics, `readTx.mu` initialized), then the rest
(`backend_init`), then `run` forked. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.newBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.newBatchTxBuffered
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.newBoltLoggerZap
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.BackendConfig__mmapSize
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__run
public import Spec.go_uber_org.zap.NewNop
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Panic
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.NewAlloc
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.GuardedNewSpecs
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BboltOptions
public import Perennial.ProgramLogic.Bounds
public import Spec.go_etcd_io.bbolt.Open

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

open Fs in
/-- **The claim after `Open`'s create names the file it opened** (`crOut`/`crIno`, `OpenFileS.lean`):
a whole claim on `b` whose entry is the file `i`. -/
private theorem crOut_file [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [os.Assumptions] (j : Ino) (b : GoString) (h : NamesH) (dq : DFrac)
    (oc : Option (Nat × Nat × Ino)) (i : Ino) (hi : crIno b h oc i) :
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

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- (S3e) bbolt's canonical `Open.spec` (at the holder `caller`, #88 B7′) in the backend's vocabulary, at `theFs` (until then the
`_kv` spec `Open_kv`): no error (`Open`'s error case is `¬ FsNoErr`, which `theFs`'s `FsNoErrAll`
refutes, `Fs.fsNoErr_of`); the database opened in the namespace `dbNs path`, what it keeps of its
file (`dbRestF`: the inode, with the closer token, opened at level `0`, B10) in `ownDB`, and the claim on the name, which names
the inode, to the caller (`bPath`, S5). The options come back with their
`InitialMmapSize` unknown (`Open` gives back `optsAtNoErr`, which bounds it only). -/
private theorem bbolt.kvGlue_Open
    (h :
      bbolt.Open.spec (GF := GF) (hG := hG)) :
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (path : GoString) (mode : w32) (opts : Loc) (dq : DFrac) (o : backend.OptsM) (u : Bool) (D : backend.Data),
  mode &&& W32 0o600 = W32 0o600 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ backend.fileHolds path D ∗
      backend.optsAtS opts dq o u u ∗ ⌜o.ok ∧ o.noErr⌝ ∗
      (⌜o.logger = GoInterface.nil⌝ ∨ backend.boltLogger o.logger) }}
    (App (App (App (Val (@! go_etcd_io.bbolt.Open)) (Val #path)) (Val #mode)) (Val #opts))
  {{ (db : Loc) (err : GoInterface), RET (PairV #db #err);
      (∃ x : w64, ⌜sint.Z x ≤ 0xFFFFFFFFFFFF⌝ ∗ backend.optsAtSy opts dq { o with initialMmapSize := x } (!u)) ∗
      ⌜err = GoInterface.nil⌝ ∗ ∃ (γv : VDB) (γ : DBNames), (⌜u = false⌝ -∗ dbOptsV γv) ∗
          ownDBN db γv γ D ∗ dbHalfN γv γ D ∗ (∃ i : Fs.Ino, inoCur γv (1 : Qp).half.half i) ∗
          genCurAt γv (1 : Qp).half.half db ∗ onFs (bbolt.boltCloserQ γ (1 : Qp).half) ∗ wrTok γ ∗ isDB db γ ∗
          dbFile db γv path ∗ bPath γv path }} := by
  intro hT hR path mode opts dq o u D hpm
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.fileHolds, onFs_none hfs]
    iintro %Φ ⟨-, H, -⟩ HΦ
    iexfalso; iexact H
  · have h' := h
    simp only [backend.fileHolds, backend.isDB, backend.boltLogger,
      backend.bPath, hfs, onFs_some hfs]
    obtain ⟨Sio, hino, hpath, hs1, hs2⟩ := nex.ok
    have hne : Fs.FsNoErr := Fs.fsNoErr_of Sio hino hpath
    iintro %Φ ⟨#Hpkg, Hf, Hbo, %Hok, #Hlog⟩ HΦ
    unfold fileHoldsF
    icases Hf with ⟨%R, %d, %b, %dqp, %j, %qc, %hn, %hpb, #Hinv, #Hsh, Hpath, Hcp, Hnm, Hnh⟩
    obtain ⟨hp, hb, hfit⟩ := hpb
    subst hp
    icases optsAtS_boltS opts dq o u Hok.1 Hok.2 $$ Hbo with ⟨%f, %Hok', Hbo, Hback⟩
    ihave #Hlog' : ⌜(o.toBolt false f).logger = GoInterface.nil⌝ ∨
        bbolt.boltLogger (o.toBolt false f).logger $$ []
    · icases Hlog with (%Hl | #Hl)
      · ileft; ipureintro; exact Hl
      · iright
        rw [show (o.toBolt false f).logger = o.logger from rfl]
        iexact Hl
    have h'' := h' (.caller (!u)) (dbNs (child d b)) 0 R d b dqp j qc hn mode opts dq (o.toBolt false f) D hb hpm
      trivial
    dsimp only [bbolt.openHold, bbolt.openOpts, bbolt.openOut, bbolt.openGot, bbolt.openFits] at h''
    icases bbolt.nameHolds_notDir hn b D $$ Hnh with ⟨Hnh, %hnd⟩
    ihave Hnh : (bbolt.nameHolds hn b D ∨ ⌜∃ J, hn.cur !! b = some (.dir J)⌝ ∨ ⌜¬ PathFits (child d b)⌝) $$ [Hnh]
    · ileft; iexact Hnh
    iapply wp_fupd
    wp_apply h''
      $$ [$Hpkg $Hinv $Hsh $Hpath $Hcp $Hnm $Hnh $Hbo $Hlog']
      as %db %err ⟨Hbo, Hpath, Hcp, %oc, Hcr, Hres⟩
    · iframe %Hok'
      ipureintro; exact dbNs_osN _
    icases Hres with (⟨%He, %γ, %i, %hnc, #Hdb, #Hino, ⟨Hst, Hcl, Hwr, Hsy⟩⟩ | %Hbad)
    rotate_left
    · exact (Hbad.2 hnd).elim (absurd hne) (absurd hfit)
    obtain ⟨hns, hl0, hci, -, hpth⟩ := hnc
    icases crOut_file j b hn (DFrac.own 1) oc i hci $$ Hcr with ⟨%h'', Hnm, %hh'⟩
    ihave Hbo := Hback $$ Hbo
    icases (backend.boltState_halves γ D).1 $$ Hst with ⟨Hst, Hsh⟩
    imod vdb_alloc db γ D i (by rw [hpth]; exact hns) $$ [Hdb Hst Hino Hcl] with ⟨%γv, %gd, %hv, Hown, Hc2, Hgq, Hi2, Hi4, #Ha, Hclh⟩
    · iframe Hdb Hst Hino Hcl
      ipureintro; exact hl0
    obtain ⟨hv1, hv2, hv3, hv4, hv5⟩ := hv
    imodintro
    iapply HΦ
    iframe Hbo
    isplitr
    · ipureintro; exact He
    iexists γv, γ
    -- (KC-15) the database syncs when the options do (`UnsafeNoFsync` off)
    isplitl [Hsy]
    · iintro %hu
      subst hu
      ihave #Hs := Hsy $$ []
      · ipureintro; rfl
      unfold dbOptsV dbOpts dbOptsRaw
      iexists gd
      iframe Ha
      rw [hv3, onFs_some hfs]
      imodintro
      iexact Hs
    iframe Hown Hgq Hclh Hdb
    isplitl [Hc2 Hsh]
    · unfold dbHalfN
      iexists gd
      iframe Hc2
      isplitr
      · ipureintro; exact ⟨hv3, hv1.symm⟩
      rw [onFs_some hfs]; iexact Hsh
    isplitl [Hi4]
    · iexists i; iexact Hi4
    unfold wrTok dbFile
    isplitl [Hwr]
    · rw [onFs_some hfs]; iexact Hwr
    isplitr
    · ipureintro; rw [hv1]; exact hns
    iexists i
    iframe Hi2
    unfold nameAtF
    iexists R, d, b, dqp, j, qc, h''
    iframe Hinv Hsh Hpath Hcp Hnm
    ipureintro; exact ⟨rfl, hb, hh', hfit⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- (G1 (β), the crash-mode `New`) **`newBackend`, generic in how bbolt's `Open` is reached** (one proof for
the plain and the crash-mode constructors): bbolt's `Open` in the backend's vocabulary at the precondition `X`
(`hOpen`: the options with their sync fields, `optsAtS`, at `cfg.UnsafeNoFsync`), giving the database with what
its commit invariant is made of (`Cs`, which `hmk` turns into the commit invariant in the mode `md`), the tag's
inode fact and `Y`; the post is `newBackend.spec`'s at the tag `md.tagOf`, with `Y`. -/
theorem backend.newBackend.wp_proofCore
    (hLog : backend.newBoltLoggerZap.spec (GF := GF) (hG := hG))
    (hMmap : backend.BackendConfig.mmapSize.spec (GF := GF) (hG := hG))
    (hNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hPanic : zap.Logger.Panic.spec (GF := GF) (hG := hG))
    (hNew : backend.newBatchTxBuffered.spec (GF := GF) (hG := hG))
    (hRun : backend.backend.run.spec (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (cfg : BackendConfig) (P : BParams)
    (D : Data) (W Pk K : BNames → IProp GF)
    (md : BModeF HasLC.hasLC GF) (X : IProp GF) (Y Cs : Fs.Ino → VDB → IProp GF)
    -- (backend-il item (i), ledger 2026-12-12) the lock's view-indexed resource and the hooks' certificate
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (hOpen : ∀ (mode : w32) (opts : Loc) (dq : DFrac) (o : backend.OptsM), mode &&& W32 0o600 = W32 0o600 →
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ X ∗
          backend.optsAtS opts dq o cfg.UnsafeNoFsync' cfg.UnsafeNoFsync' ∗ ⌜o.ok ∧ o.noErr⌝ ∗
          (⌜o.logger = GoInterface.nil⌝ ∨ backend.boltLogger o.logger) }}
        (App (App (App (Val (@! go_etcd_io.bbolt.Open)) (Val #cfg.Path')) (Val #mode)) (Val #opts))
      {{ (db : Loc) (err : GoInterface), RET (PairV #db #err);
          (∃ x : w64, ⌜sint.Z x ≤ 0xFFFFFFFFFFFF⌝ ∗ backend.optsAtSy opts dq { o with initialMmapSize := x } (!cfg.UnsafeNoFsync')) ∗
          ⌜err = GoInterface.nil⌝ ∗ ∃ (γv : VDB) (γ : DBNames) (i0 : Fs.Ino), ownDBN db γv γ D ∗ Cs i0 γv ∗
            genCurAt γv (1 : Qp).half.half db ∗ onFs (bbolt.boltCloserQ γ (1 : Qp).half) ∗ wrTok γ ∗ isDB db γ ∗
            dbFile db γv cfg.Path' ∗ Y i0 γv }})
    (hmk : ∀ (i0 : Fs.Ino) (γ : BNames) (g : GName) (gd : Gen), γ.db.ns = dbNs cfg.Path' →
      Cs i0 γ.db ∗ cmtFresh γ P D ∗
      kbIcMR P W Pk (md.at i0) γ D (Pr γ) (Hk γ) ∗
      bModeGic γ ((md.at i0).gicOr g) ∗ bModeGout γ ((md.at i0).goutOr g) ∗ dmFresh γ (md.at i0) gd ⊢
        |={⊤}=> (cmtInvM γ P (W γ) (Pk γ) (md.at i0) (Hk γ) (Pr γ) ∗ genCur γ.db (1 : Qp).half.half (some gd)))
    (hsy : ∀ i0 : Fs.Ino, (md.at i0).tagOf.isSome = true → cfg.UnsafeNoFsync' = false) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      zapLoggerOrNil cfg.Logger' ∗ X ∗
      ⌜P.WfAt D ∧ P.limit = cfg.BatchLimit' ∧ cfg.Mlock' = false ∧ cfg.Timeout' = W64 0 ∧
        sint.Z cfg.MmapSize' ≤ 0xFFFFFFFFFFFF⌝ ∗
      hooksOk P W Pk cfg.Hooks' Pr Hk ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K γ ∗
        kbIcMR P W Pk (md.at i0) γ D (Pr γ) (Hk γ) ∗ Pr γ (rbData P D) ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
      threadTok }}
    (App (Val (@! newBackend)) (Val #cfg))
  {{ (r : val), RET r; (∃ (b : Loc) (γ : BNames) (i0 : Fs.Ino), ⌜r = #b⌝ ∗
        newPostKMIn γ P W Pk K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b cfg.Hooks' ∗ bFile γ cfg.Path' ∗ threadTok ∗
        cmtInvM γ P (W γ) (Pk γ) (md.at i0) (Hk γ) (Pr γ) ∗ Y i0 γ.db) ∨
      ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝ }} := by
  wp_start as ⟨#Hzl, Hfile, %HP, #Hhk, #Hvoff, Hmk, Htok⟩
  -- `boltOpenOptions`: the backend's package fact (item 8)
  ihave #Hboo : (boltOpenOptionsOk : IProp GF) $$ []
  · ihave Hbi : (go_etcd_io.etcd.server.v3.storage.backend.backendInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    icases Hbi with ⟨-, -, -, -, #H, -⟩
    iexact H
  iunfold boltOpenOptionsOk at Hboo
  icases Hboo with ⟨%p, #Hgp, %o0, #Ho0, %Hok0⟩
  ihave %Hpnn := optsAt_nonnull p DFrac.discard o0 $$ Ho0
  -- `&bolt.Options{}`: `wp_auto` runs the literal and the allocation (the type is translated,
  -- 2026-11-17), and `optsAt_zero` reads the zero value as `optsZero`
  wp_auto
  obtain ⟨bo, rfl⟩ : ∃ bo, bo = «$r0_ptr» := ⟨_, rfl⟩
  ihave Hbo := optsAt_zero bo $$ «$r0»
  -- `*bopts = *boltOpenOptions` (never nil on Linux, `boltOpenOptionsOk`)
  wp_join iprop(bopts_ptr ↦ bo ∗ ∃ o : OptsM, optsAt bo (DFrac.own 1) o ∗
      ⌜o.ok ∧ o.noFreelistSync = true ∧ o.timeout = W64 0⌝) with [Hbo bopts]
    as ⟨bopts, %o, Hbo, %Hok⟩
  · exfalso; simp_all
  · wp_apply (wp_optsLoad p DFrac.discard o0) as %v1 ⟨-, %hv1⟩
    · iexact Ho0
    wp_apply_core (wp_optsStore bo optsZero o0 v1 hv1) $$ [$Hbo]
    iintro Hbo
    wp_auto
    isplitr
    · ipureintro; rfl
    iframe bopts
    iexists o0
    iframe
    ipureintro; exact Hok0
  -- `bcfg.Logger = zap.NewNop()` when nil
  wp_join iprop(∃ lg : Loc, bcfg_ptr ↦ ({ cfg with Logger' := lg } : BackendConfig) ∗
    zapLoggerOk lg) with [bcfg] as ⟨%lg, bcfg, #Hlz⟩
  · wp_apply hNop as %l #Hlz
    isplitr
    · ipureintro; rfl
    iexists l
    iframe
    iexact Hlz
  · ihave #Hok := zapLoggerOrNil_ok _ (by simp_all) $$ Hzl
    iexists cfg.Logger'
    iframe
    iexact Hok
  -- the options' fields
  wp_apply (hMmap bcfg_ptr _) $$ [$bcfg] as bcfg
  icases optsAt_initialMmapSize bo o $$ Hbo with ⟨%x1, Hf, Hback⟩
  wp_auto
  ihave Hbo := Hback $$ Hf
  icases optsAt_freelist bo _ $$ Hbo with ⟨%x2, Hf, Hback⟩
  wp_auto
  ihave Hbo := Hback $$ Hf
  -- (G1 (β)) `NoSync` and `NoGrowSync` set to `UnsafeNoFsync`, kept (`optsAtS`, for the crash-mode `Open`)
  icases optsAt_noSyncS bo _ $$ Hbo with ⟨%x3, Hf, Hback⟩
  wp_auto
  ihave Hbo := Hback $$ Hf
  icases Hbo with ⟨%g3, Hbo⟩
  icases optsAtS_noGrowSync bo _ _ _ $$ Hbo with ⟨%x4, Hf, Hback⟩
  wp_auto
  ihave Hbo := Hback $$ Hf
  icases optsAtS_mlock bo _ _ _ $$ Hbo with ⟨%x5, Hf, Hback⟩
  wp_auto
  ihave Hbo := Hback $$ [Hf]
  · simp only [HP.2.2.1]; iexact Hf
  wp_apply (hLog _) as %l ⟨#Hl, %Hlty⟩
  · iexact Hlz
  icases optsAtS_logger bo _ _ _ $$ Hbo with ⟨Hf, Hback⟩
  wp_auto
  ihave Hbo := Hback $$ Hf
  icases optsAtS_timeout bo _ _ _ $$ Hbo with ⟨%x6, Hf, Hback⟩
  wp_auto
  ihave Hbo := Hback $$ Hf
  -- `bolt.Open`
  wp_apply (hOpen (W32 384) bo (DFrac.own 1) _ (by decide)) $$ [$Hfile $Hbo]
    as %db %err ⟨Hboc, Hres⟩
  · iframe #
    ipureintro
    obtain ⟨lc, rfl⟩ := Hlty
    refine ⟨OptsM.ok_withLogger o _ Hok.1 ⟨_, lc, rfl, rfl⟩, ?_, Hok.2.1, ?_⟩
    · simp only []; exact HP.2.2.2.1
    · simp only []; exact HP.2.2.2.2
  icases Hres with ⟨%Herr, %γv, %γd, %i0, Hown, Hhalf, Hgq, Hclh, Hwr, #Hdb, #Hdbfile, HY⟩
  subst Herr
  -- (#92 landing 2a-bis, B4 (b)) the options `Open` gave back, kept for the defragmentation (`defragFldPre`)
  icases Hboc with ⟨%xo, %hxo, Hboc⟩
  imod optsAtSy_keep bo _ xo _ hxo $$ [Hboc] with ⟨%ob, #Hbob, %Hob⟩
  · isplitl [Hboc]
    · iexact Hboc
    ipureintro
    obtain ⟨lc, rfl⟩ := Hlty
    refine ⟨OptsM.ok_withLogger o _ Hok.1 ⟨_, lc, rfl, rfl⟩, ?_, Hok.2.1⟩
    simp only []; exact HP.2.2.2.1
  ihave #Hlgo : (⌜ob.logger = GoInterface.nil⌝ ∨ boltLogger ob.logger) $$ []
  · iright; rw [Hob.2]; iexact Hl
  ihave %hnsd : ⌜γv.ns = dbNs cfg.Path'⌝ $$ []
  · iunfold dbFile at Hdbfile; iexact Hdbfile
  ihave Hmk := Hmk $$ %i0
  wp_auto
  -- the backend's structure
  wp_apply wp_map_make1 (K := w64) (V := Loc) as %m Hm
  wp_apply wp_map_make1 (K := w64) (V := Loc) as %cm Hcm
  try wp_auto
  wp_apply chan.wp_make1 (V := Unit) as %sc %γsc ⟨#Hscc, %-, Hsco⟩
  wp_apply chan.wp_make1 (V := Unit) as %dc %γdc ⟨#Hdcc, %-, Hdco⟩
  iStructNamed «$r0»
  iStructNamedPrefix «$v5» "r"
  iStructNamedPrefix rbaseReadTx "r"
  iStructNamedPrefix rbuf "b"
  iStructNamedPrefix txReadBufferCache "c"
  ipersist readTx
  ipersist batchLimit
  ipersist lg
  ipersist batchInterval
  ipersist stopc
  ipersist donec
  ipersist rtxMu
  -- (#92 landing 2a-bis, B4 (b)) `b.nonBlockingDefrag` and `b.bopts`, never written after: `defragFldPre`
  ipersist nonBlockingDefrag
  ipersist bopts
  -- (#92 landing 2b-3 stage 3b) at the mode's sync bit: crash mode's options sync (`hsy`)
  ihave #Hbob' : bbolt.optsAtNoErrS bo DFrac.discard ob (md.at i0).tagOf.isSome $$ []
  · iapply (optsAtNoErrS_weak bo DFrac.discard ob _ _ (fun h => by rw [hsy i0 h]; rfl)) $$ Hbob
  ihave #Hdfp := defragFldPre_intro «$r0_ptr» bo _ ob _ Hob.1 $$ nonBlockingDefrag bopts Hbob' Hlgo
  -- the metrics
  imod inv_alloc (bN.@"metrics") ⊤ iprop(∃ (a c d e : w64), bF go!"size" «$r0_ptr» ↦ a ∗
      bF go!"sizeInUse" «$r0_ptr» ↦ c ∗ bF go!"commits" «$r0_ptr» ↦ d ∗
      bF go!"openReadTxN" «$r0_ptr» ↦ e) $$ [size sizeInUse commits openReadTxN] with #Hmi
  · inext
    iexists _, _, _, _
    iframe
  ihave #Hmi' : metricsInv «$r0_ptr» $$ []
  · unfold metricsInv; iexact Hmi
  -- `b.mu`'s guard and a reader's slot
  -- (#92 landing 2a; 2a-bis B1) `b.db`: three quarters to `b.mu`'s guard, a quarter to `defragMu`'s resource
  -- (`defragRes`, initialized with the backend's names: `backend_initGuardedInH`); the guard's quarter of the
  -- current generation, an eighth each
  ihave Hdb2 : bF go!"db" «$r0_ptr» ↦{DFrac.own (bmQ 1 + (1 : Qp).half.half)} db $$ [db]
  · rw [bmQ_one_quarter]; iexact db
  icases (typedPointsto_frac_add _ db (bmQ 1) (1 : Qp).half.half).1 $$ Hdb2 with ⟨Hdbg, Hdbs⟩
  ihave Hgq2 : genCurAt γv ((1 : Qp).half.half.half + (1 : Qp).half.half.half) db $$ [Hgq]
  · rw [eighth_add_eighth]; iexact Hgq
  icases (genCurAt_split γv (1 : Qp).half.half.half (1 : Qp).half.half.half db).1 $$ Hgq2 with ⟨Hgq, Hdfg⟩
  imod sync.init_RWMutex (bmGuard γv «$r0_ptr») (E := ⊤)
    (bF go!"mu" «$r0_ptr») (HPfrac := bmGuard_fractional γv _) $$ [Hdbg Hgq] mu with Hmus
  · inext; unfold bmGuard; iexists db; iframe Hdbg Hgq
  icases rep_guard _ actualMaxReaders_pos' _ _ $$ Hmus with ⟨Hmus, #Hmug⟩
  icases bm_slots_split «$r0_ptr» γv $$ Hmus with ⟨Hmu1, Hbmus⟩
  -- `readTx.mu`, at the protocol level
  imod sync.rwmutex.init_RWMutex (E := ⊤) (nroot.@"rw") (rmuOf (baseOf «$v5_ptr»)) $$ rmu
    with ⟨%γrw, #Hrw, Hst, Hrtoks⟩
  ihave #Hbc : beginCtx «$r0_ptr» $$ []
  · unfold beginCtx
    iexists lg
    iframe #
  -- `b.batchTx = newBatchTxBuffered(b)`
  wp_apply (hNew «$r0_ptr» «$v5_ptr» db cfg.BatchLimit' γrw γv γd D) $$ [hooks rtx Hst Hmu1 Hown Hwr Htok]
    as %t ⟨%wtx, %rtx, Hmx, Htxf, Hpend, Hdel, Hwb, #Hbe, hooks, rtx, Hst, Hmu1, Hown, Hwtx, #Hwdb,
      Hlive, Hrdr, #Hrdb⟩
  · iframe
    iframe #
    ipureintro
    rw [← HP.2.1]; exact HP.1.1.2.1
  try wp_auto
  ipersist batchTx
  ipersist hooks
  -- the backend's invariants
  imod backend_initGIn P W Pk K cfg.Hooks' «$r0_ptr» t «$v5_ptr» «$v3_ptr» «$v2_ptr» db lg wtx rtx m cm γv γd
    cfg.Path'
    γrw D sc dc γsc γdc HP.1 (ReceiptBoundLe.le (2 ^ 60)) (md.at i0) (Cs i0 γv) Pr Hk
    (fun γ g gd hγ => by
      have hns : γ.db.ns = dbNs cfg.Path' := by rw [hγ]; exact hnsd
      rw [← hγ]; exact hmk i0 γ g gd hns) $$ [Hmk Hmu1 Hbmus Hmx Htxf Hpend Hdel Hwb txPostLockInsideApplyHook Hown
      Hhalf Hwtx Hst Hrtoks rtx Hlive Hrdr rtxWg «$v2» btxBuffer bbufVersion Hm rbuckets Hcm «$v3» cmu
      cbuf cbufVersion Hsco Hdco safeRangeDeleteMu defragMu Hdbs Hdfg Hclh]
    with ⟨%γ, %Hγd, #Hbfile, Hpost, #Hstop, Hdcp, Hrtok, Hopnr, Husedr, #Htag0, #Hcmt⟩
  · rw [HP.2.1]
    iframe
    iframe #
  -- (G1 (β)) `run` at the mode's tag
  iunfold newPostKMIn at Hpost
  icases Hpost with ⟨#HbS, Hpost⟩
  ihave #Hb := isBackendS_isBackend γ P (W γ) (Pk γ) (Pk γ) iprop(True) «$r0_ptr» (Pr γ) $$ HbS
  -- `go b.run()`
  -- (2026-11-06, `notes/begin-tok-plan.md`) the fork's fresh token comes back to the creator; `run`
  -- exits with one (`CommitAndStop`'s)
  wp_apply wp_fork_tok_self $$ [Hdcp Hrtok Hopnr Husedr] as Htok
  · wp_apply (hRun γ P (W γ) (Pk γ) (Pr γ) «$r0_ptr» sc dc γsc γdc 0 cfg.BatchInterval' (md.at i0).tagOf) $$
      [Hdcp Hrtok Hopnr Husedr] as Htok
    · iframe
      iframe #
    iframe Htok
    itrivial
  iapply HΦ
  ileft
  iexists «$r0_ptr», γ, i0
  isplitr
  · ipureintro; rfl
  isplitl [Hpost]
  · unfold newPostKMIn
    iframe HbS
    iexact Hpost
  iframe Hbfile Htok Hcmt
  isplitr [HY]
  · unfold hooksAt
    iexact hooks
  · rw [Hγd]; iexact HY

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- (G1 (β)) The plain `Open` (`kvGlue_Open`) in the core's form: the options' sync fields dropped, the commit
invariant's other half (`dbHalf`), the plain tag (no inode fact). -/
private theorem bbolt.kvGlue_OpenP
    (h : bbolt.Open.spec (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (cfg : BackendConfig) (D : backend.Data) :
  ∀ (mode : w32) (opts : Loc) (dq : DFrac) (o : backend.OptsM), mode &&& W32 0o600 = W32 0o600 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ backend.fileHolds cfg.Path' D ∗
      backend.optsAtS opts dq o cfg.UnsafeNoFsync' cfg.UnsafeNoFsync' ∗ ⌜o.ok ∧ o.noErr⌝ ∗
      (⌜o.logger = GoInterface.nil⌝ ∨ backend.boltLogger o.logger) }}
    (App (App (App (Val (@! go_etcd_io.bbolt.Open)) (Val #cfg.Path')) (Val #mode)) (Val #opts))
  {{ (db : Loc) (err : GoInterface), RET (PairV #db #err);
      (∃ x : w64, ⌜sint.Z x ≤ 0xFFFFFFFFFFFF⌝ ∗ backend.optsAtSy opts dq { o with initialMmapSize := x } (!cfg.UnsafeNoFsync')) ∗
      ⌜err = GoInterface.nil⌝ ∗ ∃ (γv : VDB) (γ : DBNames) (i0 : Fs.Ino), ownDBN db γv γ D ∗
        (dbHalf γv D ∗ ∃ i : Fs.Ino, inoCur γv (1 : Qp).half.half i) ∗
        genCurAt γv (1 : Qp).half.half db ∗ onFs (bbolt.boltCloserQ γ (1 : Qp).half) ∗
        wrTok γ ∗ isDB db γ ∗ dbFile db γv cfg.Path' ∗ (bPath γv cfg.Path' ∗
        (⌜cfg.UnsafeNoFsync' = false⌝ -∗ dbOptsV γv)) }} := by
  intro mode opts dq o hpm
  iintro %Φ ⟨#Hpkg, Hf, Hbo, %Hok, #Hlog⟩ HΦ
  wp_apply (bbolt.kvGlue_Open h cfg.Path' mode opts dq o cfg.UnsafeNoFsync' D hpm) $$ [$Hpkg $Hf $Hbo $Hlog]
    as %db %err ⟨Hbo, %He, %γv, %γ, Hsy, Hown, Hhalf, Hiq, Hgq, Hclh, Hwr, #Hdb, #Hdbf, Hbp⟩
  · ipureintro; exact Hok
  iapply HΦ
  iframe Hbo
  isplitr
  · ipureintro; exact He
  iexists γv, γ, 0
  iframe Hown Hgq Hclh Hwr Hdb Hdbf Hbp Hsy Hiq
  unfold dbHalf; iexists γ; iexact Hhalf

open Iris.Std in
/-- An update over any mask `E` opened from `⊤` (as bbolt's `fupd_open_maskE`, internal to bbolt). -/
private theorem kvGlue_fupd_open (E : CoPset) (P : IProp GF) :
    (|={E, ∅}=> P) ⊢ |={⊤, (⊤ : CoPset) \ E}=> P := by
  have h := fupd_mask_frame_right (P := P) (E1 := E) (E2 := ∅)
    (Ef := (⊤ : CoPset) \ E) LawfulSet.disjoint_diff_right
  rwa [LawfulSet.subset_union_diff (s₁ := E) (s₂ := (⊤ : CoPset)) (fun _ _ => CoPset.mem_full),
    LawfulSet.union_empty_left] at h

open Iris.Std in
/-- Its closing, back to `⊤`. -/
private theorem kvGlue_fupd_close (E : CoPset) (P : IProp GF) :
    (|={∅, E}=> P) ⊢ |={(⊤ : CoPset) \ E, ⊤}=> P := by
  have h := fupd_mask_frame_right (P := P) (E1 := ∅) (E2 := E)
    (Ef := (⊤ : CoPset) \ E) LawfulSet.disjoint_empty_left
  rwa [LawfulSet.union_empty_left, LawfulSet.subset_union_diff (s₁ := E) (s₂ := (⊤ : CoPset))
    (fun _ _ => CoPset.mem_full)] at h

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- (G1 (β)) bbolt's crash-mode `Open` (W6; `Open.spec` at the holder `inv N qo r`, #88 B7′; hNS H7, N4: the name
absent or a file, the claim at a name set `N ∋ b`, a share `qo` outside the update) in the core's form: the directory's
side of the name (`nameDirF`), the caller's part of the claim (`osCrOwn`), the caller's atomic update over its share
of the claim, the file as a crash leaves it (`openFileC`) and the payload, and the closing wand to `Qo`; the
handoff's token allocated first, and at bbolt's commit point the record, with the client's payload, put in the
handoff invariant (`recInv`) at the inode the outcome names, and the caller's update committed. -/
private theorem bbolt.kvGlue_OpenC
    (h : bbolt.Open.spec (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (path : GoString) (u : Bool) (hu : u = false)
    (D : backend.Data) (KB : backend.Data → backend.Data → IProp GF)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) (P : backend.BParams) (W Pk : backend.BNames → IProp GF)
    (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) (gic gout γt gq : GName)
    (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (Z : IProp GF) :
  ∀ (mode : w32) (opts : Loc) (dq : DFrac) (o : backend.OptsM), mode &&& W32 0o600 = W32 0o600 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗
      (onFs iprop(∃ (j : Fs.Ino) (b : GoString) (N : Fs.NameSet) (hn : Fs.NamesH) (qo : Option Qp) (r : Qp),
          ⌜N.Mem b ∧ osCrSplit hn b qo r ∧ ∀ J, hn.cur !! b ≠ some (.dir J)⌝ ∗
          nameDirF path j b ∗ osCrOwn j N b hn qo ∗
          osAUnc iprop(osNames j N (DFrac.own r) hn ∗ bbolt.openFileC hn b D ∗ KB D D)
            (fun x : Option (Nat × Nat × Fs.Ino) × Fs.Ino => iprop(⌜crIno b hn x.1 x.2⌝ ∗
              bkRecAt x.2 D KB IC Out gic gout γt gq P W Pk ∗ crOut j N b hn (DFrac.own r) x.1))
            Qc (bbolt.boltAuMaskC (dbNs path)) ∗
          (∀ x oc, ⌜crIno b hn oc x.2⌝ -∗ Qc x -∗ osCrOutO j N b hn qo oc -∗ Qo (oc, x.2))) ∗
        Z) ∗
      backend.optsAtS opts dq o u u ∗ ⌜o.ok ∧ o.noErr⌝ ∗
      (⌜o.logger = GoInterface.nil⌝ ∨ backend.boltLogger o.logger) }}
    (App (App (App (Val (@! go_etcd_io.bbolt.Open)) (Val #path)) (Val #mode)) (Val #opts))
  {{ (db : Loc) (err : GoInterface), RET (PairV #db #err);
      (∃ x : w64, ⌜sint.Z x ≤ 0xFFFFFFFFFFFF⌝ ∗ backend.optsAtSy opts dq { o with initialMmapSize := x } (!u)) ∗
      ⌜err = GoInterface.nil⌝ ∗ ∃ (γv : VDB) (γ : DBNames) (i0 : Fs.Ino), ownDBN db γv γ D ∗
        ((∃ (nm : DBNames) (gd : Gen) (gh : GName), ⌜gd.names = nm ∧ nm.ns = γv.ns⌝ ∗
          (recInv nm i0 D KB gh P W Pk IC Out gic gout γt gq ∗ ghostVar gh 1 ()) ∗
          genCur γv (1 : Qp).half (some gd) ∗ onFs iprop(bbolt.boltIno nm i0) ∗ inoCur γv (1 : Qp).half.half i0 ∗
          inoPark γv i0 gq) ∗ Z) ∗
        genCurAt γv (1 : Qp).half.half db ∗ onFs (bbolt.boltCloserQ γ (1 : Qp).half) ∗ wrTok γ ∗
        isDB db γ ∗ dbFile db γv path ∗ ((∃ oc, Qo (oc, i0)) ∗
        onFs iprop(∃ (j : Fs.Ino) (b : GoString), nameDirF path j b) ∗ inoCur γv (1 : Qp).half.half i0 ∗
        inoPark γv i0 gq) }} := by
  intro mode opts dq o hpm
  subst hu
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [onFs_none hfs]
    iintro %Φ ⟨-, ⟨H, -⟩, -⟩ HΦ
    iexfalso; iexact H
  · have h' := h
    simp only [backend.ownDB, backend.isDB, backend.boltLogger, backend.bPath,
      hfs, onFs_some hfs]
    obtain ⟨Sio, hino, hpath, hs1, hs2⟩ := nex.ok
    have hne : Fs.FsNoErr := Fs.fsNoErr_of Sio hino hpath
    iintro %Φ ⟨#Hpkg, ⟨Hnm, HZ⟩, Hbo, %Hok, #Hlog⟩ HΦ
    icases Hnm with ⟨%j, %b, %N, %hn, %qo, %r, %hpre, Hdir, Hown, Hau, Hclose⟩
    obtain ⟨hNb, hsp, hnd⟩ := hpre
    iunfold nameDirF at Hdir
    icases Hdir with ⟨%R, %d, %dqp, %qc, %hpb, #Hinv, #Hsh, Hpath, Hcp⟩
    obtain ⟨hp, hb, hfit⟩ := hpb
    subst hp
    icases optsAtS_bolt opts dq o Hok.1 Hok.2 $$ Hbo with ⟨%f, %Hok', Hbo, Hback⟩
    ihave #Hlog' : ⌜(o.toBolt false f).logger = GoInterface.nil⌝ ∨
        bbolt.boltLogger (o.toBolt false f).logger $$ []
    · icases Hlog with (%Hl | #Hl)
      · ileft; ipureintro; exact Hl
      · iright
        rw [show (o.toBolt false f).logger = o.logger from rfl]
        iexact Hl
    -- the handoff's token, then the update bbolt's `Open` takes (`Open.spec`'s at the holder `inv N qo r`; B4-R
    -- (C1′): by coinduction from the caller's, each opening passing the generation's token through)
    imod ghostVar_alloc (GF := GF) () with ⟨%gh, Hgh⟩
    ihave Hau' : osAUnc iprop(osNames j N (DFrac.own r) hn ∗ bbolt.openFileC hn b D)
        (fun x : bbolt.BoltName × Option (Nat × Nat × Fs.Ino) × Fs.Ino =>
          iprop(⌜x.1.ns = dbNs (child d b) ∧ crIno b hn x.2.1 x.2.2⌝ ∗ bbolt.boltCrashRec x.1 x.2.2 D D ∗
            crOut j N b hn (DFrac.own r) x.2.1))
        (fun x => iprop(recInv x.1 x.2.2 D KB gh P W Pk IC Out gic gout γt gq ∗
          ∃ oc', ⌜crIno b hn oc' x.2.2⌝ ∗ Qc (oc', x.2.2)))
        (bbolt.boltAuMaskC (dbNs (child d b))) $$ [Hau]
    · iapply osAUnc_coiter _ _ _ _ (bbolt.boltAuMaskC (dbNs (child d b))) $$ [] Hau
      iintro !> Hau
      unfold osAUncPre
      iintro Hnc
      ihave Hacc := osAUnc_unfold _ _ _ (bbolt.boltAuMaskC (dbNs (child d b))) $$ Hau
      unfold osAUncPre
      try dsimp only
      imod Hacc $$ Hnc with ⟨⟨Hn, Hf, HKB⟩, Hnc, Hcl⟩
      imodintro
      iframe Hn Hf Hnc
      isplit
      · -- abort: the caller's update back, with the payload
        iintro ⟨Hn, Hf⟩
        icases Hcl with ⟨Habort, -⟩
        ihave Hab := Habort $$ [Hn Hf HKB]
        · iframe Hn Hf HKB
        imod Hab with Hau
        imodintro
        iexact Hau
      · -- commit (the outcome `oc`, the file `i`): the record and the payload into the handoff invariant at `i`,
        -- the caller's update committed at `(oc, i)`
        iintro %x Hx
        rcases x with ⟨γ, oc, i⟩
        dsimp only
        icases Hx with ⟨%hg, Hrec, Hnm⟩
        obtain ⟨hns, hci⟩ := hg
        icases Hcl with ⟨-, Hcommit⟩
        imod inv_alloc (bN.@"rec") ∅ iprop((dbCrashKeepR γ i D D ∗ KB D D) ∨
            (ghostVar gh 1 () ∗ ∃ (γ' : BNames) (Hk' : Data → IProp GF) (Pr' : GMap GoString BktData → IProp GF)
              (Pkh : IProp GF), ⌜γ'.db.ns = γ.ns⌝ ∗ cmtInvKcH γ' P (W γ') (Pk γ') Pkh Pr' KB IC Out gic gout γt Hk' ∗
              inoPark γ'.db i gq) ∨
            (crashed ∗ token γt))
          $$ [Hrec HKB] with #Hri
        · inext
          ileft
          iframe HKB
          isimp only [dbCrashKeepR, onFs_some hfs]
          iexact Hrec
        imod Hcommit $$ %(oc, i) [Hnm] with HQc
        · iframe Hnm
          isplitr
          · ipureintro; exact hci
          unfold bkRecAt
          iexists γ, gh
          unfold recInv
          iexact Hri
        imodintro
        isplitr
        · unfold recInv
          iexact Hri
        iexists oc
        iframe HQc
        ipureintro; exact hci
    have h'' := h' (.inv N qo r (fun γ i => iprop(recInv γ i D KB gh P W Pk IC Out gic gout γt gq ∗
        ∃ oc', ⌜crIno b hn oc' i⌝ ∗ Qc (oc', i))))
      (dbNs (child d b)) 0 R d b dqp j qc hn mode opts dq (o.toBolt false f) D hb hpm
      (by
        dsimp only [bbolt.openPrem]
        exact ⟨hne, hNb, hnd, hsp⟩)
    dsimp only [bbolt.openHold, bbolt.openOpts, bbolt.openOut, bbolt.openGot, bbolt.openFits] at h''
    iapply wp_fupd
    wp_apply h''
      $$ [$Hpkg $Hinv $Hsh $Hpath $Hcp $Hbo $Hlog' $Hown $Hau']
      as %db %err ⟨Hbo, Hpath, Hcp, %oc, Ho, Hres⟩
    · iframe %Hok'
      ipureintro; exact dbNs_osN _
    icases Hres with (⟨%He, %γ, %i, %hg, #Hdb, #Hino, ⟨Hst, Hcl, Hwr, -, ⟨#Hri, %oc', %hci', HQc⟩⟩⟩ | %Hbad)
    rotate_left
    · exact (Hbad.2 hnd).elim (absurd hne) (absurd hfit)
    obtain ⟨hns, hl0, hci, hpth⟩ := hg
    ihave HQo := Hclose $$ %(oc', i) %oc %hci HQc Ho
    ihave Hbo := Hback $$ Hbo
    imod vdb_alloc db γ D i (by rw [hpth]; exact hns) $$ [Hdb Hst Hino Hcl] with ⟨%γv, %gd, %hv, Hown, Hc2, Hgq, Hi2, Hi4, #Ha, Hclh⟩
    · iframe Hdb Hst Hino Hcl
      ipureintro; exact hl0
    obtain ⟨hv1, hv2, hv3, hv4, hv5⟩ := hv
    -- (#92 landing 2b-2 stage 1) the opener's quarter parked at `i` against the mode's token name `gq` (`inoPark`),
    -- code's for `newOutM`, the commit invariant's
    icases (inoCur_split_half γv (1 : Qp).half i).1 $$ Hi2 with ⟨Hi2, HiP⟩
    imod inoPark_alloc γv i gq ⊤ $$ HiP with #Htg
    imodintro
    iapply HΦ
    simp only [Bool.not_false]
    iframe Hbo
    isplitr
    · ipureintro; exact He
    iexists γv, γ, i
    iframe Hown Hgq Hclh Hdb
    isplitl [Hgh HZ Hc2 Hi4]
    · iframe HZ
      iexists γ, gd, gh
      iframe Hri Hgh Hc2 Hino Hi4 Htg
      ipureintro; exact ⟨hv3, hv1.symm⟩
    unfold wrTok dbFile
    isplitl [Hwr]
    · rw [onFs_some hfs]; iexact Hwr
    isplitr
    · ipureintro; rw [hv1]; exact hns
    isplitl [HQo]
    · iexists oc; iexact HQo
    iframe Hi2 Htg
    iexists j, b
    unfold nameDirF
    iexists R, d, dqp, qc
    iframe Hinv Hsh Hpath Hcp
    ipureintro; exact ⟨rfl, hb, hfit⟩

/-- (I-B, W06) Proof of `backend.newBackend.specIn` preserving idle `rbOwnIn` (`newPostKMIn`). -/
theorem backend.newBackend.wp_proofIn
    (hLog : backend.newBoltLoggerZap.spec (GF := GF) (hG := hG))
    (hMmap : backend.BackendConfig.mmapSize.spec (GF := GF) (hG := hG))
    (hNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hPanic : zap.Logger.Panic.spec (GF := GF) (hG := hG))
    (hNew : backend.newBatchTxBuffered.spec (GF := GF) (hG := hG))
    (hRun : backend.backend.run.spec (GF := GF) (hG := hG))
    (hOpen :
      bbolt.Open.spec (GF := GF) (hG := hG)) :
    backend.newBackend.specIn (GF := GF) (hG := hG) := by
  intro _ _ cfg P D W Pk K md Qc Qo Pr Hk
  cases md with
  | plain =>
    simp only [newFileM, newOutM]
    iintro %Φ Hpre HΦ
    iapply (backend.newBackend.wp_proofCore hLog hMmap hNop hStr hErr hPanic hNew hRun cfg P D W Pk K .plain
      (fileHolds cfg.Path' D)
      (fun _ γd => iprop(bPath γd cfg.Path' ∗ (⌜cfg.UnsafeNoFsync' = false⌝ -∗ dbOptsV γd)))
      (fun _ γd => iprop(dbHalf γd D ∗ ∃ i : Fs.Ino, inoCur γd (1 : Qp).half.half i)) Pr Hk
      (bbolt.kvGlue_OpenP hOpen cfg D)
      (fun _ γ _ gd0 _ => by
        simp only [BModeF.at, dmFresh, BMode.tagOf, Option.isNone_none, ↓reduceIte]
        iintro ⟨⟨Hh, %i, Hq⟩, Hf, -, -, -, Hown⟩
        iapply cmt_alloc_plain γ P (W γ) (Pk γ) D gd0 i (Hk γ) (Pr γ)
        iframe Hh Hf Hown Hq) (fun _ h => by simp [BModeF.at, BMode.tagOf] at h)) $$ Hpre
    inext
    iintro %r Hr
    iapply HΦ
    icases Hr with (⟨%b, %γ, %i0, %Hr, Hpost, Hh, Hbf, Ht, -, Hsy⟩ | Hbad)
    · ileft
      iexists b, γ, i0
      iframe Hh Hbf Ht Hpost
      isplitr
      · ipureintro; exact Hr
      iexact Hsy
    · iright; iexact Hbad
  | crash KB IC Out gic gout γt gq hh hKBt =>
    simp only [newFileM, newOutM]
    iintro %Φ ⟨#Hpkg, #Hzl, ⟨%hu, Hau, #Hks, #Hsy, #Hsp, #Hso⟩, %HP, #Hhk, #Hvoff, Hmk, Htok⟩ HΦ
    iapply (backend.newBackend.wp_proofCore hLog hMmap hNop hStr hErr hPanic hNew hRun cfg P D W Pk K
      (BModeF.crash KB IC Out gic gout γt gq hh hKBt) _ _ _ Pr Hk
      (bbolt.kvGlue_OpenC hOpen cfg.Path' cfg.UnsafeNoFsync' hu D KB hKBt P W Pk IC Out gic gout γt gq Qc Qo
        iprop(kbStepI KB IC ∗ kbSyncI KB Out ∗ savedPredOwn gic DFrac.discard (fun p : Data × Data => IC p.1 p.2) ∗
        savedPredOwn gout DFrac.discard Out))
      (fun i0 γ g gd0 hns => by
        simp only [kbIcMR, BModeF.at, BMode.gicOr, BMode.goutOr, dmFresh, BMode.tagOf, Option.isNone_some,
          Bool.false_eq_true, ↓reduceIte]
        iintro ⟨⟨⟨%nm, %gd, %gh, %hgd, ⟨#Hri, Hgh⟩, Hgc, Hino, Hiq, #Htg⟩, #Hks', #Hsy', #Hsp', #Hso'⟩, Hf, ⟨%Last, %hLt, HL, #Hlaw⟩, #Hg, #Hgo, Hown⟩
        ihave #Hlaw' := Hlaw $$ %(⟨cfg.Path', hns⟩ : ∃ p : GoString, γ.db.ns = dbNs p)
        iapply fupd_alloc_frame (cmt_alloc_crash_last γ P W Pk D i0 KB IC Out gic gout γt gq hKBt gh nm gd hgd.1 hgd.2 (Pr γ) (Hk γ))
        isplitr [Hown]
        rotate_left
        · iexact Hown
        iframe Hri Hgh Hgc Hino Hiq Htg Hks' Hsy' Hsp' Hso' Hg Hgo
        isplitl [HL]
        · iexists Last
          isplitr
          · ipureintro; exact hLt
          isplitl [HL]
          · iexact HL
          iexact Hlaw'
        iexact Hf) (fun _ _ => hu)) $$ [Hau Hmk Htok]
    · iframe Hpkg Hzl Hau Hhk Hvoff Hmk Htok Hks Hsy Hsp Hso
      ipureintro; exact HP
    inext
    iintro %r Hr
    iapply HΦ
    icases Hr with (⟨%b, %γ, %i0, %Hr, Hpost, Hh, Hbf, Ht, #Hcm, HQo⟩ | Hbad)
    · ileft
      iexists b, γ, i0
      iframe Hh Hbf Ht Hpost
      isplitr
      · ipureintro; exact Hr
      simp only [BModeF.at, cmtInvM]
      iframe Hcm
      iexact HQo
    · iright; iexact Hbad

/-- `newBackend`, in either mode (G1 (β), 2026-11-29: one spec, generic in the mode): derived from
`wp_proofIn` via `newPostKMIn_to_KM`. -/
theorem backend.newBackend.wp_proof
    (hLog : backend.newBoltLoggerZap.spec (GF := GF) (hG := hG))
    (hMmap : backend.BackendConfig.mmapSize.spec (GF := GF) (hG := hG))
    (hNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hPanic : zap.Logger.Panic.spec (GF := GF) (hG := hG))
    (hNew : backend.newBatchTxBuffered.spec (GF := GF) (hG := hG))
    (hRun : backend.backend.run.spec (GF := GF) (hG := hG))
    (hOpen : bbolt.Open.spec (GF := GF) (hG := hG)) :
    backend.newBackend.spec (GF := GF) (hG := hG) := by
  intro _ _ cfg P D W Pk K md Qc Qo Pr Hk
  iintro %Φ Hpre HΦ
  iapply (backend.newBackend.wp_proofIn hLog hMmap hNop hStr hErr hPanic hNew hRun hOpen
      cfg P D W Pk K md Qc Qo Pr Hk) $$ Hpre
  inext
  iintro %r Hr
  iapply HΦ
  icases Hr with (⟨%b, %γ, %i0, %Hr, Hpost, Hrest⟩ | Hbad)
  · ileft
    iexists b, γ, i0
    iframe Hrest
    isplitr; · ipureintro; exact Hr
    iapply (newPostKMIn_to_KM γ P W Pk K b D (md.at i0).tagOf Pr Hk) $$ Hpost
  · iright; iexact Hbad

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The hook returns `Pkh` while the timer and the idle batch use `Pk`. -/
theorem backend.newBackend.wp_proofCoreGH
    (hLog : backend.newBoltLoggerZap.spec (GF := GF) (hG := hG))
    (hMmap : backend.BackendConfig.mmapSize.spec (GF := GF) (hG := hG))
    (hNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hPanic : zap.Logger.Panic.spec (GF := GF) (hG := hG))
    (hNew : backend.newBatchTxBuffered.spec (GF := GF) (hG := hG))
    (hRun : backend.backend.run.specG (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (G : BNames → Data → IProp GF)
    (cfg : BackendConfig) (P : BParams)
    (D : Data) (W Pk Pkh K : BNames → IProp GF)
    (md : BModeF HasLC.hasLC GF) (X : IProp GF) (Y Cs : Fs.Ino → VDB → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (hOpen : ∀ (mode : w32) (opts : Loc) (dq : DFrac) (o : backend.OptsM), mode &&& W32 0o600 = W32 0o600 →
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ X ∗
          backend.optsAtS opts dq o cfg.UnsafeNoFsync' cfg.UnsafeNoFsync' ∗ ⌜o.ok ∧ o.noErr⌝ ∗
          (⌜o.logger = GoInterface.nil⌝ ∨ backend.boltLogger o.logger) }}
        (App (App (App (Val (@! go_etcd_io.bbolt.Open)) (Val #cfg.Path')) (Val #mode)) (Val #opts))
      {{ (db : Loc) (err : GoInterface), RET (PairV #db #err);
          (∃ x : w64, ⌜sint.Z x ≤ 0xFFFFFFFFFFFF⌝ ∗ backend.optsAtSy opts dq { o with initialMmapSize := x } (!cfg.UnsafeNoFsync')) ∗
          ⌜err = GoInterface.nil⌝ ∗ ∃ (γv : VDB) (γ : DBNames) (i0 : Fs.Ino), ownDBN db γv γ D ∗ Cs i0 γv ∗
            genCurAt γv (1 : Qp).half.half db ∗ onFs (bbolt.boltCloserQ γ (1 : Qp).half) ∗ wrTok γ ∗ isDB db γ ∗
            dbFile db γv cfg.Path' ∗ Y i0 γv }})
    (K0 : BNames → IProp GF) (Seed : Fs.Ino → BNames → IProp GF)
    (hmk : ∀ (i0 : Fs.Ino) (γ : BNames) (g : GName) (gd : Gen), γ.db.ns = dbNs cfg.Path' →
      (Cs i0 γ.db ∗ cmtFresh γ P D ∗
      Seed i0 γ ∗
      bModeGic γ ((md.at i0).gicOr g) ∗ bModeGout γ ((md.at i0).goutOr g) ∗ dmFresh γ (md.at i0) gd) ∗ K0 γ ⊢
        |={⊤}=> ((cmtInvMH γ P (W γ) (Pk γ) (Pkh γ) (Pr γ) (md.at i0) (Hk γ) ∗ genCur γ.db (1 : Qp).half.half (some gd)) ∗ K γ))
    (hrel : ∀ γ, Pkh γ ⊢ Pk γ)
    (hsy : ∀ i0 : Fs.Ino, (md.at i0).tagOf.isSome = true → cfg.UnsafeNoFsync' = false) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      zapLoggerOrNil cfg.Logger' ∗ X ∗
      ⌜P.WfAt D ∧ P.limit = cfg.BatchLimit' ∧ cfg.Mlock' = false ∧ cfg.Timeout' = W64 0 ∧
        sint.Z cfg.MmapSize' ≤ 0xFFFFFFFFFFFF⌝ ∗
      hooksOkGH G P W Pk Pkh cfg.Hooks' Pr Hk ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K0 γ ∗
        Seed i0 γ ∗ Pr γ (rbData P D) ∗ G γ D ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
      threadTok }}
    (App (Val (@! newBackend)) (Val #cfg))
  {{ (r : val), RET r; (∃ (b : Loc) (γ : BNames) (i0 : Fs.Ino), ⌜r = #b⌝ ∗
        newPostKMGInH G γ P W Pk Pkh K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b cfg.Hooks' ∗ bFile γ cfg.Path' ∗ threadTok ∗
        cmtInvMH γ P (W γ) (Pk γ) (Pkh γ) (Pr γ) (md.at i0) (Hk γ) ∗ Y i0 γ.db) ∨
      ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝ }} := by
  wp_start as ⟨#Hzl, Hfile, %HP, #Hhk, #Hvoff, Hmk, Htok⟩
  ihave #Hboo : (boltOpenOptionsOk : IProp GF) $$ []
  · ihave Hbi : (go_etcd_io.etcd.server.v3.storage.backend.backendInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    icases Hbi with ⟨-, -, -, -, #H, -⟩
    iexact H
  iunfold boltOpenOptionsOk at Hboo
  icases Hboo with ⟨%p, #Hgp, %o0, #Ho0, %Hok0⟩
  ihave %Hpnn := optsAt_nonnull p DFrac.discard o0 $$ Ho0
  wp_auto
  obtain ⟨bo, rfl⟩ : ∃ bo, bo = «$r0_ptr» := ⟨_, rfl⟩
  ihave Hbo := optsAt_zero bo $$ «$r0»
  wp_join iprop(bopts_ptr ↦ bo ∗ ∃ o : OptsM, optsAt bo (DFrac.own 1) o ∗
      ⌜o.ok ∧ o.noFreelistSync = true ∧ o.timeout = W64 0⌝) with [Hbo bopts]
    as ⟨bopts, %o, Hbo, %Hok⟩
  · exfalso; simp_all
  · wp_apply (wp_optsLoad p DFrac.discard o0) as %v1 ⟨-, %hv1⟩
    · iexact Ho0
    wp_apply_core (wp_optsStore bo optsZero o0 v1 hv1) $$ [$Hbo]
    iintro Hbo
    wp_auto
    isplitr
    · ipureintro; rfl
    iframe bopts
    iexists o0
    iframe
    ipureintro; exact Hok0
  wp_join iprop(∃ lg : Loc, bcfg_ptr ↦ ({ cfg with Logger' := lg } : BackendConfig) ∗
    zapLoggerOk lg) with [bcfg] as ⟨%lg, bcfg, #Hlz⟩
  · wp_apply hNop as %l #Hlz
    isplitr
    · ipureintro; rfl
    iexists l
    iframe
    iexact Hlz
  · ihave #Hok := zapLoggerOrNil_ok _ (by simp_all) $$ Hzl
    iexists cfg.Logger'
    iframe
    iexact Hok
  wp_apply (hMmap bcfg_ptr _) $$ [$bcfg] as bcfg
  icases optsAt_initialMmapSize bo o $$ Hbo with ⟨%x1, Hf, Hback⟩
  wp_auto
  ihave Hbo := Hback $$ Hf
  icases optsAt_freelist bo _ $$ Hbo with ⟨%x2, Hf, Hback⟩
  wp_auto
  ihave Hbo := Hback $$ Hf
  icases optsAt_noSyncS bo _ $$ Hbo with ⟨%x3, Hf, Hback⟩
  wp_auto
  ihave Hbo := Hback $$ Hf
  icases Hbo with ⟨%g3, Hbo⟩
  icases optsAtS_noGrowSync bo _ _ _ $$ Hbo with ⟨%x4, Hf, Hback⟩
  wp_auto
  ihave Hbo := Hback $$ Hf
  icases optsAtS_mlock bo _ _ _ $$ Hbo with ⟨%x5, Hf, Hback⟩
  wp_auto
  ihave Hbo := Hback $$ [Hf]
  · simp only [HP.2.2.1]; iexact Hf
  wp_apply (hLog _) as %l ⟨#Hl, %Hlty⟩
  · iexact Hlz
  icases optsAtS_logger bo _ _ _ $$ Hbo with ⟨Hf, Hback⟩
  wp_auto
  ihave Hbo := Hback $$ Hf
  icases optsAtS_timeout bo _ _ _ $$ Hbo with ⟨%x6, Hf, Hback⟩
  wp_auto
  ihave Hbo := Hback $$ Hf
  wp_apply (hOpen (W32 384) bo (DFrac.own 1) _ (by decide)) $$ [$Hfile $Hbo]
    as %db %err ⟨Hboc, Hres⟩
  · iframe #
    ipureintro
    obtain ⟨lc, rfl⟩ := Hlty
    refine ⟨OptsM.ok_withLogger o _ Hok.1 ⟨_, lc, rfl, rfl⟩, ?_, Hok.2.1, ?_⟩
    · simp only []; exact HP.2.2.2.1
    · simp only []; exact HP.2.2.2.2
  icases Hres with ⟨%Herr, %γv, %γd, %i0, Hown, Hhalf, Hgq, Hclh, Hwr, #Hdb, #Hdbfile, HY⟩
  subst Herr
  -- (#92 landing 2a-bis, B4 (b)) the options `Open` gave back, kept for the defragmentation (`defragFldPre`)
  icases Hboc with ⟨%xo, %hxo, Hboc⟩
  imod optsAtSy_keep bo _ xo _ hxo $$ [Hboc] with ⟨%ob, #Hbob, %Hob⟩
  · isplitl [Hboc]
    · iexact Hboc
    ipureintro
    obtain ⟨lc, rfl⟩ := Hlty
    refine ⟨OptsM.ok_withLogger o _ Hok.1 ⟨_, lc, rfl, rfl⟩, ?_, Hok.2.1⟩
    simp only []; exact HP.2.2.2.1
  ihave #Hlgo : (⌜ob.logger = GoInterface.nil⌝ ∨ boltLogger ob.logger) $$ []
  · iright; rw [Hob.2]; iexact Hl
  ihave %hnsd : ⌜γv.ns = dbNs cfg.Path'⌝ $$ []
  · iunfold dbFile at Hdbfile; iexact Hdbfile
  ihave Hmk := Hmk $$ %i0
  wp_auto
  wp_apply wp_map_make1 (K := w64) (V := Loc) as %m Hm
  wp_apply wp_map_make1 (K := w64) (V := Loc) as %cm Hcm
  try wp_auto
  wp_apply chan.wp_make1 (V := Unit) as %sc %γsc ⟨#Hscc, %-, Hsco⟩
  wp_apply chan.wp_make1 (V := Unit) as %dc %γdc ⟨#Hdcc, %-, Hdco⟩
  iStructNamed «$r0»
  iStructNamedPrefix «$v5» "r"
  iStructNamedPrefix rbaseReadTx "r"
  iStructNamedPrefix rbuf "b"
  iStructNamedPrefix txReadBufferCache "c"
  ipersist readTx
  ipersist batchLimit
  ipersist lg
  ipersist batchInterval
  ipersist stopc
  ipersist donec
  ipersist rtxMu
  -- (#92 landing 2a-bis, B4 (b)) `b.nonBlockingDefrag` and `b.bopts`, never written after: `defragFldPre`
  ipersist nonBlockingDefrag
  ipersist bopts
  -- (#92 landing 2b-3 stage 3b) at the mode's sync bit: crash mode's options sync (`hsy`)
  ihave #Hbob' : bbolt.optsAtNoErrS bo DFrac.discard ob (md.at i0).tagOf.isSome $$ []
  · iapply (optsAtNoErrS_weak bo DFrac.discard ob _ _ (fun h => by rw [hsy i0 h]; rfl)) $$ Hbob
  ihave #Hdfp := defragFldPre_intro «$r0_ptr» bo _ ob _ Hob.1 $$ nonBlockingDefrag bopts Hbob' Hlgo
  imod inv_alloc (bN.@"metrics") ⊤ iprop(∃ (a c d e : w64), bF go!"size" «$r0_ptr» ↦ a ∗
      bF go!"sizeInUse" «$r0_ptr» ↦ c ∗ bF go!"commits" «$r0_ptr» ↦ d ∗
      bF go!"openReadTxN" «$r0_ptr» ↦ e) $$ [size sizeInUse commits openReadTxN] with #Hmi
  · inext
    iexists _, _, _, _
    iframe
  ihave #Hmi' : metricsInv «$r0_ptr» $$ []
  · unfold metricsInv; iexact Hmi
  -- (#92 landing 2a; 2a-bis B1) `b.db`: three quarters to `b.mu`'s guard, a quarter to `defragMu`'s resource
  -- (`defragRes`, initialized with the backend's names: `backend_initGuardedInH`); the guard's quarter of the
  -- current generation, an eighth each
  ihave Hdb2 : bF go!"db" «$r0_ptr» ↦{DFrac.own (bmQ 1 + (1 : Qp).half.half)} db $$ [db]
  · rw [bmQ_one_quarter]; iexact db
  icases (typedPointsto_frac_add _ db (bmQ 1) (1 : Qp).half.half).1 $$ Hdb2 with ⟨Hdbg, Hdbs⟩
  ihave Hgq2 : genCurAt γv ((1 : Qp).half.half.half + (1 : Qp).half.half.half) db $$ [Hgq]
  · rw [eighth_add_eighth]; iexact Hgq
  icases (genCurAt_split γv (1 : Qp).half.half.half (1 : Qp).half.half.half db).1 $$ Hgq2 with ⟨Hgq, Hdfg⟩
  imod sync.init_RWMutex (bmGuard γv «$r0_ptr») (E := ⊤)
    (bF go!"mu" «$r0_ptr») (HPfrac := bmGuard_fractional γv _) $$ [Hdbg Hgq] mu with Hmus
  · inext; unfold bmGuard; iexists db; iframe Hdbg Hgq
  icases rep_guard _ actualMaxReaders_pos' _ _ $$ Hmus with ⟨Hmus, #Hmug⟩
  icases bm_slots_split «$r0_ptr» γv $$ Hmus with ⟨Hmu1, Hbmus⟩
  imod sync.rwmutex.init_RWMutex (E := ⊤) (nroot.@"rw") (rmuOf (baseOf «$v5_ptr»)) $$ rmu
    with ⟨%γrw, #Hrw, Hst, Hrtoks⟩
  ihave #Hbc : beginCtx «$r0_ptr» $$ []
  · unfold beginCtx
    iexists lg
    iframe #
  wp_apply (hNew «$r0_ptr» «$v5_ptr» db cfg.BatchLimit' γrw γv γd D) $$ [hooks rtx Hst Hmu1 Hown Hwr Htok]
    as %t ⟨%wtx, %rtx, Hmx, Htxf, Hpend, Hdel, Hwb, #Hbe, hooks, rtx, Hst, Hmu1, Hown, Hwtx, #Hwdb,
      Hlive, Hrdr, #Hrdb⟩
  · iframe
    iframe #
    ipureintro
    rw [← HP.2.1]; exact HP.1.1.2.1
  try wp_auto
  ipersist batchTx
  ipersist hooks
  imod backend_initGuardedInH G P W Pk Pkh K cfg.Hooks' «$r0_ptr» t «$v5_ptr» «$v3_ptr» «$v2_ptr» db lg wtx rtx m cm γv γd
    cfg.Path'
    γrw D sc dc γsc γdc HP.1 (ReceiptBoundLe.le (2 ^ 60)) (md.at i0) (Cs i0 γv) Pr Hk hrel K0 (Seed i0)
    (fun γ g gd hγ => by
      have hns : γ.db.ns = dbNs cfg.Path' := by rw [hγ]; exact hnsd
      rw [← hγ]; exact hmk i0 γ g gd hns) $$ [Hmk Hmu1 Hbmus Hmx Htxf Hpend Hdel Hwb txPostLockInsideApplyHook Hown
      Hhalf Hwtx Hst Hrtoks rtx Hlive Hrdr rtxWg «$v2» btxBuffer bbufVersion Hm rbuckets Hcm «$v3» cmu
      cbuf cbufVersion Hsco Hdco safeRangeDeleteMu defragMu Hdbs Hdfg Hclh]
    with ⟨%γ, %Hγd, #Hbfile, Hpost, #Hstop, Hdcp, Hrtok, Hopnr, Husedr, #Htag0, #Hcmt⟩
  · rw [HP.2.1]
    iframe
    iframe #
  iunfold newPostKMGInH at Hpost
  icases Hpost with ⟨#HbS, Hpost⟩
  ihave #Hb := isBackendSG_isBackendG (G γ) γ P (W γ) (Pk γ) (Pkh γ) iprop(True) «$r0_ptr» (Pr γ) $$ HbS
  wp_apply wp_fork_tok_self $$ [Hdcp Hrtok Hopnr Husedr] as Htok
  · wp_apply (hRun (G γ) γ P (W γ) (Pk γ) (Pr γ) «$r0_ptr» sc dc γsc γdc 0 cfg.BatchInterval' (md.at i0).tagOf) $$
      [Hdcp Hrtok Hopnr Husedr] as Htok
    · iframe
      iframe #
    iframe Htok
    itrivial
  iapply HΦ
  ileft
  iexists «$r0_ptr», γ, i0
  isplitr
  · ipureintro; rfl
  isplitl [Hpost]
  · unfold newPostKMGInH
    iframe HbS
    iexact Hpost
  iframe Hbfile Htok Hcmt
  isplitr [HY]
  · unfold hooksAt
    iexact hooks
  · rw [Hγd]; iexact HY

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Specialize the held resource in `wp_proofCoreGH` to the released resource. -/
theorem backend.newBackend.wp_coreG
    (hLog : backend.newBoltLoggerZap.spec (GF := GF) (hG := hG))
    (hMmap : backend.BackendConfig.mmapSize.spec (GF := GF) (hG := hG))
    (hNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hPanic : zap.Logger.Panic.spec (GF := GF) (hG := hG))
    (hNew : backend.newBatchTxBuffered.spec (GF := GF) (hG := hG))
    (hRun : backend.backend.run.specG (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (G : BNames → Data → IProp GF)
    (cfg : BackendConfig) (P : BParams)
    (D : Data) (W Pk K : BNames → IProp GF)
    (md : BModeF HasLC.hasLC GF) (X : IProp GF) (Y Cs : Fs.Ino → VDB → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (hOpen : ∀ (mode : w32) (opts : Loc) (dq : DFrac) (o : backend.OptsM), mode &&& W32 0o600 = W32 0o600 →
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ X ∗
          backend.optsAtS opts dq o cfg.UnsafeNoFsync' cfg.UnsafeNoFsync' ∗ ⌜o.ok ∧ o.noErr⌝ ∗
          (⌜o.logger = GoInterface.nil⌝ ∨ backend.boltLogger o.logger) }}
        (App (App (App (Val (@! go_etcd_io.bbolt.Open)) (Val #cfg.Path')) (Val #mode)) (Val #opts))
      {{ (db : Loc) (err : GoInterface), RET (PairV #db #err);
          (∃ x : w64, ⌜sint.Z x ≤ 0xFFFFFFFFFFFF⌝ ∗ backend.optsAtSy opts dq { o with initialMmapSize := x } (!cfg.UnsafeNoFsync')) ∗
          ⌜err = GoInterface.nil⌝ ∗ ∃ (γv : VDB) (γ : DBNames) (i0 : Fs.Ino), ownDBN db γv γ D ∗ Cs i0 γv ∗
            genCurAt γv (1 : Qp).half.half db ∗ onFs (bbolt.boltCloserQ γ (1 : Qp).half) ∗ wrTok γ ∗ isDB db γ ∗
            dbFile db γv cfg.Path' ∗ Y i0 γv }})
    (hmk : ∀ (i0 : Fs.Ino) (γ : BNames) (g : GName) (gd : Gen), γ.db.ns = dbNs cfg.Path' →
      Cs i0 γ.db ∗ cmtFresh γ P D ∗
      kbIcMR P W Pk (md.at i0) γ D (Pr γ) (Hk γ) ∗
      bModeGic γ ((md.at i0).gicOr g) ∗ bModeGout γ ((md.at i0).goutOr g) ∗ dmFresh γ (md.at i0) gd ⊢
        |={⊤}=> (cmtInvM γ P (W γ) (Pk γ) (md.at i0) (Hk γ) (Pr γ) ∗ genCur γ.db (1 : Qp).half.half (some gd)))
    (hsy : ∀ i0 : Fs.Ino, (md.at i0).tagOf.isSome = true → cfg.UnsafeNoFsync' = false) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      zapLoggerOrNil cfg.Logger' ∗ X ∗
      ⌜P.WfAt D ∧ P.limit = cfg.BatchLimit' ∧ cfg.Mlock' = false ∧ cfg.Timeout' = W64 0 ∧
        sint.Z cfg.MmapSize' ≤ 0xFFFFFFFFFFFF⌝ ∗
      hooksOkG G P W Pk cfg.Hooks' Pr Hk ∗ ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K γ ∗
        kbIcMR P W Pk (md.at i0) γ D (Pr γ) (Hk γ) ∗ Pr γ (rbData P D) ∗ G γ D ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
      threadTok }}
    (App (Val (@! newBackend)) (Val #cfg))
  {{ (r : val), RET r; (∃ (b : Loc) (γ : BNames) (i0 : Fs.Ino), ⌜r = #b⌝ ∗
        newPostKMGIn G γ P W Pk K b D (md.at i0).tagOf Pr Hk ∗ hooksAt b cfg.Hooks' ∗ bFile γ cfg.Path' ∗ threadTok ∗
        cmtInvM γ P (W γ) (Pk γ) (md.at i0) (Hk γ) (Pr γ) ∗ Y i0 γ.db) ∨
      ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝ }} := by
  have core := backend.newBackend.wp_proofCoreGH hLog hMmap hNop hStr hErr hPanic hNew hRun
    G cfg P D W Pk Pk K md X Y Cs Pr Hk hOpen
    K (fun i0 γ => kbIcMR P W Pk (md.at i0) γ D (Pr γ) (Hk γ))
  cases md <;> exact core (fun i0 γ g gd he => fupd_alloc_frame (hmk i0 γ g gd he)) (fun _ => .rfl) hsy

/-- Allocate the crash certificate law at the resource held after the hook. -/
theorem backend.newBackend.wp_proofInGHWith
    (hLog : backend.newBoltLoggerZap.spec (GF := GF) (hG := hG))
    (hMmap : backend.BackendConfig.mmapSize.spec (GF := GF) (hG := hG))
    (hNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hPanic : zap.Logger.Panic.spec (GF := GF) (hG := hG))
    (hNew : backend.newBatchTxBuffered.spec (GF := GF) (hG := hG))
    (hRun : backend.backend.run.specG (GF := GF) (hG := hG))
    (hOpen : bbolt.Open.spec (GF := GF) (hG := hG)) :
    backend.newBackend.specInGHWith (GF := GF) (hG := hG) := by
  intro _ _ G cfg P D W Pk Pkh K md Qc Qo Pr Hk hrel K0 Seed hseed
  cases md with
  | plain =>
    simp only [newFileM, newOutMH]
    iintro %Φ Hpre HΦ
    iapply (backend.newBackend.wp_proofCoreGH hLog hMmap hNop hStr hErr hPanic hNew hRun G cfg P D W Pk Pkh K .plain
      (fileHolds cfg.Path' D)
      (fun _ γd => iprop(bPath γd cfg.Path' ∗ (⌜cfg.UnsafeNoFsync' = false⌝ -∗ dbOptsV γd)))
      (fun _ γd => iprop(dbHalf γd D ∗ ∃ i : Fs.Ino, inoCur γd (1 : Qp).half.half i)) Pr Hk
      (bbolt.kvGlue_OpenP hOpen cfg D) K0 Seed
      (fun i0 γ _ gd0 hns => by
        simp only [BModeF.at, dmFresh, BMode.tagOf, Option.isNone_none, ↓reduceIte]
        iintro ⟨⟨⟨Hh, %i, Hq⟩, Hf, Hseed, -, -, Hown⟩, HK⟩
        ihave HK := hseed i0 γ hns $$ [$HK $Hseed]
        isimp only [BModeF.at, commitHandoff] at HK
        rw [show cmtInvMH (GF := GF) γ P (W γ) (Pk γ) (Pkh γ) (Pr γ) .plain (Hk γ) =
          cmtInvM γ P (W γ) (Pk γ) .plain (Hk γ) (Pr γ) from rfl]
        iapply fupd_alloc_frame (cmt_alloc_plain γ P (W γ) (Pk γ) D gd0 i (Hk γ) (Pr γ))
        iframe Hh Hf Hown Hq HK) hrel (fun _ h => by simp [BModeF.at, BMode.tagOf] at h)) $$ Hpre
    inext
    iintro %r Hr
    iapply HΦ
    icases Hr with (⟨%b, %γ, %i0, %Hr, Hpost, Hh, Hbf, Ht, -, Hsy⟩ | Hbad)
    · ileft
      iexists b, γ, i0
      iframe Hh Hbf Ht Hpost
      isplitr
      · ipureintro; exact Hr
      iexact Hsy
    · iright; iexact Hbad
  | crash KB IC Out gic gout γt gq hh hKBt =>
    simp only [newFileM, newOutMH]
    iintro %Φ ⟨#Hpkg, #Hzl, ⟨%hu, Hau, #Hks, #Hsy, #Hsp, #Hso⟩, %HP, #Hhk, #Hvoff, Hmk, Htok⟩ HΦ
    iapply (backend.newBackend.wp_proofCoreGH hLog hMmap hNop hStr hErr hPanic hNew hRun G cfg P D W Pk Pkh K
      (BModeF.crash KB IC Out gic gout γt gq hh hKBt) _ _ _ Pr Hk
      (bbolt.kvGlue_OpenC hOpen cfg.Path' cfg.UnsafeNoFsync' hu D KB hKBt P W Pk IC Out gic gout γt gq Qc Qo
        iprop(kbStepI KB IC ∗ kbSyncI KB Out ∗ savedPredOwn gic DFrac.discard (fun p : Data × Data => IC p.1 p.2) ∗
        savedPredOwn gout DFrac.discard Out)) K0 Seed
      (fun i0 γ g gd0 hns => by
        simp only [BModeF.at, BMode.gicOr, BMode.goutOr, dmFresh, BMode.tagOf, Option.isNone_some,
          Bool.false_eq_true, ↓reduceIte]
        iintro ⟨⟨⟨⟨%nm, %gd, %gh, %hgd, ⟨#Hri, Hgh⟩, Hgc, Hino, Hiq, #Htg⟩, #Hks', #Hsy', #Hsp', #Hso'⟩,
          Hf, Hseed, #Hg, #Hgo, Hown⟩, HK⟩
        ihave Hhandoff := hseed i0 γ hns $$ [$HK $Hseed]
        isimp only [BModeF.at, commitHandoff] at Hhandoff
        icases Hhandoff with ⟨%Last, %hLt, HL, #Hlaw, Hfinish⟩
        imod cmt_alloc_crash_lastNamed γ P W Pk Pkh D i0 KB IC Out gic gout γt gq hKBt gh nm gd
          hgd.1 hgd.2 (Pr γ) (Hk γ) Last hLt $$ [Hgh Hgc Hino Hiq HL Hf] with ⟨Hinv, #Hnamed⟩
        · iframe Hri Hgh Hgc Hino Hiq Htg Hks' Hsy' Hsp' Hso' Hg Hgo HL Hlaw Hf
        imodintro
        iframe Hinv Hown
        iapply Hfinish $$ Hnamed) hrel (fun _ _ => hu)) $$ [Hau Hmk Htok]
    · iframe Hpkg Hzl Hau Hhk Hvoff Hmk Htok Hks Hsy Hsp Hso
      ipureintro; exact HP
    inext
    iintro %r Hr
    iapply HΦ
    icases Hr with (⟨%b, %γ, %i0, %Hr, Hpost, Hh, Hbf, Ht, #Hcm, HQo⟩ | Hbad)
    · ileft
      iexists b, γ, i0
      iframe Hh Hbf Ht Hpost
      isplitr
      · ipureintro; exact Hr
      simp only [BModeF.at, cmtInvMH]
      iframe Hcm
      iexact HQo
    · iright; iexact Hbad

/-- Existing callers can finish K before the allocation. -/
theorem backend.newBackend.wp_proofInGH
    (hLog : backend.newBoltLoggerZap.spec (GF := GF) (hG := hG))
    (hMmap : backend.BackendConfig.mmapSize.spec (GF := GF) (hG := hG))
    (hNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hPanic : zap.Logger.Panic.spec (GF := GF) (hG := hG))
    (hNew : backend.newBatchTxBuffered.spec (GF := GF) (hG := hG))
    (hRun : backend.backend.run.specG (GF := GF) (hG := hG))
    (hOpen : bbolt.Open.spec (GF := GF) (hG := hG)) :
    backend.newBackend.specInGH (GF := GF) (hG := hG) := by
  intro _ _ G cfg P D W Pk Pkh K md Qc Qo Pr Hk hrel
  apply backend.newBackend.wp_proofInGHWith hLog hMmap hNop hStr hErr hPanic hNew hRun hOpen
    G cfg P D W Pk Pkh K md Qc Qo Pr Hk hrel K (fun i0 γ => kbIcMRH P W Pk Pkh (md.at i0) γ D (Pr γ) (Hk γ))
  intro i0 γ hns
  cases md <;> simp only [BModeF.at, kbIcMRH, kbIcMR, commitHandoff]
  · iintro ⟨HK, -⟩; iexact HK
  iintro ⟨HK, %Last, %ht, HL, #Hlaw⟩
  ihave #Hc := Hlaw $$ %(⟨cfg.Path', hns⟩ : ∃ p : GoString, γ.db.ns = dbNs p)
  iexists Last
  iframe HL Hc
  isplitr
  · ipureintro; exact ht
  iintro -
  iexact HK

/-- Guarded twin of `backend.newBackend.wp_proofIn` returning `newPostKMGIn G`. -/
theorem backend.newBackend.wp_proofInG
    (hLog : backend.newBoltLoggerZap.spec (GF := GF) (hG := hG))
    (hMmap : backend.BackendConfig.mmapSize.spec (GF := GF) (hG := hG))
    (hNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hPanic : zap.Logger.Panic.spec (GF := GF) (hG := hG))
    (hNew : backend.newBatchTxBuffered.spec (GF := GF) (hG := hG))
    (hRun : backend.backend.run.specG (GF := GF) (hG := hG))
    (hOpen : bbolt.Open.spec (GF := GF) (hG := hG)) :
    backend.newBackend.specInG (GF := GF) (hG := hG) := by
  intro _ _ G cfg P D W Pk K md Qc Qo Pr Hk
  have ctor := backend.newBackend.wp_proofInGH hLog hMmap hNop hStr hErr hPanic hNew hRun hOpen
    G cfg P D W Pk Pk K md Qc Qo Pr Hk (fun _ => .rfl)
  cases md <;> exact ctor

end proof

end EtcdGrove
end Perennial
