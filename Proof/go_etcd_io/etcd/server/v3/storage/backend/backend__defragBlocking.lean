/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__defragBlocking.lean` (#92 landing 2a-bis, plain
mode): `verify.Assert` on the logger, `time.Now`, the gauge `isDefragActive` (`backendInit`), the batch lock
(`LockOutsideApply`), `b.mu`'s write lock through its guard (`bmGuard`, with `defragRes` the whole of `b.db` and the
`b.mu` writer's quarter of the current generation), `readTx`'s lock; `createDefragTmpDB` (its `db.Path()` parameter
triple over the batch lock's database: `genAt_path_eq`, `b.db.Path()` is the backend's path); the sizes and the log;
the deferred recover (no panic: `wp_recoverPanic` at `nil`); the keep-open stop (`unsafeCommit(true)`, `kpOut`) and the
swap entered (`swap_enter_inv`: `b.mu`'s eighth of the generation, `defragRes`'s `dfGen` and a quarter of the open
flag's share lend the closer's half, gap 6); `defragdb` over the live database at the swapped data (its `Begin`
parameter triple lends bbolt's whole state through `Q`); on its error `cleanupTmpDB`, the swap left at the same
generation (`swap_back_own`), the two `unsafeBegin`s and the resume at the same buffer; on success `finishDefrag`
(`tdbp ≠ dbp`: two whole claims on one name are impossible, `db_name_ne`), its freed temporary name merged back
(`db_free_merge`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__defragBlocking
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__LockOutsideApply
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__unsafeCommit
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__Unlock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__Lock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__Unlock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__createDefragTmpDB
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__cleanupTmpDB
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__finishDefrag
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__unsafeBegin
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Size
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__SizeInUse
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.defragdb
public import Spec.go_etcd_io.bbolt.DB__Path
public import Spec.go_etcd_io.bbolt.DB__Begin
public import Spec.go_etcd_io.etcd.client.pkg.v3.verify.Assert
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.String
public import Spec.github_com.dustin.go_humanize.Bytes
public import Perennial.Spec.time.Now
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.SwapLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.KeepOpen
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BeginCtx
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.UnlockBare
public import GooseLang.Ext.Fs.TreeSharedRoots
public import GooseLang.Ext.Fs.PathAgree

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
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [go_etcd_io.bbolt.Assumptions] [go_uber_org.zap.Assumptions] [_root_.Perennial.time.Assumptions]
variable [github_com.dustin.go_humanize.Assumptions] [go_etcd_io.etcd.client.pkg.v3.verify.Assumptions]

/-- The batch lock's physical share, opened at its database. -/
private theorem db_batchPhys_db (γ : BNames) (P : BParams) (b t db : Loc) (st : BSess) :
    batchPhys (GF := GF) γ P b t db st ⊢
      ownDBN db γ.db st.nm st.C ∗ (ownDBN db γ.db st.nm st.C -∗ batchPhys γ P b t db st) := by
  unfold batchPhys
  iintro ⟨%hk, Htxf, Hpend, Hdel, HW, Hhkf, Hhk, Hdb, Hwtx, #Htxdb, Hmu, #Hbdb, HrB⟩
  iframe Hdb
  iintro Hdb
  iexists hk
  iframe Htxf Hpend Hdel HW Hhkf Hhk Hdb Hwtx Htxdb Hmu Hbdb HrB

/-- A read update fired at whatever data: the update's commit gives the state back unchanged. -/
private theorem db_readAU_fire_any [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt] (γb : bbolt.BoltName)
    (Q : bbolt.Data × Nat → IProp GF) :
    AU <{ ∃∃ (q : Qp) (D : bbolt.Data) (ν : Nat), bbolt.boltStateV (GF := GF) γb q D ν }> @ ⊤ \ ↑γb.ns, ∅
      <{ bbolt.boltStateV γb q D ν, COMM Q (D, ν) }> ⊢
    |={⊤}=> ∃ p : bbolt.Data × Nat, Q p := by
  iintro Hau
  ihave Hau := atomic_update_mask_weaken (Eo2 := ⊤) (fun _ _ => CoPset.mem_full) $$ Hau
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%q, %D', %ν', Hx, Hucl⟩
  icases Hucl with ⟨-, Hcommit⟩
  isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
  imod Hcommit $$ Hx with HQ
  imodintro
  iexists (D', ν')
  iexact HQ

/-- `genAt`'s database is open (`isBolt`). -/
private theorem db_genAt_isBolt [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [FsNoErrAll] (γv : VDB) (k : Nat)
    (gd : Gen) :
    genAt (GF := GF) γv k gd ⊢ bbolt.isBolt gd.db gd.names := by
  unfold genAt
  rw [onFs_eq]
  iintro ⟨-, -, H⟩
  iexact H

/-- An open-flag share in two halves. -/
private theorem db_dgv_halves (γo : GName) (q : Qp) :
    dghostVar (GF := GF) γo (DFrac.own q) false ⊢
      dghostVar γo (DFrac.own q.half) false ∗ dghostVar γo (DFrac.own q.half) false := by
  iintro H
  iapply dghostVar_split γo false (DFrac.own q.half) (DFrac.own q.half)
  rw [DFrac.op_own, Qp.half_add_half]
  iexact H

/-- Its converse. -/
private theorem db_dgv_join (γo : GName) (q : Qp) :
    dghostVar (GF := GF) γo (DFrac.own q.half) false ∗ dghostVar γo (DFrac.own q.half) false ⊢
      dghostVar γo (DFrac.own q) false := by
  iintro ⟨H1, H2⟩
  icombine H1 H2 as H
  iexact H

/-- The backend's file and a temporary name of its directory, claimed whole: different names. -/
private theorem db_name_ne [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [FsNoErrAll] (γv : VDB) (Rr : Roots)
    (d bn bn0 : GoString) (dq : DFrac) (j J : Ino) (q : Qp) (hb : NamesH) (hbn0 : NameOk bn0) :
    osSharedInv (GF := GF) Rr -∗ osPathS Rr d dq j -∗ osNames j (.only [bn]) (DFrac.own 1) hb -∗
      bPathQ γv (child d bn0) q J -∗
      |={⊤}=> ⌜bn ≠ bn0⌝ ∗ osPathS Rr d dq j ∗ osNames j (.only [bn]) (DFrac.own 1) hb ∗
        bPathQ γv (child d bn0) q J := by
  iintro #Hsh Hpd Hbn Hp
  unfold bPathQ
  rw [onFs_eq]
  icases Hp with ⟨%i, Hic, Hp⟩
  iunfold nameAtFQJ at Hp
  icases Hp with ⟨%R', %d', %b', %dq', %qc', %h', %hp, #Hoi, #Hsh', Hpd', Hcp', Hn'⟩
  obtain ⟨he, hb'ok, hcur, hfit⟩ := hp
  obtain ⟨rfl, rfl⟩ := child_eq hbn0 hb'ok he
  imod osSharedInv_roots Rr ⊤ CoPset.subseteq_top $$ Hsh with #Hr
  imod osSharedInv_roots R' ⊤ CoPset.subseteq_top $$ Hsh' with #Hr'
  ihave %hj := osPathS_agree_roots Rr R' d dq dq' j J $$ Hr Hr' Hpd Hpd'
  subst hj
  by_cases e : bn = bn0
  · subst e
    rw [osNames_of_ne (DFrac.own 1) hb (by simp : NameSet.only [bn] ≠ .only []),
      osNames_of_ne (DFrac.own q) h' (by simp : NameSet.only [bn] ≠ .only [])]
    icases gElem_valid_2 _ _ _ _ _ _ _ $$ Hbn Hn' with %hv
    have := DFrac.valid_own_op hv.1
    simp at this
  · imodintro
    iframe Hpd Hbn
    isplitr
    · ipureintro; exact e
    iexists i
    iframe Hic
    unfold nameAtFQJ
    iexists R', d, bn0, dq', qc', h'
    iframe Hoi Hsh' Hpd' Hcp' Hn'
    ipureintro; exact ⟨he, hb'ok, hcur, hfit⟩

/-- A temporary name freed (`fileFreeQ`), merged back into the free temporary names. -/
private theorem db_free_merge [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [FsNoErrAll] (Rr : Roots)
    (d bn : GoString) (dq : DFrac) (j : Ino) (h2 : NamesH) (hbnok : NameOk bn) (hbtmp : defragTmpName bn) :
    osSharedInv (GF := GF) Rr -∗ osPathS Rr d dq j -∗ tmpNames j [bn] 1 h2 -∗ fileFreeQ (child d bn) 1 -∗
      |={⊤}=> osPathS Rr d dq j ∗ ∃ h' : NamesH, tmpNames j [] 1 h' := by
  iintro #Hsh Hpd Htn Hf
  unfold fileFreeQ fileFreeFQ
  rw [onFs_eq]
  icases Hf with ⟨%R', %d', %b', %dq', %j', %qc', %h', %hp, -, #Hsh', Hpd', -, Hn'⟩
  obtain ⟨he, hb'ok, -, -⟩ := hp
  obtain ⟨rfl, rfl⟩ := child_eq hbnok hb'ok he
  imod osSharedInv_roots Rr ⊤ CoPset.subseteq_top $$ Hsh with #Hr
  imod osSharedInv_roots R' ⊤ CoPset.subseteq_top $$ Hsh' with #Hr'
  ihave %hj := osPathS_agree_roots Rr R' d dq dq' j j' $$ Hr Hr' Hpd Hpd'
  subst hj
  unfold tmpNames
  imod osNames_merge Rr j (.only [bn]) ((NameSet.only defragTmpList).diff [bn])
      ((NameSet.only defragTmpList).diff []) h' h2
      (fun x => by
        by_cases hx : x = bn <;> simp [NameSet.Mem, NameSet.diff, hx, (mem_defragTmpList bn).2 hbtmp])
      CoPset.subseteq_top $$ Hsh Hn' Htn with ⟨%h'', Hn, -⟩
  imodintro
  iframe Hpd
  iexists h''
  iexact Hn

/-- The temporary database's namespace, outside the file system's. -/
private theorem dfgTmpN_osN : (↑(nroot .@ "defragTmp") : CoPset) ## ↑osN := by
  unfold osN
  exact ndot_ne_disjoint nroot (show ("defragTmp" : String) ≠ "osfs" by decide)

/-- `b.defragBlocking()`: see the file header. -/
theorem backend.backend.defragBlocking.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hAssert : verify.Assert.spec (GF := GF) (hG := hG))
    (hNow : _root_.Perennial.time.Now.spec (GF := GF) (hG := hG))
    (hLockOA : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (hRLock : backend.readTx.Lock.spec (GF := GF) (hG := hG))
    (hRUnlock : backend.readTx.Unlock.spec (GF := GF) (hG := hG))
    (hCreate : backend.backend.createDefragTmpDB.spec (GF := GF) (hG := hG))
    (hPath : bbolt.DB.Path.spec (GF := GF) (hG := hG))
    (hBSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hBSizeInUse : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hString : zap.String.spec (GF := GF) (hG := hG))
    (hInt64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hLInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hUC : backend.batchTxBuffered.unsafeCommit.spec (GF := GF) (hG := hG))
    (hDD : backend.defragdb.spec (GF := GF) (hG := hG))
    (hBegin : bbolt.DB.Begin.spec (GF := GF) (hG := hG))
    (hCleanup : backend.backend.cleanupTmpDB.spec (GF := GF) (hG := hG))
    (hUB : backend.backend.unsafeBegin.spec (GF := GF) (hG := hG))
    (hFin : backend.backend.finishDefrag.spec (GF := GF) (hG := hG))
    (hUnlock : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG)) :
    backend.backend.defragBlocking.spec (GF := GF) (hG := hG) := by
  intro hT hR γ P W Pk Pkh Sv Pr Hk md U b qo path J j h
  wp_start as ⟨#HbS, #Hcmt, #Htag, Hopen, Hwb1, Hwb2, Hres, Hpath, #Hbf, Hdir⟩
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · iunfold dfgDir at Hdir
    isimp only [onFs_none hfs] at Hdir
    iexfalso; iexact Hdir
  letI := S; letI := ok; letI := has; letI := ne
  iunfold dfgDir at Hdir
  isimp only [onFs_eq] at Hdir
  icases Hdir with ⟨%Rr, %d, %bn0, %qd, %qr, %hpd, #Hosinv, #Hsh, Hpd, Hcp, Htn⟩
  ihave #Hb := isBackendS_isBackend γ P W Pk Pkh Sv b Pr $$ HbS
  icases isBackend_b γ P W Pk b Pr $$ Hb with
    ⟨%t, %rt, %db0, %lg, #Ht, #Hrt, #Hlg, #Hlgok, #Hmi, #-, #-, #Hrg, #Hmug, #-, #-, %HP⟩
  ihave %hlgnn := zapLoggerOk_ne_null lg $$ Hlgok
  ihave #Hfl := isBackendS_defragFldOk γ P W Pk Pkh Sv b Pr Hk $$ HbS
  iunfold defragFldOk at Hfl
  icases Hfl with ⟨%nb, %bo, %o, %sy, -, -, #Hbo, #HoptsS, #Hsyt, %hok, #Hlog⟩
  -- (#92 landing 2b-3 stage 3b) the options at the mode's sync index, for `finishDefrag`
  ihave #HoptsM := defragFld_opts γ md bo o sy $$ [$HoptsS $Hsyt $Htag]
  ihave #Hopts := bbolt.optsAtNoErrS_drop bo DFrac.discard o sy $$ HoptsS
  ihave #Hlog2 : (⌜o.logger = GoInterface.nil⌝ ∨ bbolt.boltLogger o.logger) $$ []
  · rw [← boltLogger_eq]; iexact Hlog
  ihave #Hbc := isBackend_beginCtx γ P W Pk b Pr $$ Hb
  ihave #Hbbolt : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt $$ []
  · iPkgInit
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hver : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.verify $$ []
  · iPkgInit
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  imod machineClockLb_min with #Hmclk
  ihave Hi : (backendInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨%hg, #Hga, #Hgs⟩, #Hdl, -⟩
  try wp_auto
  wp_apply wp_with_defer_recover as %defer %pnc Hdefer Hpnc
  try wp_auto
  rw [_root_.decide_eq_false hlgnn]
  simp only [Bool.not_false]
  wp_apply hAssert
  try wp_auto
  wp_apply (hNow _) $$ [$Hmclk] as %now -
  try wp_auto
  -- `isDefragActive.Set(1)`
  iunfold gaugeSetSpec at Hgs
  wp_apply Hgs
  try wp_auto
  -- the batch lock, `b.mu`'s write lock, `readTx`'s
  wp_apply (hLockOA γ P W Pk Pr b t qo) $$ [$Hopen] as ⟨%st, Hl, ⟨%Hfo, %Hp0⟩, ⟨HW, HPk, HPr⟩, Hopen⟩
  · iframe #
  try wp_auto
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hsync $Hmug] as ⟨Hmuw, Hbm⟩
  try wp_auto
  wp_apply (hRLock γ P rt) $$ [$Hrg] as ⟨Hrw, Hrr⟩
  try wp_auto
  -- the batch lock's database, opened: its generation `gd`, which `b.mu`'s guard names too
  iunfold batchLocked at Hl
  icases Hl with ⟨%t1, %dbl, #Ht1, Hl⟩
  icombine Ht Ht1 gives %Htt
  subst Htt
  iunfold batchLockedAt at Hl
  icases Hl with ⟨Hown, Hph, Hg, %Hwf⟩
  icases db_batchPhys_db γ P b t dbl st $$ Hph with ⟨HoDB, HphB⟩
  icases ownDBN_split dbl γ.db st.nm st.C $$ HoDB with ⟨%gd, %hgd, Hgc, #Hgat, Hst, Hrest, %X, Hsw⟩
  obtain ⟨hgdb, hgnm⟩ := hgd
  iunfold bmGuard at Hbm
  icases Hbm with ⟨%dbm, Hdbm, Hgm⟩
  icases genCurAt_split' γ.db _ dbm $$ Hgm with ⟨%gd2, Hgm, -, %hgd2⟩
  icases genCur_agree' γ.db _ _ _ _ $$ [$Hgc $Hgm] with ⟨Hgc, Hgm, %Hag⟩
  have hg2 : gd = gd2 := Option.some.inj Hag
  subst hg2
  ihave #Hbf' := Hbf
  iunfold bFile at Hbf'
  icases Hbf' with ⟨-, %hbf⟩
  icases genAt_path_eq γ.db gd.k gd path hbf.1 $$ Hgat with %hgp
  ihave #Hisb := db_genAt_isBolt γ.db gd.k gd $$ Hgat
  iunfold dbRestS at Hrest
  icases Hrest with ⟨%i0, Hino0, #Hbino0, Hcl0, %hl0, Hhist⟩
  obtain ⟨hpd, hbn0⟩ := hpd
  -- `b.db.Path()`, the parameter triple: the backend's path
  ihave #HPT : ({{ bbolt.boltCloserQ gd.names (1 : Qp).half }}
      (App (Val (dbm @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Path")) (Val #()))
      {{ RET #(child d bn0); bbolt.boltCloserQ gd.names (1 : Qp).half }}) $$ []
  · iintro !> %Φ' Hc HΦ'
    rw [← hgd2, ← hpd, ← hgp]
    wp_apply (hPath gd.db gd.names (1 : Qp).half) $$ [$Hisb $Hc] as Hc
    iapply HΦ' $$ Hc
  wp_apply (hCreate b dbm lg bo (bmQ 1) (bbolt.boltCloserQ gd.names (1 : Qp).half) DFrac.discard o d bn0 j Rr qd qr h
      (nroot .@ "defragTmp") 0 hbn0 (defragOptsOk_of_ok o hok) dfgTmpN_osN)
    $$ [$Hdbm $Hcl0 $Hpd $Hcp $Htn] as %tmpdb %tdbp %err ⟨Hdbm, Hcl0, -, Hpd, Hcp, Hcr⟩
  · iframe #
  icases Hcr with (⟨%He, %bn, %γt, %it, %ν, %hb, %h2, %hcr, #Htdb, #Htino, Htcl, Htwr, HtSt, Hbn, Htn, -⟩ |
    ⟨%He, %h', Htn, -⟩)
  rotate_left
  · -- `createDefragTmpDB` failed: `return err`; the locks released
    ihave Hrest : dbRestS γ.db gd $$ [Hino0 Hcl0 Hhist]
    · unfold dbRestS; iexists i0; iframe Hino0 Hbino0 Hcl0 Hhist; ipureintro; exact hl0
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl He
      | ok ei => exact ⟨ei, rfl⟩
    ihave HoDB : ownDBN dbl γ.db st.nm st.C $$ [Hgc Hst Hrest Hsw]
    · rw [← hgnm]; iapply ownDBN_mk dbl γ.db gd st.C X hgdb; iframe Hgc Hgat Hst Hrest Hsw
    ihave Hph := HphB $$ HoDB
    ihave Hl : batchLocked γ P b st $$ [Hown Hph Hg]
    · unfold batchLocked batchLockedAt; iexists t, dbl; iframe Ht Hown Hph Hg; ipureintro; exact Hwf
    ihave Hbm : bmGuard γ.db b 1 $$ [Hdbm Hgm]
    · unfold bmGuard; iexists dbm; iframe Hdbm; rw [← hgd2]; iapply genCurAt_mk γ.db _ gd; iframe Hgm Hgat
    try wp_auto
    wp_apply (hRUnlock γ P rt) $$ [$Hrw $Hrr]
    try wp_auto
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hsync $Hmuw $Hbm]
    try wp_auto
    ihave ⟨#Hth, %Hnw⟩ := viewSame_thin γ P st (viewSame_of_freeOk Hfo)
    wp_apply (backend.batchTxBuffered.Unlock.bareR hUnlock γ P W Pk Pr b t st iprop(True) Hfo.2.2.2.2.1
        (room_of_freeOk HP Hfo)) $$ [$Hl $Hwb1 HW HPk HPr]
    · iframe #; ileft; iframe HW HPk HPr; (try iframe Hth); ipureintro; exact Hnw
    try wp_auto
    wp_apply Hgs
    try wp_auto
    iapply HΦ
    ihave Hpath := dfPathC_out γ md _ J U $$ Hpath
    iframe Hopen Hres Hpath
    iexists h'
    iunfold dfgDir
    rw [onFs_eq]
    iexists Rr, d, bn0, qd, qr
    iframe Hosinv Hsh Hpd Hcp Htn
    ipureintro; exact ⟨hpd, hbn0⟩
  -- the temporary database created: the sizes, the log, the keep-open stop
  subst He
  obtain ⟨htdbp, hbtmp, hbnok, hfit, hbit, hγns, hγl⟩ := hcr
  subst htdbp
  try wp_auto
  wp_apply HPT $$ [$Hcl0] as Hcl0
  try wp_auto
  wp_apply (hBSize b) $$ [$Hmi] as %sz1 -
  wp_apply (hBSizeInUse γ P W Pk Pr b) $$ [$Hb] as %su1 -
  try wp_auto
  wp_apply hString as %f0 -
  try wp_auto
  wp_apply hInt64 as %f1 -
  try wp_auto
  wp_apply hBytes as %s2 -
  try wp_auto
  wp_apply hString as %f2 -
  try wp_auto
  wp_apply hInt64 as %f3 -
  try wp_auto
  wp_apply hBytes as %s4 -
  try wp_auto
  wp_apply hString as %f4 -
  try wp_auto
  wp_apply wp_slice_literal
  try (isplitr; (ipureintro; rfl))
  try iintro %_ ⟨_, -⟩
  try wp_auto
  wp_apply hLInfo lg $$ []
  · iexact Hlgok
  try wp_auto
  -- the batch lock back together, for the keep-open stop
  ihave Hrest : dbRestS γ.db gd $$ [Hino0 Hcl0 Hhist]
  · unfold dbRestS; iexists i0; iframe Hino0 Hbino0 Hcl0 Hhist; ipureintro; exact hl0
  ihave HoDB : ownDBN dbl γ.db st.nm st.C $$ [Hgc Hst Hrest Hsw]
  · rw [← hgnm]; iapply ownDBN_mk dbl γ.db gd st.C X hgdb; iframe Hgc Hgat Hst Hrest Hsw
  ihave Hph := HphB $$ HoDB
  ihave HlW : batchLockedW γ P b st false $$ [Hown Hph Hg]
  · iapply batchLocked_W γ P b st
    unfold batchLocked batchLockedAt; iexists t, dbl; iframe Ht Hown Hph Hg; ipureintro; exact Hwf
  ihave #Hacc0 := rbAcc_nil (hG := hG) γ (fun n _ v => v = bktOf st.S n) iprop(True) ⊤
  ihave #Hreq := commitReqD_true γ P Pk Pkh Sv b (Pr := Pr) (Hk := Hk)
  ihave #Hcnt0 := cntLb_zero (GF := GF) γ
  ihave ⟨#Hth, %Hnw⟩ := viewSame_thin γ P st (viewSame_of_freeOk Hfo)
  -- `b.batchTx.unsafeCommit(true)`: the keep-open stop (`m = 1`), paid with a write-back token
  wp_apply (hUC γ P W Pk Pkh Sv Pr Hk b t rt st false true 1 0 iprop(True) (fun _ => iprop(True))
      (vData P (st.C, st.R)) false [] iprop(True) ⊤ 0 iprop(True) CoPset.subseteq_top (fun _ _ => rfl))
    $$ [$HlW $HPk $HPr $Hrr Hwb1 HW] as Hpost
  · iframe #
    isplitr
    · ipureintro
      exact ⟨room_of_freeOk HP Hfo, Hp0, Hfo.2.2.2.1, fun n hn => Or.inl (Hfo.2.2.2.2.2 n hn)⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitr
    · iexact Hth
    isplitr
    · ipureintro; intro hh; cases hh
    isplitr
    · ipureintro; exact Hfo.2.2.2.2.1
    unfold payIn
    simp only [↓reduceIte, Nat.one_ne_zero]
    iframe Hwb1 HW
    ipureintro; simp
  try isimp only [↓reduceIte, Nat.one_ne_zero, Bool.false_eq_true] at Hpost
  icases Hpost with ⟨-, -, -, HPk, HPr, -, Hkp, HW⟩
  iunfold kpOut at Hkp
  icases Hkp with ⟨%Sk, %dbk, %nmk, %R0, %cm, %wg, %hSk, HoDBk, Hwrt, ⟨%tx', Htxf⟩, Hrtx, Htok, HRB, Hcm, Hcmm,
    Hwg, Hwgz, Hresume⟩
  -- `b.batchTx.tx = nil`
  try wp_auto
  -- the swap entered: `b.mu`'s writer's quarter of the current generation (`bmGuard`'s eighth and `defragRes`'s)
  iunfold defragRes at Hres
  icases Hres with ⟨%dbr, Hdbr, Hdg⟩
  ihave %hdbr := typedPointsto_agree_wand _ _ _ dbm dbr $$ Hdbm Hdbr
  subst hdbr
  ihave Hgm : genCurAt γ.db (1 : Qp).half.half.half dbm $$ [Hgm]
  · rw [← hgd2]; iapply genCurAt_mk γ.db _ gd; iframe Hgm Hgat
  iunfold bOpen at Hopen
  icases Hopen with ⟨Hopn, Hcls⟩
  icases db_dgv_halves γ.opn qo.half $$ Hopn with ⟨Hopn, Hql⟩
  -- (#92 landing 2b-3 stage 3b) in the backend's mode, under the crash token
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  imod swap_enter_invM γ P W Pk Pkh Pr Hk md qo.half.half qo.half.half dbk dbm nmk Sk $$
    [$Hcmt $Hopn $HoDBk $Hgm $Hdg $Hql] Hnc with
    ⟨Hnc, %gdk, %hgk, #Hgak, Hopn, Hc1, Hc2, Hswk, Hstk, Hrestk, Hlent, Hclh⟩
  imodintro
  iframe Hnc
  obtain ⟨hgkdb, hgknm, hdbmk⟩ := hgk
  subst hdbmk
  icases genAt_facts γ.db gdk.k gdk $$ Hgak with %hgkf
  have hlk : nmk.lvl = 0 := by rw [← hgknm, hgkf.2.2]; exact hbf.2
  ihave #Hisbk : bbolt.isBolt dbm nmk $$ []
  · rw [← hgkdb, ← hgknm]; iapply db_genAt_isBolt γ.db gdk.k gdk $$ Hgak
  icases rdRest_split nmk hlk $$ Htok with ⟨Hlvl, Hrds⟩
  -- `defragdb(b.db, tmpdb, defragLimit)`: the live database's `Begin`, lent the swapper's half of bbolt's state through
  -- `Q` (#92 landing 2b-3 stage 3b: in either mode, `swap_enter_invM`'s half; no invariant opened)
  ihave #HBT : ({{ levelTok nmk.lvl ∗ bbolt.boltState nmk (1 : Qp).half Sk }}
      (App (Val (dbm @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Begin")) (Val #false))
      {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
        (⌜err = GoInterface.nil⌝ ∗ ∃ D : bbolt.Data, bbolt.boltTx tx nmk 1 (bbolt.TxView.ro D) ∗ ⌜D = Sk⌝ ∗
          bbolt.boltState nmk (1 : Qp).half Sk) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ levelTok nmk.lvl ∗ |={⊤}=> bbolt.boltState nmk (1 : Qp).half Sk) }}) $$ []
  · iintro !> %Φ' ⟨Hlt, Hs⟩ HΦ'
    ihave Hau : AU <{ ∃∃ (q' : Qp) (D : Data), bbolt.boltState nmk q' D }> @ ⊤ \ ↑nmk.ns, ∅
        <{ bbolt.boltState nmk q' D, COMM bbolt.boltState nmk (1 : Qp).half Sk ∗ ⌜D = Sk⌝ }> $$ [Hs]
    · iauintro
      unfold atomic_acc
      iapply fupd_mask_intro Std.LawfulSet.empty_subset
      iintro Hcl
      isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
      iexists (1 : Qp).half, Sk
      iframe Hs
      isplit
      · iintro Hs; imod Hcl with -; imodintro; iexact Hs
      · iintro Hs; imod Hcl with -; imodintro; iframe Hs; ipureintro; rfl
    ihave Hau := bbolt.readAU_of_unversioned nmk _ $$ Hau
    have h' := hBegin false dbm nmk false (fun p => iprop(bbolt.boltState nmk (1 : Qp).half Sk ∗ ⌜p.1 = Sk⌝)) 1 false
      false false
    simp only [bbolt.ncAUd, Bool.false_eq_true, ↓reduceIte] at h'
    wp_apply h' $$ [$Hisbk $Hlt $Hau] as %tx %err2 Hr
    icases Hr with (⟨%He2, -, %D, Htx, %ν', ⟨Hs, %hD⟩, -⟩ | ⟨%He2, -, Hlt, Hau⟩)
    · iapply HΦ'
      ileft
      isplitr
      · ipureintro; exact He2
      iexists D
      iframe Htx Hs
      ipureintro; exact hD
    · iapply HΦ'
      iright
      isplitr
      · ipureintro; exact He2.1
      iframe Hlt
      imod db_readAU_fire_any nmk (fun p => iprop(bbolt.boltState nmk (1 : Qp).half Sk ∗ ⌜p.1 = Sk⌝)) $$ Hau
        with ⟨%p, Hs, -⟩
      imodintro; iexact Hs
  wp_apply (hDD dbm tmpdb nmk γt (W64 10000) ν false (fun D => D = Sk)
      iprop(levelTok nmk.lvl ∗ bbolt.boltState nmk (1 : Qp).half Sk)
      iprop(levelTok nmk.lvl ∗ |={⊤}=> bbolt.boltState nmk (1 : Qp).half Sk)
      (fun _ => bbolt.boltState nmk (1 : Qp).half Sk))
    $$ [$Htdb $Htwr $Htcl $HtSt Hlvl Hstk] as %err2 ⟨Hlv, Htcl, Hdd⟩
  · iframe #
    iframe Hlvl Hstk
  try wp_auto
  icases Hdd with (⟨%He2, %D, %νd, %hD, HtSt, HtWr, HSk⟩ | ⟨%He2, %D', %νd, %s', HtSt, HtWr⟩)
  rotate_left
  · -- `defragdb` failed: the temporary database removed, the swap left at the same generation, the transactions begun
    obtain ⟨ei, rfl⟩ : ∃ ei, err2 = GoInterface.ok ei := by
      cases err2 with
      | nil => exact absurd rfl He2
      | ok ei => exact ⟨ei, rfl⟩
    ihave Hlv : |={⊤}=> (levelTok nmk.lvl ∗ bbolt.boltState nmk (1 : Qp).half Sk) $$ [Hlv]
    · icases Hlv with (⟨Hlt, (%hn | ⟨%_, Hs⟩)⟩ | ⟨Hlt, Hs⟩ | ⟨Hlt, Hs⟩)
      · exact absurd hn He2
      · imodintro; iframe Hlt Hs
      · imod Hs with Hs; imodintro; iframe Hlt Hs
      · imodintro; iframe Hlt Hs
    imod Hlv with ⟨Hlt, HSk⟩
    ihave Htok := rdRest_join nmk $$ [$Hlt $Hrds]
    subst hgknm
    subst hgkdb
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    imod swap_back_ownM γ P W Pk Pkh Pr Hk md qo.half.half qo.half.half gdk Sk $$
        [$Hcmt $Hopn $Hgak $Hc1 $Hc2 $Hswk $HSk $Hrestk $Hlent $Hclh] Hnc with ⟨Hnc, Hopn, HoDBk, Hgm, Hdg, Hql⟩
    imodintro
    iframe Hnc
    try wp_auto
    wp_apply (hCleanup b lg tmpdb γt it d bn j Rr qd qr hb hbnok (fun J hJ => by rw [hbit] at hJ; cases hJ))
      $$ [$Htdb $Htino $Hosinv $Hsh $Hpd $Hbn $Hcp Htcl] as ⟨Hpd, Hcp, %hb', Hbn, -⟩
    · iframe #; ileft; iexact Htcl
    try wp_auto
    wp_apply (hUB γ.db gdk.names b gdk.db (bmQ 1) Sk true) $$ [$Hbc $Hdbm $HoDBk Hwrt] as %txw Hpw
    · iframe #; (try simp only [↓reduceIte]); iexact Hwrt
    try isimp only [↓reduceIte] at Hpw
    icases Hpw with ⟨Hdbm, HoDBk, HisDB, HtxDBw, HWtx⟩
    try wp_auto
    wp_apply (hUB γ.db gdk.names b gdk.db (bmQ 1) Sk false) $$ [$Hbc $Hdbm $HoDBk Htok] as %txr Hpr
    · iframe #; (try simp only [Bool.false_eq_true, ↓reduceIte]); iexact Htok
    try isimp only [Bool.false_eq_true, ↓reduceIte] at Hpr
    icases Hpr with ⟨Hdbm, HoDBk, -, HtxDBr, Hlive, Hrds⟩
    try wp_auto
    ihave #HbDB : bDB γ gdk.db $$ []
    · iunfold bDB; iexists gdk.k, gdk; iframe Hgak; ipureintro; rfl
    imod Hresume $$ %gdk.db %gdk.names %txw %txr %R0 %cm %wg %(Or.inl rfl) HoDBk HbDB Htxf HWtx HtxDBw Hrtx Hlive Hrds
      HisDB HRB Hcm Hcmm Hwg Hwgz with ⟨Hrr, %st', Hown, Hph, Hg, -, %Hst'⟩
    ihave Hg := batchGhostAt_take γ P st' $$ Hg
    obtain ⟨Hfo', -, -, hrb', -⟩ := Hst'
    ihave Hl : batchLocked γ P b st' $$ [Hown Hph Hg]
    · unfold batchLocked batchLockedAt; iexists t, gdk.db; iframe Ht Hown Hph Hg; ipureintro; exact Hfo'.1
    -- every temporary name back
    iunfold tmpNames at Htn
    imod osNames_merge Rr j (.only [bn]) ((NameSet.only defragTmpList).diff [bn])
        ((NameSet.only defragTmpList).diff []) hb' h2
        (fun x => by
          by_cases hx : x = bn <;> simp [NameSet.Mem, NameSet.diff, hx, (mem_defragTmpList bn).2 hbtmp])
        CoPset.subseteq_top $$ Hsh Hbn Htn with ⟨%h', Htn, -⟩
    ihave Htn : tmpNames j [] 1 h' $$ [Htn]
    · unfold tmpNames; iexact Htn
    wp_apply wp_recoverPanic $$ Hpnc as Hpnc
    try wp_auto
    wp_apply (hRUnlock γ P rt) $$ [$Hrw $Hrr]
    try wp_auto
    ihave Hbm : bmGuard γ.db b 1 $$ [Hdbm Hgm]
    · unfold bmGuard; iexists gdk.db; iframe Hdbm Hgm
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hsync $Hmuw $Hbm]
    try wp_auto
    ihave ⟨#Hth', %Hnw'⟩ := viewSame_thin γ P st' (viewSame_of_freeOk Hfo')
    rw [← hrb']
    wp_apply (backend.batchTxBuffered.Unlock.bareR hUnlock γ P W Pk Pr b t st' iprop(True) Hfo'.2.2.2.2.1
        (room_of_freeOk HP Hfo')) $$ [$Hl $Hwb2 HW HPk HPr]
    · iframe #; ileft; iframe HW HPk HPr; (try iframe Hth'); ipureintro; exact Hnw'
    try wp_auto
    wp_apply Hgs
    try wp_auto
    iapply HΦ
    ihave Hopn := db_dgv_join γ.opn qo.half $$ [$Hopn $Hql]
    ihave Hpath := dfPathC_out γ md _ J U $$ Hpath
    iframe Hpath
    isplitl [Hopn Hcls]
    · iunfold bOpen; iframe Hopn Hcls
    isplitl [Hdbr Hdg]
    · iunfold defragRes; iexists gdk.db; iframe Hdbr Hdg
    iexists h'
    iunfold dfgDir
    rw [onFs_eq]
    iexists Rr, d, bn0, qd, qr
    iframe Hosinv Hsh Hpd Hcp Htn
    ipureintro; exact ⟨hpd, hbn0⟩
  · -- `defragdb` succeeded: `finishDefrag`
    subst He2
    ihave Hlt : levelTok nmk.lvl $$ [Hlv]
    · icases Hlv with (⟨Hlt, -⟩ | ⟨Hlt, -⟩ | ⟨Hlt, -⟩) <;> iexact Hlt
    ihave Htok := rdRest_join nmk $$ [$Hlt $Hrds]
    subst hgknm
    subst hgkdb
    rw [hD]
    icases genAt_path_eq γ.db gdk.k gdk path hbf.1 $$ Hgak with %hgpk
    subst hpd
    try wp_auto
    -- the path claim, and the temporary name `bn` other than the backend's `bn0`
    icases dfPathC_claim γ md (child d bn0) J U $$ Hpath with ⟨%qp, Hpq, Hpback⟩
    imod db_name_ne γ.db Rr d bn bn0 _ j J qp hb hbn0 $$ Hsh Hpd Hbn Hpq with ⟨%hne, Hpd, Hbn, Hpq⟩
    ihave Hpq := Hpback $$ Hpq
    rw [dfPathC_eq γ md (child d bn0) J U]
    -- the temporary file's name, whole (`nameAtFQ`), at halves of the directory's spine and call permission
    ihave Hpd := (show osPathS (GF := GF) Rr d (DFrac.own qd) j ⊢
        osPathS Rr d (DFrac.own (qd.half + qd.half)) j by rw [Qp.half_add_half]) $$ Hpd
    icases (osPathS_frac Rr d qd.half qd.half j).1 $$ Hpd with ⟨Hpd, Hpd2⟩
    icases (osCallPerm_halves (callKey Rr d) qr).1 $$ Hcp with ⟨Hcp, Hcp2⟩
    ihave Hnat : nameAtFQ (child d bn) 1 it $$ [Hpd2 Hcp2 Hbn]
    · iunfold nameAtFQ
      iexists Rr, d, bn, DFrac.own qd.half, j, qr.half, hb
      iframe Hosinv Hsh Hpd2 Hcp2 Hbn
      ipureintro; exact ⟨rfl, hbnok, hbit, hfit⟩
    -- (#92 landing 2b-3 stage 3b) `finishDefrag` in the backend's mode
    wp_apply (hFin γ P W Pk Pkh Pr Hk md U b t rt bo tmpdb Loc.null DFrac.discard o gdk Sk J it γt νd false
        (child d bn) (child d bn0) now sz1 su1 R0 cm wg
        iprop(rtRes γ P rt 1 ∗ ∃ (db' : Loc) (st' : BSess), sync.ownMutex γ.mu (muOf t) ∗
          batchPhys γ P b t db' st' ∗ batchGhostAt γ P st' true ∗
          ⌜freeOk P st' ∧ rbData P st'.S = rbData P st.S⌝)
        qo.half.half qo.half.half hok
        (by rw [parentOf_child' _ _ hbnok, parentOf_child' _ _ hbn0])
        (fun h => hne (child_eq hbnok hbn0 h).2) hgpk.symm)
      $$ [$Hcmt $HoptsM $Hgak $Hopn $Hc1 $Hc2 $Hswk $HSk $Hrestk $Hlent $Hclh $Hdbm $Hdbr $Hpq $Htdb $Htino $Htcl $HtWr $HtSt
          $Hnat $Htxf $HRB $Hcm $Hrtx $Hwg $Htok Hresume]
      as %errf ⟨%hef, HQ, -, Hopn, Hpq, Hff, Hbm, Hres, Hql⟩
    · iframe #
      iintro %db' %nm' %txw %txr %cm' %wg' HoD HbD Htx HWtx HtxD Hrx Hlv Hrd HisD HRB' Hcm' Hcmm' Hwg' Hwgz'
      imod Hresume $$ %db' %nm' %txw %txr %R0.reset %cm' %wg' %(Or.inr rfl) HoD HbD Htx HWtx HtxD Hrx Hlv Hrd HisD
        HRB' Hcm' Hcmm' Hwg' Hwgz' with ⟨Hrr, %st', Hown, Hph, Hg, -, %Hst'⟩
      imodintro
      iframe Hrr
      iexists db', st'
      iframe Hown Hph Hg
      ipureintro; exact ⟨Hst'.1, Hst'.2.2.2.1⟩
    icases HQ with ⟨Hrr, %db', %st', Hown, Hph, Hg, %Hst'⟩
    obtain ⟨Hfo', hrb'⟩ := Hst'
    ihave Hg := batchGhostAt_take γ P st' $$ Hg
    ihave Hl : batchLocked γ P b st' $$ [Hown Hph Hg]
    · unfold batchLocked batchLockedAt; iexists t, db'; iframe Ht Hown Hph Hg; ipureintro; exact Hfo'.1
    imod db_free_merge Rr d bn _ j h2 hbnok hbtmp $$ Hsh Hpd Htn Hff with ⟨Hpd, %h', Htn⟩
    try wp_auto
    wp_apply wp_recoverPanic $$ Hpnc as Hpnc
    try wp_auto
    wp_apply (hRUnlock γ P rt) $$ [$Hrw $Hrr]
    try wp_auto
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hsync $Hmuw $Hbm]
    try wp_auto
    ihave ⟨#Hth', %Hnw'⟩ := viewSame_thin γ P st' (viewSame_of_freeOk Hfo')
    rw [← hrb']
    wp_apply (backend.batchTxBuffered.Unlock.bareR hUnlock γ P W Pk Pr b t st' iprop(True) Hfo'.2.2.2.2.1
        (room_of_freeOk HP Hfo')) $$ [$Hl $Hwb2 HW HPk HPr]
    · iframe #; ileft; iframe HW HPk HPr; (try iframe Hth'); ipureintro; exact Hnw'
    try wp_auto
    wp_apply Hgs
    try wp_auto
    iapply HΦ
    ihave Hopn := db_dgv_join γ.opn qo.half $$ [$Hopn $Hql]
    isplitl [Hopn Hcls]
    · iunfold bOpen; iframe Hopn Hcls
    iframe Hres
    iframe Hpq
    iexists h'
    iunfold dfgDir
    rw [onFs_eq]
    iexists Rr, d, bn0, qd.half, qr.half
    iframe Hosinv Hsh Hpd Hcp Htn
    ipureintro; exact ⟨rfl, hbn0⟩

end proof

end EtcdGrove
end Perennial
