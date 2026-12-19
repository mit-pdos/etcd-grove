/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__defragNonBlocking.lean` (#92 landing 2a-bis, plain
mode): `safeRangeDeleteMu`'s write lock through its guard (`srdRight`: the whole right's half of the defragmentation
mark), `verify.Assert` on the logger, `time.Now`, the gauge `isDefragActive` (`backendInit`); `createDefragTmpDB`
(its `db.Path()` parameter triple outside the batch lock: `dfGen_path`, gap 6); the sizes and the log;
`ForceCommit` arming the mark (`ForceCommit.specObs`, `dmark_armObs`); `b.mu.RLock()` with the caller's reader token
(`rdTok`'s `bmSlot`, gap 10) and `odb := b.db` (`defragRes`'s quarter); the bulk copy (`defragdbAndTrackLastKeys`, its
`Begin` triple `dmark_begin`: the mark raised to the bulk read's data, `bulkFits` by `bulkFits_of`/`boltTx_fit`); on its
error `cleanupTmpDB`. Then the batch lock (`LockOutsideApply`), `b.mu`'s write lock through its guard (`bmGuard`),
`readTx`'s lock, the deferred recover (no panic: `wp_recoverPanic` at `nil`), the keep-open stop (`unsafeCommit(true)`,
`kpOut`), the swap entered (`swap_enter_inv`), the mark's facts at the swapped data (`dmark_swapFacts`), the catch-up
(`catchUpDefrag`, its premise `catchUpOk_of_mark`, its `Begin` lent bbolt's whole state through `Q`); on its error
`cleanupTmpDB`, the swap left at the same generation (`swap_back_own`), the two `unsafeBegin`s and the resume; on
success `finishDefrag` (`tdbp ≠ dbp`: the temporary name's whole claim and the path claim's are of one directory),
the histogram `defragBlockingSec` and the log. Before `safeRangeDeleteMu.Unlock()` the mark is cleared
(`dmark_clear`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__defragNonBlocking
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__ForceCommitObs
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
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.defragdbAndTrackLastKeys
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.catchUpDefrag
public import Spec.go_etcd_io.bbolt.DB__Path
public import Spec.go_etcd_io.bbolt.DB__Begin
public import Spec.go_etcd_io.etcd.client.pkg.v3.verify.Assert
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Duration
public import Spec.github_com.dustin.go_humanize.Bytes
public import Spec.time.Duration__Seconds_ptr
public import Perennial.Spec.time.Now
public import Perennial.Spec.time.Since
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.SwapLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.KeepOpen
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BeginCtx
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.UnlockBare
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragMark
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragMarkK
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragClo
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragDefs
public import GooseLang.Ext.Fs.PathAgree
public import GooseLang.Ext.Fs.TreeSharedRoots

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

/-- `genAt`'s database is open (`isBolt`). -/
private theorem nb_genAt_isBolt [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [FsNoErrAll] (γv : VDB) (k : Nat)
    (gd : Gen) :
    genAt (GF := GF) γv k gd ⊢ bbolt.isBolt gd.db gd.names := by
  unfold genAt
  rw [onFs_eq]
  iintro ⟨-, -, H⟩
  iexact H

/-- A read update fired at whatever data: the update's commit gives the state back unchanged. -/
private theorem nb_readAU_fire_any [S : ExtSemantics Fs.fsExt] [ok : Fs.FsSemOk] [has : HasExt Fs.fsExt]
    (γb : bbolt.BoltName) (Q : bbolt.Data × Nat → IProp GF) :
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

/-- An open-flag share in two halves. -/
private theorem nb_dgv_halves (γo : GName) (q : Qp) :
    dghostVar (GF := GF) γo (DFrac.own q) false ⊢
      dghostVar γo (DFrac.own q.half) false ∗ dghostVar γo (DFrac.own q.half) false := by
  iintro H
  iapply dghostVar_split γo false (DFrac.own q.half) (DFrac.own q.half)
  rw [DFrac.op_own, Qp.half_add_half]
  iexact H

/-- Its converse. -/
private theorem nb_dgv_join (γo : GName) (q : Qp) :
    dghostVar (GF := GF) γo (DFrac.own q.half) false ∗ dghostVar γo (DFrac.own q.half) false ⊢
      dghostVar γo (DFrac.own q) false := by
  iintro ⟨H1, H2⟩
  icombine H1 H2 as H
  first | iexact H | (rw [Qp.half_add_half]; iexact H) | (rw [DFrac.op_own, Qp.half_add_half]; iexact H)

/-- Two whole claims on one name of one directory: impossible (`CloseLaw.osNames_only_excl`'s, here without the WAL's
ghost state). -/
private theorem nb_names_excl [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (j : Ino) (b : GoString)
    (h1 h2 : NamesH) (q : Qp) :
    osNames (GF := GF) j (.only [b]) (DFrac.own 1) h1 ∗ osNames j (.only [b]) (DFrac.own q) h2 ⊢ False := by
  rw [osNames_of_ne _ _ (by simp : NameSet.only [b] ≠ .only []),
    osNames_of_ne _ _ (by simp : NameSet.only [b] ≠ .only [])]
  iintro ⟨H1, H2⟩
  icases gElem_valid_2 _ _ _ _ _ _ _ $$ H1 H2 with %hv
  have := DFrac.valid_own_op hv.1
  simp at this

/-- The temporary database's namespace, outside the file system's. -/
private theorem nbTmpN_osN : (↑(nroot .@ "defragTmp") : CoPset) ## ↑osN := by
  unfold osN
  exact ndot_ne_disjoint nroot (show ("defragTmp" : String) ≠ "osfs" by decide)

/-- `b.defragNonBlocking()`: see the file header. -/
theorem backend.backend.defragNonBlocking.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hAssert : verify.Assert.spec (GF := GF) (hG := hG))
    (hNow : _root_.Perennial.time.Now.spec (GF := GF) (hG := hG))
    (hCreate : backend.backend.createDefragTmpDB.spec (GF := GF) (hG := hG))
    (hPath : bbolt.DB.Path.spec (GF := GF) (hG := hG))
    (hBSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hBSizeInUse : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hString : zap.String.spec (GF := GF) (hG := hG))
    (hInt64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hLInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hFC : backend.backend.ForceCommit.specObs (GF := GF) (hG := hG))
    (hSince : _root_.Perennial.time.Since.spec (GF := GF) (hG := hG))
    (hBegin : bbolt.DB.Begin.spec (GF := GF) (hG := hG))
    (hBulk : backend.defragdbAndTrackLastKeys.spec (GF := GF) (hG := hG))
    (hCleanup : backend.backend.cleanupTmpDB.spec (GF := GF) (hG := hG))
    (hLockOA : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (hRLock : backend.readTx.Lock.spec (GF := GF) (hG := hG))
    (hRUnlock : backend.readTx.Unlock.spec (GF := GF) (hG := hG))
    (hUC : backend.batchTxBuffered.unsafeCommit.spec (GF := GF) (hG := hG))
    (hCatch : backend.catchUpDefrag.spec (GF := GF) (hG := hG))
    (hUB : backend.backend.unsafeBegin.spec (GF := GF) (hG := hG))
    (hFin : backend.backend.finishDefrag.spec (GF := GF) (hG := hG))
    (hSeconds : time.Duration.Seconds_ptr.spec (GF := GF) (hG := hG))
    (hDuration : zap.Duration.spec (GF := GF) (hG := hG))
    (hUnlock : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG)) :
    backend.backend.defragNonBlocking.spec (GF := GF) (hG := hG) := by
  intro hT hR γ P W Pk Pkh Sv Pr Hk md U b qo path J j h
  wp_start as ⟨#HbS, #Hcmt, #Htag, Hopen, Hwb1, Hwb2, Hwb3, Hlvl0, #Hrd, #Hko, Hres, Hpath, #Hbf, Hdir⟩
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · iunfold dfgDir at Hdir
    isimp only [onFs_none hfs] at Hdir
    iexfalso; iexact Hdir
  letI := S; letI := ok; letI := has; letI := ne
  iunfold dfgDir at Hdir
  isimp only [onFs_eq] at Hdir
  icases Hdir with ⟨%Rr, %d, %bn0, %qd, %qr, %hpd, #Hosinv, #Hsh, Hpd, Hcp, Htn⟩
  obtain ⟨hpd, hbn0⟩ := hpd
  ihave #Hb := isBackendS_isBackend γ P W Pk Pkh Sv b Pr $$ HbS
  icases isBackend_b γ P W Pk b Pr $$ Hb with
    ⟨%t, %rt, %db0, %lg, #Ht, #Hrt, #Hlg, #Hlgok, #Hmi, #-, #-, #Hrg, #Hmug, #-, #-, %HP⟩
  ihave %hlgnn := zapLoggerOk_ne_null lg $$ Hlgok
  ihave %hvoff := isBackend_etcdVerifyOff γ P W Pk b Pr $$ Hb
  ihave #Hfl := isBackendS_defragFldOk γ P W Pk Pkh Sv b Pr Hk $$ HbS
  iunfold defragFldOk at Hfl
  icases Hfl with ⟨%nb, %bo, %o, %sy, -, #Hsrg, #Hbo, #HoptsS, #Hsyt, %hok, #Hlog⟩
  -- (#92 landing 2b-3 stage 3b) the options at the mode's sync index, for `finishDefrag`
  ihave #HoptsM := defragFld_opts γ md bo o sy $$ [$HoptsS $Hsyt $Htag]
  ihave #Hopts := bbolt.optsAtNoErrS_drop bo DFrac.discard o sy $$ HoptsS
  ihave #Hlog2 : (⌜o.logger = GoInterface.nil⌝ ∨ bbolt.boltLogger o.logger) $$ []
  · rw [← boltLogger_eq]; iexact Hlog
  ihave #Hbc := isBackend_beginCtx γ P W Pk b Pr $$ Hb
  iunfold defragKeysOk at Hko
  icases Hko with ⟨%g, #Hfv, %hko⟩
  obtain ⟨hg1, hsb, hkv⟩ := hko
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
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨%hbs, #Hbsa, #Hbss⟩, ⟨%hg, #Hga, #Hgs⟩, #Hdl, -⟩
  -- `defragMu`'s resource: `b.db`'s quarter at `dbr`, and `dfGen`
  iunfold defragRes at Hres
  icases Hres with ⟨%dbr, Hdbr, Hdg⟩
  try wp_auto
  wp_apply wp_with_defer_recover as %defer %pnc Hdefer Hpnc
  try wp_auto
  -- `b.safeRangeDeleteMu.Lock()`: the whole delete right (the mark's half at `none`)
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hsync $Hsrg] as ⟨Hsrw, Hsr⟩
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
  -- `createDefragTmpDB`, its `db.Path()` outside the batch lock (gap 6: `dfGen_path`)
  ihave #HPT : ({{ bFile γ path ∗ bOpen γ qo ∗ dfGen γ dbr }}
      (App (Val (dbr @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Path")) (Val #()))
      {{ RET #(child d bn0); bFile γ path ∗ bOpen γ qo ∗ dfGen γ dbr }}) $$ []
  · iintro !> %Φ' HR HΦ'
    rw [← hpd]
    wp_apply (dfGen_path hPath γ dbr qo path) $$ HR as HR
    iapply HΦ' $$ HR
  wp_apply (hCreate b dbr lg bo (1 : Qp).half.half iprop(bFile γ path ∗ bOpen γ qo ∗ dfGen γ dbr) DFrac.discard o
      d bn0 j Rr qd qr h (nroot .@ "defragTmp") 0 hbn0 (defragOptsOk_of_ok o hok) nbTmpN_osN)
    $$ [$Hdbr Hopen Hdg $Hpd $Hcp $Htn] as %tmpdb %tdbp %err ⟨Hdbr, ⟨-, Hopen, Hdg⟩, -, Hpd, Hcp, Hcr⟩
  · iframe #
    iframe Hopen Hdg
  icases Hcr with (⟨%He, %bn, %γt, %it, %ν, %hb, %h2, %hcr, #Htdb, #Htino, Htcl, Htwr, HtSt, Hbn, Htn, -⟩ |
    ⟨%He, %h', Htn, -⟩)
  rotate_left
  · -- `createDefragTmpDB` failed: `return err`; `isDefragActive.Set(0)`, `safeRangeDeleteMu.Unlock()`
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl He
      | ok ei => exact ⟨ei, rfl⟩
    try wp_auto
    wp_apply Hgs
    try wp_auto
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hsync $Hsrw $Hsr]
    try wp_auto
    iapply HΦ
    ihave Hpath := dfPathC_out γ md _ J U $$ Hpath
    iframe Hopen Hlvl0 Hpath
    isplitl [Hdbr Hdg]
    · iunfold defragRes; iexists dbr; iframe Hdbr Hdg
    iexists h'
    iunfold dfgDir
    rw [onFs_eq]
    iexists Rr, d, bn0, qd, qr
    iframe Hosinv Hsh Hpd Hcp Htn
    ipureintro; exact ⟨hpd, hbn0⟩
  subst He
  obtain ⟨htdbp, hbtmp, hbnok, hfit, hbit, hγns, hγl⟩ := hcr
  subst htdbp
  ihave #Hbf' := Hbf
  iunfold bFile at Hbf'
  icases Hbf' with ⟨-, %hbf⟩
  try wp_auto
  -- `dbp := b.db.Path()`
  wp_apply HPT $$ [$Hbf Hopen Hdg] as ⟨-, Hopen, Hdg⟩
  · iframe Hopen Hdg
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
  -- `b.ForceCommit()`: the mark armed after its commit (`dmark_armObs`)
  ihave Hobs := dmark_armObsM γ P W Pk Pkh Pr md Hk Pr b qo $$ [$Hcmt $Htag Hsr]
  · iunfold srdRight at Hsr; iexact Hsr
  ihave #Hreq := commitReqD_true γ P Pk Pkh Sv b (Pr := Pr) (Hk := Hk)
  wp_apply (lc := 1) (hFC γ P W Pk Pkh Sv Pr Hk b qo iprop(True) (fun _ => iprop(True))
      (ghostVar γ.dmark (1 : Qp).half (some ∅ : Option Data))) $$ [$HbS $Hopen $Hwb1 $Hobs $Hreq]
    as ⟨Hopen, Hmk, -⟩
  -- `b.mu.RLock()` with a reader slot (gap 10), `odb := b.db` (`defragRes`'s quarter), `RUnlock`; (#92 row 6a) the
  -- slot borrowed from the backend's pool with the level-0 token and given back after, before the bulk copy's `Begin`
  imod rdTok_borrowL0 γ P b ⊤ (fun _ _ => CoPset.mem_full) $$ [$Hrd $Hlvl0] with ⟨Hrdt, Hloan⟩
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 Hrdt with Hrdt
  iunfold rdTok at Hrdt
  icases Hrdt with ⟨%rt2, #Hrt2, Hrmu, Hcrt, Hbms⟩
  icombine Hrt Hrt2 gives %Hrte
  subst Hrte
  iunfold bmSlot at Hbms
  icases Hbms with ⟨%db2, #Hbdb2, Hbmu⟩
  wp_apply sync.RWMutex.wp_RLock $$ [$Hsync $Hbmu] as ⟨Hrl, Hdbf⟩
  try wp_auto
  wp_apply sync.RWMutex.wp_RUnlock $$ [$Hsync $Hrl $Hdbf] as Hbmu
  ihave Hrdt : rdTok γ P b $$ [Hrmu Hcrt Hbmu]
  · iunfold rdTok; iexists rt; iframe Hrt Hrmu Hcrt; iunfold bmSlot; iexists db2; iframe Hbdb2 Hbmu
  imod rdTok_giveBackL0 γ P b ⊤ (fun _ _ => CoPset.mem_full) $$ [$Hloan $Hrdt] with Hlvl0
  try wp_auto
  wp_apply (hSince _) $$ [$Hmclk] as %dur1 -
  try wp_auto
  -- the bulk copy: `defragMu`'s sixteenth of the current generation `gd`
  iunfold dfGen at Hdg
  icases Hdg with ⟨Hg16, Hdtok⟩
  icases genCurAt_split' γ.db _ dbr $$ Hg16 with ⟨%gd, Hg16, #Hgat, %hgdb⟩
  subst hgdb
  icases genAt_facts γ.db gd.k gd $$ Hgat with %hgf
  have hgl : gd.names.lvl = 0 := by rw [hgf.2.2]; exact hbf.2
  ihave Hlvl : levelTok gd.names.lvl $$ [Hlvl0]
  · rw [hgl]; iexact Hlvl0
  ihave #HBT : ({{ bOpen γ qo ∗ genCur γ.db (1 : Qp).half.half.half.half (some gd) ∗ levelTok gd.names.lvl ∗
        ghostVar γ.dmark (1 : Qp).half (some ∅ : Option Data) }}
      (App (Val (gd.db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Begin")) (Val #false))
      {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
        (⌜err = GoInterface.nil⌝ ∗ ∃ D : bbolt.Data, bbolt.boltTx tx gd.names 1 (bbolt.TxView.ro D) ∗ ⌜bulkFits D⌝ ∗
          (genCur γ.db (1 : Qp).half.half.half.half (some gd) ∗ bOpen γ qo ∗
            ghostVar γ.dmark (1 : Qp).half (some D : Option Data))) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ (levelTok gd.names.lvl ∗ |NC={⊤}=> genCur γ.db (1 : Qp).half.half.half.half (some gd) ∗
          ∃ D : Data, bOpen γ qo ∗ ghostVar γ.dmark (1 : Qp).half (some D : Option Data))) }}) $$ []
  · iintro !> %Φ' ⟨Ho, Hgc, Hlt, Hmk⟩ HΦ'
    wp_apply (dmark_beginM hBegin γ P W Pk Pkh Pr md Hk path qo (1 : Qp).half.half.half.half gd ∅ g hg1 hbf.1) $$
      [$Hcmt $Ho $Hgc $Hgat $Hlt $Hfv $Hmk] as %tx %err2 Hr
    icases Hr with (⟨%He2, Hgc, %D, Htx, Ho, Hmk, %hwf⟩ | ⟨%He2, Hlt, Hrest⟩)
    · ihave %hfit2 := bbolt.boltTx_fit tx gd.names 1 D $$ Htx
      iapply HΦ'
      ileft
      isplitr
      · ipureintro; exact He2
      iexists D
      iframe Htx Hgc Ho Hmk
      ipureintro; exact bulkFits_of P D hfit2 hwf hsb hkv
    · iapply HΦ'
      iright
      isplitr
      · ipureintro; exact He2
      iframe Hlt Hrest
  wp_apply (hBulk gd.db tmpdb gd.names γt (W64 10000) ν false bulkFits
      iprop(bOpen γ qo ∗ genCur γ.db (1 : Qp).half.half.half.half (some gd) ∗ levelTok gd.names.lvl ∗
        ghostVar γ.dmark (1 : Qp).half (some ∅ : Option Data))
      iprop(levelTok gd.names.lvl ∗ |NC={⊤}=> genCur γ.db (1 : Qp).half.half.half.half (some gd) ∗
          ∃ D : Data, bOpen γ qo ∗ ghostVar γ.dmark (1 : Qp).half (some D : Option Data))
      (fun D => iprop(genCur γ.db (1 : Qp).half.half.half.half (some gd) ∗ bOpen γ qo ∗
        ghostVar γ.dmark (1 : Qp).half (some D : Option Data)))
      (fun _ hD => hD))
    $$ [$Htdb $Htwr $Htcl $HtSt Hopen Hg16 Hlvl Hmk $HBT] as %lkm %err2 ⟨Hlv, Htcl, Hbk⟩
  · iframe #
    iframe Hopen Hg16 Hlvl Hmk
  icases Hbk with (⟨%He2, %D0, %Dt, %lks, %lk, %νb, %sb', %hbk, Hlkm, Hlks, HtSt, HtWr, Hq⟩ |
    ⟨%He2, %D', %νd, %s', HtSt, HtWr⟩)
  rotate_left
  · -- the bulk copy failed: the mark cleared, the temporary database removed, `return err`
    obtain ⟨ei, rfl⟩ : ∃ ei, err2 = GoInterface.ok ei := by
      cases err2 with
      | nil => exact absurd rfl He2
      | ok ei => exact ⟨ei, rfl⟩
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    ihave Hlv : |={⊤}=> (notCrashed ∗ levelTok gd.names.lvl ∗ genCur γ.db (1 : Qp).half.half.half.half (some gd) ∗
        ∃ D : Data, bOpen γ qo ∗ ghostVar γ.dmark (1 : Qp).half (some D : Option Data)) $$ [Hlv Hnc]
    · icases Hlv with (⟨Hlt, (%hn | ⟨%D, Hgc, Ho, Hmk⟩)⟩ | ⟨Hlt, Hr⟩ | ⟨Ho, Hgc, Hlt, Hmk⟩)
      · exact absurd hn He2
      · imodintro; iframe Hnc Hlt Hgc; iexists D; iframe Ho Hmk
      · imod Hr $$ Hnc with ⟨Hnc, Hgc, %D, Ho, Hmk⟩; imodintro; iframe Hnc Hlt Hgc; iexists D; iframe Ho Hmk
      · imodintro; iframe Hnc Hlt Hgc; iexists ∅; iframe Ho Hmk
    imod Hlv with ⟨Hnc, Hlt, Hg16, %Dm, Hopen, Hmk⟩
    imod dmark_clearM γ P W Pk Pkh Pr md Hk (some Dm) $$ [$Hcmt $Hmk] Hnc with ⟨Hnc, Hmk⟩
    imodintro
    iframe Hnc
    try wp_auto
    wp_apply (hCleanup b lg tmpdb γt it d bn j Rr qd qr hb hbnok (fun J hJ => by rw [hbit] at hJ; cases hJ))
      $$ [$Htdb $Htino $Hosinv $Hsh $Hpd $Hbn $Hcp Htcl] as ⟨Hpd, Hcp, %hb', Hbn, -⟩
    · iframe #; ileft; iexact Htcl
    try wp_auto
    iunfold tmpNames at Htn
    imod osNames_merge Rr j (.only [bn]) ((NameSet.only defragTmpList).diff [bn])
        ((NameSet.only defragTmpList).diff []) hb' h2
        (fun x => by
          by_cases hx : x = bn <;> simp [NameSet.Mem, NameSet.diff, hx, (mem_defragTmpList bn).2 hbtmp])
        CoPset.subseteq_top $$ Hsh Hbn Htn with ⟨%h', Htn, -⟩
    ihave Htn : tmpNames j [] 1 h' $$ [Htn]
    · unfold tmpNames; iexact Htn
    wp_apply Hgs
    try wp_auto
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hsync $Hsrw Hmk]
    · iunfold srdRight; iexact Hmk
    try wp_auto
    iapply HΦ
    ihave Hpath := dfPathC_out γ md _ J U $$ Hpath
    iframe Hopen Hpath
    isplitl [Hlt]
    · rw [← hgl]; iexact Hlt
    isplitl [Hdbr Hg16 Hdtok]
    · iunfold defragRes; iexists gd.db; iframe Hdbr; iunfold dfGen; iframe Hdtok
      iapply genCurAt_mk γ.db _ gd; iframe Hg16 Hgat
    iexists h'
    iunfold dfgDir
    rw [onFs_eq]
    iexists Rr, d, bn0, qd, qr
    iframe Hosinv Hsh Hpd Hcp Htn
    ipureintro; exact ⟨hpd, hbn0⟩
  -- the bulk copy succeeded
  subst He2
  ihave Hlvb : levelTok gd.names.lvl $$ [Hlv]
  · icases Hlv with (⟨Hlt, -⟩ | ⟨Hlt, -⟩ | ⟨-, -, Hlt, -⟩) <;> iexact Hlt
  icases Hq with ⟨Hg16, Hopen, Hmk⟩
  try wp_auto
  wp_apply (hSince _) $$ [$Hmclk] as %dur2 -
  try wp_auto
  -- the batch lock, `b.mu`'s write lock, `readTx`'s
  wp_apply (hLockOA γ P W Pk Pr b t qo) $$ [$Hopen] as ⟨%st, Hl, ⟨%Hfo, %Hp0⟩, ⟨HW, HPk, HPr⟩, Hopen⟩
  · iframe #
  try wp_auto
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hsync $Hmug] as ⟨Hmuw, Hbm⟩
  try wp_auto
  wp_apply (hRLock γ P rt) $$ [$Hrg] as ⟨Hrw, Hrr⟩
  try wp_auto
  ihave HlW : batchLockedW γ P b st false $$ [Hl]
  · iapply batchLocked_W γ P b st; iexact Hl
  ihave #Hacc0 := rbAcc_nil (hG := hG) γ (fun n _ v => v = bktOf st.S n) iprop(True) ⊤
  ihave #Hcnt0 := cntLb_zero (GF := GF) γ
  ihave ⟨#Hth, %Hnw⟩ := viewSame_thin γ P st (viewSame_of_freeOk Hfo)
  -- `b.batchTx.unsafeCommit(true)`: the keep-open stop (`m = 1`), paid with a write-back token
  wp_apply (hUC γ P W Pk Pkh Sv Pr Hk b t rt st false true 1 0 iprop(True) (fun _ => iprop(True))
      (vData P (st.C, st.R)) false [] iprop(True) ⊤ 0 iprop(True) CoPset.subseteq_top (fun _ _ => rfl))
    $$ [$HlW $HPk $HPr $Hrr Hwb2 HW] as Hpost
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
    iframe Hwb2 HW
    ipureintro; simp
  try isimp only [↓reduceIte, Nat.one_ne_zero, Bool.false_eq_true] at Hpost
  icases Hpost with ⟨-, -, -, HPk, HPr, -, Hkp, HW⟩
  iunfold kpOut at Hkp
  icases Hkp with ⟨%Sk, %dbk, %nmk, %R0, %cm, %wg, %hSk, HoDBk, Hwrt, ⟨%tx', Htxf⟩, Hrtx, Htok, HRB, Hcm, Hcmm,
    Hwg, Hwgz, Hresume⟩
  -- `b.batchTx.tx = nil`
  try wp_auto
  -- the swap entered: `b.mu`'s writer's eighth of the current generation and `defragRes`'s `dfGen`
  iunfold bmGuard at Hbm
  icases Hbm with ⟨%dbm, Hdbm, Hgm⟩
  ihave %hdbr := typedPointsto_agree_wand _ _ _ dbm gd.db $$ Hdbm Hdbr
  subst hdbr
  ihave Hdg : dfGen γ gd.db $$ [Hg16 Hdtok]
  · iunfold dfGen; iframe Hdtok; iapply genCurAt_mk γ.db _ gd; iframe Hg16 Hgat
  iunfold bOpen at Hopen
  icases Hopen with ⟨Hopn, Hcls⟩
  icases nb_dgv_halves γ.opn qo.half $$ Hopn with ⟨Hopn, Hql⟩
  -- (#92 landing 2b-3 stage 3b) in the backend's mode, under the crash token
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  imod swap_enter_invM γ P W Pk Pkh Pr Hk md qo.half.half qo.half.half dbk gd.db nmk Sk $$
    [$Hcmt $Hopn $HoDBk $Hgm $Hdg $Hql] Hnc
    with ⟨Hnc, %gdk, %hgk, #Hgak, Hopn, Hc1, Hc2, Hswk, Hstk, Hrestk, Hlent, Hclh⟩
  imodintro
  iframe Hnc
  obtain ⟨hgkdb, hgknm, hdbmk⟩ := hgk
  subst hdbmk
  icases genAt_facts γ.db gdk.k gdk $$ Hgak with %hgkf
  have hlk : nmk.lvl = 0 := by rw [← hgknm, hgkf.2.2]; exact hbf.2
  ihave #Hisbk : bbolt.isBolt gd.db nmk $$ []
  · rw [← hgkdb, ← hgknm]; iapply nb_genAt_isBolt γ.db gdk.k gdk $$ Hgak
  -- the mark's facts at the swapped data
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  imod dmark_swapFactsM γ P W Pk Pkh Pr md Hk qo.half.half gdk Sk D0 $$ [$Hcmt $Hc1 $Hswk $Hopn $Hmk] Hnc with
    ⟨Hnc, Hc1, Hswk, Hopn, Hmk, %hmf⟩
  imodintro
  iframe Hnc
  have hcu : ∀ D, D = Sk → catchUpOk D Dt lk := by
    intro D hD; subst hD; exact catchUpOk_of_mark hmf hbk.2.1 hsb
  icases rdRest_split nmk hlk $$ Htok with ⟨Hlvl, Hrds⟩
  -- `catchUpDefrag(b.db, tmpdb, lastKeys, defragLimit)`: the live database's `Begin`, lent the swapper's half of
  -- bbolt's state (#92 landing 2b-3 stage 3b: in either mode, `swap_enter_invM`'s half; no invariant opened)
  ihave #HBT2 : ({{ levelTok nmk.lvl ∗ bbolt.boltState nmk (1 : Qp).half Sk }}
      (App (Val (gd.db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Begin")) (Val #false))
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
    have h' := hBegin false gd.db nmk false (fun p => iprop(bbolt.boltState nmk (1 : Qp).half Sk ∗ ⌜p.1 = Sk⌝)) 1
      false false false
    simp only [bbolt.ncAUd, Bool.false_eq_true, ↓reduceIte] at h'
    wp_apply h' $$ [$Hisbk $Hlt $Hau] as %tx %err4 Hr
    icases Hr with (⟨%He4, -, %D, Htx, %ν', ⟨Hs, %hD⟩, -⟩ | ⟨%He4, -, Hlt, Hau⟩)
    · iapply HΦ'
      ileft
      isplitr
      · ipureintro; exact He4
      iexists D
      iframe Htx Hs
      ipureintro; exact hD
    · iapply HΦ'
      iright
      isplitr
      · ipureintro; exact He4.1
      iframe Hlt
      imod nb_readAU_fire_any nmk (fun p => iprop(bbolt.boltState nmk (1 : Qp).half Sk ∗ ⌜p.1 = Sk⌝)) $$ Hau
        with ⟨%p, Hs, -⟩
      imodintro; iexact Hs
  wp_apply (hCatch gd.db tmpdb lkm nmk γt lks lk (W64 10000) Dt νb sb' (fun D => D = Sk)
      iprop(levelTok nmk.lvl ∗ bbolt.boltState nmk (1 : Qp).half Sk)
      iprop(levelTok nmk.lvl ∗ |={⊤}=> bbolt.boltState nmk (1 : Qp).half Sk)
      (fun _ => bbolt.boltState nmk (1 : Qp).half Sk) hcu)
    $$ [$Hlkm $Hlks $Htdb $HtWr $Htcl $HtSt Hlvl Hstk $HBT2] as %err3 ⟨Hlkm, Hlv2, Htcl, Hcu⟩
  · iframe #
    iframe Hlvl Hstk
    ipureintro; exact ⟨hvoff, hbk.2.2⟩
  try wp_auto
  icases Hcu with (⟨%He3, %Dc, %νc, %hDc, HtSt, HtWr, HSk⟩ | ⟨%He3, %D', %νd, %s', HtSt, HtWr⟩)
  rotate_left
  · -- `catchUpDefrag` failed: the temporary database removed, the swap left at the same generation, the
    -- transactions begun, the locks released, the mark cleared
    obtain ⟨ei, rfl⟩ : ∃ ei, err3 = GoInterface.ok ei := by
      cases err3 with
      | nil => exact absurd rfl He3
      | ok ei => exact ⟨ei, rfl⟩
    ihave Hlv : |={⊤}=> (levelTok nmk.lvl ∗ bbolt.boltState nmk (1 : Qp).half Sk) $$ [Hlv2]
    · icases Hlv2 with (⟨Hlt, (%hn | ⟨%_, Hs⟩)⟩ | ⟨Hlt, Hs⟩)
      · exact absurd hn He3
      · imodintro; iframe Hlt Hs
      · imod Hs with Hs; imodintro; iframe Hlt Hs
    imod Hlv with ⟨Hlt4, HSk⟩
    ihave Htok := rdRest_join nmk $$ [$Hlt4 $Hrds]
    subst hgknm
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    imod swap_back_ownM γ P W Pk Pkh Pr Hk md qo.half.half qo.half.half gdk Sk $$
        [$Hcmt $Hopn $Hgak $Hc1 $Hc2 $Hswk $HSk $Hrestk $Hlent $Hclh] Hnc with ⟨Hnc, Hopn, HoDBk, Hgm, Hdg, Hql⟩
    imodintro
    iframe Hnc
    rw [hgkdb]
    try wp_auto
    wp_apply (hCleanup b lg tmpdb γt it d bn j Rr qd qr hb hbnok (fun J hJ => by rw [hbit] at hJ; cases hJ))
      $$ [$Htdb $Htino $Hosinv $Hsh $Hpd $Hbn $Hcp Htcl] as ⟨Hpd, Hcp, %hb', Hbn, -⟩
    · iframe #; ileft; iexact Htcl
    try wp_auto
    wp_apply (hUB γ.db gdk.names b gd.db (bmQ 1) Sk true) $$ [$Hbc $Hdbm $HoDBk Hwrt] as %txw Hpw
    · iframe #; (try simp only [↓reduceIte]); iexact Hwrt
    try isimp only [↓reduceIte] at Hpw
    icases Hpw with ⟨Hdbm, HoDBk, HisDB, HtxDBw, HWtx⟩
    try wp_auto
    wp_apply (hUB γ.db gdk.names b gd.db (bmQ 1) Sk false) $$ [$Hbc $Hdbm $HoDBk Htok] as %txr Hpr
    · iframe #; (try simp only [Bool.false_eq_true, ↓reduceIte]); iexact Htok
    try isimp only [Bool.false_eq_true, ↓reduceIte] at Hpr
    icases Hpr with ⟨Hdbm, HoDBk, -, HtxDBr, Hlive, Hrds⟩
    try wp_auto
    ihave #HbDB : bDB γ gd.db $$ []
    · iunfold bDB; iexists gdk.k, gdk; iframe Hgak; ipureintro; first | exact hgkdb | exact hgkdb.symm
    imod Hresume $$ %gd.db %gdk.names %txw %txr %R0 %cm %wg %(Or.inl rfl) HoDBk HbDB Htxf HWtx HtxDBw Hrtx Hlive Hrds
      HisDB HRB Hcm Hcmm Hwg Hwgz with ⟨Hrr, %st', Hown, Hph, Hg, -, %Hst'⟩
    ihave Hg := batchGhostAt_take γ P st' $$ Hg
    obtain ⟨Hfo', -, -, hrb', -⟩ := Hst'
    ihave Hl : batchLocked γ P b st' $$ [Hown Hph Hg]
    · unfold batchLocked batchLockedAt; iexists t, gd.db; iframe Ht Hown Hph Hg; ipureintro; exact Hfo'.1
    -- every temporary name back
    iunfold tmpNames at Htn
    imod osNames_merge Rr j (.only [bn]) ((NameSet.only defragTmpList).diff [bn])
        ((NameSet.only defragTmpList).diff []) hb' h2
        (fun x => by
          by_cases hx : x = bn <;> simp [NameSet.Mem, NameSet.diff, hx, (mem_defragTmpList bn).2 hbtmp])
        CoPset.subseteq_top $$ Hsh Hbn Htn with ⟨%h', Htn, -⟩
    ihave Htn : tmpNames j [] 1 h' $$ [Htn]
    · unfold tmpNames; iexact Htn
    -- `return err`: the deferred recover, `readTx.Unlock`, `b.mu.Unlock`, `batchTx.Unlock`, `Set(0)`,
    -- `safeRangeDeleteMu.Unlock`
    wp_apply wp_recoverPanic $$ Hpnc as Hpnc
    try wp_auto
    wp_apply (hRUnlock γ P rt) $$ [$Hrw $Hrr]
    try wp_auto
    ihave Hbm : bmGuard γ.db b 1 $$ [Hdbm Hgm]
    · unfold bmGuard; iexists gd.db; iframe Hdbm Hgm
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hsync $Hmuw $Hbm]
    try wp_auto
    ihave ⟨#Hth', %Hnw'⟩ := viewSame_thin γ P st' (viewSame_of_freeOk Hfo')
    rw [← hrb']
    wp_apply (backend.batchTxBuffered.Unlock.bareR hUnlock γ P W Pk Pr b t st' iprop(True) Hfo'.2.2.2.2.1
        (room_of_freeOk HP Hfo')) $$ [$Hl $Hwb3 HW HPk HPr]
    · iframe #; ileft; iframe HW HPk HPr; (try iframe Hth'); ipureintro; exact Hnw'
    try wp_auto
    wp_apply Hgs
    try wp_auto
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    imod dmark_clearM γ P W Pk Pkh Pr md Hk (some D0) $$ [$Hcmt $Hmk] Hnc with ⟨Hnc, Hmk⟩
    imodintro
    iframe Hnc
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hsync $Hsrw Hmk]
    · iunfold srdRight; iexact Hmk
    try wp_auto
    iapply HΦ
    ihave Hopn := nb_dgv_join γ.opn qo.half $$ [$Hopn $Hql]
    ihave Hpath := dfPathC_out γ md _ J U $$ Hpath
    iframe Hpath
    isplitl [Hopn Hcls]
    · iunfold bOpen; iframe Hopn Hcls
    isplitl [Hlvb]
    · rw [← hgl]; iexact Hlvb
    isplitl [Hdbr Hdg]
    · iunfold defragRes; iexists gd.db; iframe Hdbr Hdg
    iexists h'
    iunfold dfgDir
    rw [onFs_eq]
    iexists Rr, d, bn0, qd, qr
    iframe Hosinv Hsh Hpd Hcp Htn
    ipureintro; exact ⟨hpd, hbn0⟩
  -- the catch-up succeeded: `finishDefrag`
  subst He3
  subst Dc
  ihave Hlt4 : levelTok nmk.lvl $$ [Hlv2]
  · icases Hlv2 with (⟨Hlt, -⟩ | ⟨Hlt, -⟩) <;> iexact Hlt
  ihave Htok := rdRest_join nmk $$ [$Hlt4 $Hrds]
  subst hgknm
  icases genAt_path_eq γ.db gdk.k gdk path hbf.1 $$ Hgak with %hgp
  -- the temporary name is not the database's (`tdbp ≠ dbp`): two whole claims on one name of one directory
  subst hpd
  by_cases hbe : bn = bn0
  · subst hbe
    icases dfPathC_claim γ md _ J U $$ Hpath with ⟨%qp, HpQ, -⟩
    iunfold bPathQ at HpQ
    isimp only [onFs_eq] at HpQ
    icases HpQ with ⟨%i1, -, HnJ⟩
    iunfold nameAtFQJ at HnJ
    icases HnJ with ⟨%R1, %d1, %b1, %dq1, %qc1, %h1, %hp1, -, #Hsh1, Hpd1, -, Hn1⟩
    obtain ⟨hpa, hb1ok, -, -⟩ := hp1
    obtain ⟨rfl, rfl⟩ := child_eq hbnok hb1ok hpa
    imod osSharedInv_roots Rr ⊤ CoPset.subseteq_top $$ Hsh with #Hr
    imod osSharedInv_roots R1 ⊤ CoPset.subseteq_top $$ Hsh1 with #Hr1
    ihave %hj := osPathS_agree_roots Rr R1 d _ _ j J $$ Hr Hr1 Hpd Hpd1
    subst hj
    iexfalso
    iapply nb_names_excl j bn hb h1 qp $$ [$Hbn $Hn1]
  have hne : child d bn ≠ child d bn0 := fun he => hbe (child_eq hbnok hbn0 he).2
  have hpar : parentOf (child d bn) = parentOf (child d bn0) := by
    rw [parentOf_child' _ _ hbnok, parentOf_child' _ _ hbn0]
  have hdbp : child d bn0 = gdk.names.path := hgp.symm
  -- the temporary file's claim (`nameAtFQ`), with halves of the directory's path and call permission
  icases (osPathS_frac Rr d qd.half qd.half j).1 $$ [Hpd] with ⟨Hpd1, Hpd2⟩
  · rw [Qp.half_add_half]; iexact Hpd
  icases (osCallPerm_halves _ qr).1 $$ Hcp with ⟨Hcp1, Hcp2⟩
  ihave HnQ : nameAtFQ (child d bn) 1 it $$ [Hpd2 Hcp2 Hbn]
  · unfold nameAtFQ; iexists Rr, d, bn, DFrac.own qd.half, j, qr.half, hb
    iframe Hosinv Hsh Hpd2 Hcp2 Hbn
    ipureintro; exact ⟨rfl, hbnok, hbit, hfit⟩
  rw [dfPathC_eq γ md (child d bn0) J U]
  -- the resume, for `finishDefrag`'s: `kpOut`'s, at the buffer reset once more
  ihave HresQ : (∀ (db' : Loc) (nm' : DBNames) (txw txr : Loc) (cm' : GoMap) (wg' : Loc),
      ownDBN db' γ.db nm' Sk -∗ bDB γ db' -∗ txFOf t ↦ txw -∗ ownWTx txw nm' Sk Sk -∗ txDB txw nm' db' -∗
      rtxOf (baseOf rt) ↦ txr -∗ txLive txr nm' 1 (bbolt.TxView.ro Sk) -∗ rdRest nm' -∗ isDB db' nm' -∗
      ownRB (rbufOf (baseOf rt)) R0.reset -∗ rbktOf (baseOf rt) ↦ cm' -∗ cm' ↦$ (∅ : GMap w64 Loc) -∗
      rwgOf (baseOf rt) ↦ wg' -∗ wg' ↦ (zero_val sync.WaitGroup) -∗
      |={⊤}=> (rtRes γ P rt 1 ∗ ∃ (db' : Loc) (st' : BSess), sync.ownMutex γ.mu (muOf t) ∗
        batchPhys γ P b t db' st' ∗ batchGhostAt γ P st' true ∗
        ⌜freeOk P st' ∧ rbData P st'.S = rbData P st.S⌝)) $$ [Hresume]
  · iintro %db' %nm' %txw %txr %cm' %wg' Hown Hbdb Htxf Hwtx Htxdb Hrtx Hlive Hrds Hisdb HRB Hcm Hcmm Hwg Hwgz
    imod Hresume $$ %db' %nm' %txw %txr %R0.reset %cm' %wg' %(Or.inr rfl) Hown Hbdb Htxf Hwtx Htxdb Hrtx Hlive Hrds
      Hisdb HRB Hcm Hcmm Hwg Hwgz with ⟨Hrr, %st', Hmo, Hph, Hg, -, %Hst'⟩
    imodintro
    iframe Hrr
    iexists db', st'
    iframe Hmo Hph Hg
    ipureintro; exact ⟨Hst'.1, Hst'.2.2.2.1⟩
  ihave Hdbm : bF go!"db" b ↦{DFrac.own (bmQ 1)} gdk.db $$ [Hdbm]
  · rw [hgkdb]; iexact Hdbm
  ihave Hdbr : bF go!"db" b ↦{DFrac.own (1 : Qp).half.half} gdk.db $$ [Hdbr]
  · rw [hgkdb]; iexact Hdbr
  try wp_auto
  -- (#92 landing 2b-3 stage 3b) `finishDefrag` in the backend's mode
  wp_apply (hFin γ P W Pk Pkh Pr Hk md U b t rt bo tmpdb Loc.null DFrac.discard o gdk Sk J it γt νc false
      (child d bn) (child d bn0)
      now sz1 su1 R0 cm wg iprop(rtRes γ P rt 1 ∗ ∃ (db' : Loc) (st' : BSess), sync.ownMutex γ.mu (muOf t) ∗
        batchPhys γ P b t db' st' ∗ batchGhostAt γ P st' true ∗ ⌜freeOk P st' ∧ rbData P st'.S = rbData P st.S⌝)
      qo.half.half qo.half.half hok hpar hne hdbp)
    $$ [$Hb $Hcmt $Ht $Hrt $Hbo $HoptsM $Hlog2 $Hgak $Hopn $Hc1 $Hc2 $Hswk $HSk $Hrestk $Hlent $Hclh $Hdbm $Hdbr $Hpath
      $Htdb $Htino $Htcl $HtWr $HtSt $HnQ $Htxf $HRB $Hcm $Hrtx $Hwg $Htok $HresQ]
    as %errf ⟨%Hef, ⟨Hrr, %db', %st', Hown, Hph, Hg, %Hst'⟩, -, Hopn, HpQ, Hff, Hbm, Hres, Hql⟩
  subst Hef
  try wp_auto
  -- the histogram, the log
  wp_apply (hSince _) $$ [$Hmclk] as %dur3 -
  try wp_auto
  wp_apply (hSeconds _ _) $$ [$stopTheWorldDuration] as %secs ⟨stopTheWorldDuration, -⟩
  unfold histSpec
  try wp_auto
  wp_apply Hbss
  try wp_auto
  wp_apply hString as %f5 -
  try wp_auto
  wp_apply hDuration as %f6 -
  try wp_auto
  wp_apply hDuration as %f7 -
  try wp_auto
  wp_apply hDuration as %f8 -
  try wp_auto
  wp_apply wp_slice_literal
  try (isplitr; (ipureintro; rfl))
  try iintro %_ ⟨_, -⟩
  try wp_auto
  wp_apply hLInfo lg $$ []
  · iexact Hlgok
  try wp_auto
  -- the batch lock back
  ihave Hg := batchGhostAt_take γ P st' $$ Hg
  obtain ⟨Hfo', hrb'⟩ := Hst'
  ihave Hl : batchLocked γ P b st' $$ [Hown Hph Hg]
  · unfold batchLocked batchLockedAt; iexists t, db'; iframe Ht Hown Hph Hg; ipureintro; exact Hfo'.1
  -- the temporary name free again: its claim, at the directory `j`, merged back
  iunfold fileFreeQ at Hff
  isimp only [onFs_eq] at Hff
  iunfold fileFreeFQ at Hff
  icases Hff with ⟨%R2, %d2, %b2, %dq2, %j2, %qc2, %h3, %hp2, -, #Hsh2, Hpd3, -, Hbn2⟩
  obtain ⟨hpa2, hb2ok, -, -⟩ := hp2
  obtain ⟨rfl, rfl⟩ := child_eq hbnok hb2ok hpa2
  imod osSharedInv_roots Rr ⊤ CoPset.subseteq_top $$ Hsh with #Hr
  imod osSharedInv_roots R2 ⊤ CoPset.subseteq_top $$ Hsh2 with #Hr2
  ihave %hj2 := osPathS_agree_roots Rr R2 d _ _ j j2 $$ Hr Hr2 Hpd1 Hpd3
  subst hj2
  iunfold tmpNames at Htn
  imod osNames_merge Rr j (.only [bn]) ((NameSet.only defragTmpList).diff [bn])
      ((NameSet.only defragTmpList).diff []) h3 h2
      (fun x => by
        by_cases hx : x = bn <;> simp [NameSet.Mem, NameSet.diff, hx, (mem_defragTmpList bn).2 hbtmp])
      CoPset.subseteq_top $$ Hsh Hbn2 Htn with ⟨%h', Htn, -⟩
  ihave Htn : tmpNames j [] 1 h' $$ [Htn]
  · unfold tmpNames; iexact Htn
  -- `return err`: the deferred recover, `readTx.Unlock`, `b.mu.Unlock`, `batchTx.Unlock`, `Set(0)`,
  -- `safeRangeDeleteMu.Unlock`
  wp_apply wp_recoverPanic $$ Hpnc as Hpnc
  try wp_auto
  wp_apply (hRUnlock γ P rt) $$ [$Hrw $Hrr]
  try wp_auto
  wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hsync $Hmuw $Hbm]
  try wp_auto
  ihave ⟨#Hth', %Hnw'⟩ := viewSame_thin γ P st' (viewSame_of_freeOk Hfo')
  rw [← hrb']
  wp_apply (backend.batchTxBuffered.Unlock.bareR hUnlock γ P W Pk Pr b t st' iprop(True) Hfo'.2.2.2.2.1
      (room_of_freeOk HP Hfo')) $$ [$Hl $Hwb3 HW HPk HPr]
  · iframe #; ileft; iframe HW HPk HPr; (try iframe Hth'); ipureintro; exact Hnw'
  try wp_auto
  wp_apply Hgs
  try wp_auto
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  imod dmark_clearM γ P W Pk Pkh Pr md Hk (some D0) $$ [$Hcmt $Hmk] Hnc with ⟨Hnc, Hmk⟩
  imodintro
  iframe Hnc
  wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hsync $Hsrw Hmk]
  · iunfold srdRight; iexact Hmk
  try wp_auto
  iapply HΦ
  ihave Hopn := nb_dgv_join γ.opn qo.half $$ [$Hopn $Hql]
  iframe Hres
  isplitl [Hopn Hcls]
  · iunfold bOpen; iframe Hopn Hcls
  isplitl [Hlvb]
  · rw [← hgl]; iexact Hlvb
  isplitl [HpQ]
  · iexact HpQ
  iexists h'
  iunfold dfgDir
  rw [onFs_eq]
  iexists Rr, d, bn0, qd.half, qr.half
  iframe Hosinv Hsh Hpd1 Hcp1 Htn
  ipureintro; exact ⟨rfl, hbn0⟩

end proof

end EtcdGrove
end Perennial
