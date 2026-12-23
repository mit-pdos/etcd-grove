/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__Snapshot.lean` (backend-snapshot B4,
2026-11-21; until then a trust-boundary axiom, D22 S-f; `notes/backend-snapshot-plan.md`). `b.Snapshot()`
registers the caller's `R` and observation in the commit invariant (`RegSnap.lean`'s `reg_register`)
before its own `Commit()`, whose commit point (or no-op) arms it (`Commit.specCnt`'s counter); then,
read-locking `b.mu` with the slot the caller's `rdTok` lends (`bmSlot`), it begins bbolt's read
transaction (`BeginGlue.lean`'s step, its hook unused), whose update is fired from the commit invariant's half of the committed data `D`, where
the armed registration is taken out (`reg_take`: `R` back, `Q` of `D`) and the invariant's reader lower
bound of the compaction keys' flag read (`fkRd`). The snapshot's two channels are broadcast channels,
`stopc`'s close right in the invariant `snapN` (`InvSnapshot.lean`'s `snapAt`); the warning goroutine
(its own fork's fuel) ticks at an interval at least `minSnapshotWarningTimeout` (positive: the backend's
package fact holds its value) until `stopc` closes, then observes `snapshotTransferSec` and closes
`donec`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Snapshot
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__Commit
public import Spec.go_etcd_io.bbolt.DB__Begin
public import Spec.go_etcd_io.bbolt.Tx__Size
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Fatal
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Duration
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.String
public import Spec.github_com.dustin.go_humanize.Bytes
public import Spec.time.Duration__Seconds
public import Perennial.Spec.time.Now
public import Perennial.Spec.time.Since
public import Perennial.Spec.time.NewTicker
public import Perennial.Spec.time.Ticker__Stop
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BeginGlue
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBatch
import Perennial.Golang.Theory.FloatRound

@[expose] public section

set_option linter.iris.dupNamespace false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [go_etcd_io.bbolt.Assumptions] [go_uber_org.zap.Assumptions] [_root_.Perennial.time.Assumptions]
variable [github_com.dustin.go_humanize.Assumptions]


open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- bbolt's `Tx.Size` of a read transaction in the backend's vocabulary, at `theFs`
(`snapshot__Size.lean`'s glue). -/
private theorem bbolt.snapGlue_TxSizeRo (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Size.spec (GF := GF) (hG := hG)) :
  ∀ (tx : Loc) (γ : DBNames) (q : Qp) (D : backend.Data),
  {{ txLive (GF := GF) tx γ q (bbolt.TxView.ro D) }}
    (App (Val (tx @!! go.GoType.PointerType go_etcd_io.bbolt.Tx.ty @!! go!"Size")) (Val #()))
  {{ (n : w64), RET #n; txLive tx γ q (bbolt.TxView.ro D) }} := by
  intro tx γ q D
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.txLive, onFs_none hfs]
    iintro %Φ H HΦ
    iexfalso; iexact H
  · simp only [backend.txLive, onFs_some hfs]
    iintro %Φ Hl HΦ
    wp_apply (h tx γ q (TxView.ro D)) $$ [$Hl] as %n ⟨Hl, -⟩
    iapply HΦ; iexact Hl

/-- A bulk reader can combine its registered observation with the
record obtained at Begin. The latter is indexed by the same image. -/
theorem backend.backend.Snapshot.wp_proofObserved [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (F : IProp GF)
    (hCommit : backend.batchTxBuffered.Commit.specCnt (GF := GF) (hG := hG))
    (hBegin : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.DB.Begin.spec (GF := GF) (hG := hG))
    (hError : zap.Error.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (hSize : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Size.spec (GF := GF) (hG := hG))
    (hNow : _root_.Perennial.time.Now.spec (GF := GF) (hG := hG))
    (hNewTicker : _root_.Perennial.time.NewTicker.spec (GF := GF) (hG := hG))
    (hStop : _root_.Perennial.time.Ticker.Stop.spec (GF := GF) (hG := hG))
    (hSince : _root_.Perennial.time.Since.spec (GF := GF) (hG := hG))
    (hDuration : zap.Duration.spec (GF := GF) (hG := hG))
    (hInt64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hString : zap.String.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hSeconds : time.Duration.Seconds.spec (GF := GF) (hG := hG)) :
  ∀ [ThreadBoundLe GF (2 ^ 29)] (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (b : Loc) (qo : Qp)
    (R : IProp GF) (A : Data → Prop)
    (Q : VData → GMap (GoString × GoString) GoString → GMap GoString BktData → FkVals → Prop),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackend γ P W Pk b Pr ∗ bOpen γ qo ∗ wbTok γ ∗ (levelTok 0 ∗ F) ∗ rdTok γ P b ∗ R ∗
      □ readObservation γ P W Pk Q (fun D => iprop(⌜obsAt P Q D → A D⌝)) ∗
      □ (∀ (vd : VData) (d : GMap (GoString × GoString) GoString) (r : GMap GoString BktData)
          (v : FkVals),
        ∀ X : VData,
        R -∗ W -∗ Pk -∗ viewAtD γ P vd X -∗ dlsOwn γ X -∗ hkOwn γ d -∗ rbOwn γ r -∗ fkdOwn γ v -∗
          ⌜Q vd d r v⌝) }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"Snapshot")) (Val #()))
  {{ (sp : Loc) (D : Data), RET #(interface.mkOk (go.GoType.PointerType snapshot.ty) #sp);
      (∃ γs : GName, snapOpenQ sp D γs 1 F) ∗ bOpen γ qo ∗ rdTok γ P b ∗ R ∗ fkRd γ P (D, ⟨∅, W64 0⟩) ∗
      ⌜A D⌝ }} := by
  replace hSize := bbolt.snapGlue_TxSizeRo hSize
  intro hTB γ P W Pk Pr b qo R A Q
  wp_start as ⟨#Hb, Hopen, Hwb, Htok, Hrd, HR, #Hread, #Hwand⟩
  -- (D11 (b) layer 2) the backend at its held resources, for its own `Commit()`
  icases isBackend_S γ P W Pk b Pr $$ Hb with ⟨%Pkh, %Sv, %HkC, #HbS⟩
  imod machineClockLb_min with #Hmclk
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hw : obsWand γ P W Pk R Q $$ []
  · unfold obsWand; iexact Hwand
  iclear Hwand
  icases isBackend_cmtInvE γ P W Pk b Pr $$ Hb with ⟨⟨%Pkh', %Hk', %md, #Hcmt, #Htag⟩, %path, %hns⟩
  replace hBegin := bbolt.beginGlue_DBBeginObservedWith F hBegin
    (fun D => iprop(⌜obsAt P Q D → A D⌝)) md Hk'
  ihave #Hb' := HbS
  iunfold isBackendS at Hb'
  icases Hb' with ⟨%t, %rt, %tm, %db, %lg, %h, #Ht, -, -, #Hlg, #Hlgn, -, -, -, -, -, -, -, -, -, -,
    -, #Hmug, #Hisdb, -, ⟨%path', #HdbAt, -⟩, -, -⟩
  -- the package's facts the goroutine reads
  ihave Hi : (backendInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, -, -, -, ⟨%hst, #Hgst, #Hsst⟩, #Hmin, -⟩
  unfold histSpec
  -- (1) the registration
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  imod (reg_registerM γ P W Pk Pkh' Pr qo R Q) $$ [$Hcmt $Hopen $HR $Hw] Hnc with ⟨Hnc, Hopen, %i, %n, Hrg, #Hlb⟩
  imodintro
  iframe Hnc
  wp_auto
  wp_apply wp_with_defer as %defer defer
  -- (2) `b.batchTx.Commit()`, which arms it
  wp_apply (hCommit γ P W Pk Pkh Sv Pr HkC b t qo iprop(True) (fun _ => iprop(True)) n) $$ [$HbS $Ht $Hopen $Hwb $Hlb]
    as ⟨Hopen, -, #Hlb'⟩
  · iapply commitReqD_true
  -- (3) `b.mu.RLock()`, with the slot the caller's reader token lends
  unfold rdTok
  icases Hrd with ⟨%rt2, #Hrt2, Hrmu, Hcr, Hbm⟩
  unfold bmSlot
  icases Hbm with ⟨%db2, #Hbdb2, Hbmu⟩
  ihave %hl0 := bFile_lvl γ path' $$ HdbAt
  wp_apply (lc := 2) sync.RWMutex.wp_RLock $$ [$Hbmu] as ⟨Hrl, Hdbf⟩
  -- (#92 landing 1) the reader's share of `b.mu`'s guard: `b.db` and its share of the current generation
  iunfold bmGuard at Hdbf
  icases Hdbf with ⟨%dbr, Hdbf, Hgq⟩
  wp_auto
  -- (4) `b.db.Begin(false)`, its update fired from the commit invariant
  wp_apply (hBegin dbr γ P W Pk Pkh' Pr path qo _ i n R Q hns hl0.2) $$
    [$Hgq $Htok $Hcmt $Hopen $Hrg $Hlb' $Hlc1 $Hlc2 $Hread] as %tx %err Hr
  icases Hr with (⟨%Herr, %nm, %D, %hnm, Htx, Hrr, #Htxdb, #Hisdb, Hgq, Hopen, HR, #Hfk, %HQ, %HA⟩ | %Herr)
  rotate_left
  · -- an error: `lg.Fatal`
    rcases err with ei | _
    · wp_auto
      wp_apply hError as %f -
      wp_apply wp_slice_literal
      try (isplitr; (ipureintro; rfl))
      try iintro %_ ⟨_, -⟩
      try wp_auto
      wp_apply hFatal lg $$ [] as %v Hf
      · iexact Hlgn
      iexfalso
      iexact Hf
    · exact absurd rfl Herr
  subst Herr
  wp_auto
  -- (5) the channels, as broadcast channels
  wp_apply chan.wp_make1 (V := Unit) as %sc %γsc ⟨#Hsc, %_, Hsoc⟩
  imod alloc_broadcast_chan (E := ⊤) (iprop(True) : IProp GF) γsc sc $$ Hsc Hsoc with Hspend
  icases ownBroadcastChan_open _ _ _ _ $$ Hspend with ⟨%γsb, #Hsbi, Hspend⟩
  ihave #HscU := ownBroadcastChan_close sc γsc iprop(True) Broadcast.Unknown γsb $$ [$Hsbi]
  ihave Hspend := ownBroadcastChan_close sc γsc iprop(True) Broadcast.Pending γsb $$ [$Hsbi $Hspend]
  wp_apply chan.wp_make1 (V := Unit) as %dc %γdc ⟨#Hdc, %_, Hdoc⟩
  imod alloc_broadcast_chan (E := ⊤) (iprop(True) : IProp GF) γdc dc $$ Hdc Hdoc with Hdpend
  icases ownBroadcastChan_open _ _ _ _ $$ Hdpend with ⟨%γdb, #Hdbi, Hdpend⟩
  ihave #HdcU := ownBroadcastChan_close dc γdc iprop(True) Broadcast.Unknown γdb $$ [$Hdbi]
  ihave Hdpend := ownBroadcastChan_close dc γdc iprop(True) Broadcast.Pending γdb $$ [$Hdbi $Hdpend]
  try wp_auto
  -- (6) `tx.Size()`
  wp_apply (hSize tx nm 1 D) $$ [$Htx] as %nb Htx
  try wp_auto
  -- (7) the warning goroutine, its own fork's fuel
  ipersist b
  ipersist stopc
  ipersist donec
  ipersist dbBytes
  wp_apply wp_fork $$ [Hdpend]
  · wp_auto
    wp_apply wp_with_defer as %defer2 defer2
    (try wp_auto)
    wp_apply wp_float64_div as %_ -
    (try wp_auto)
    wp_apply wp_float64_mul as %_ -
    (try wp_auto)
    wp_apply wp_float64_to_int64 as %x -
    have h30 : sint.Z (W64 30000000000) = 30000000000 := by decide
    -- the ticker's interval: at least `minSnapshotWarningTimeout`, positive
    wp_join iprop(∃ d : w64, warningTimeout_ptr ↦ d ∗ ⌜0 < sint.Z d⌝) with [warningTimeout]
      as ⟨%d, warningTimeout, %Hd⟩
    · iexists _; iframe warningTimeout; ipureintro; omega
    · iexists _; iframe warningTimeout; ipureintro; omega
    wp_apply (hNow _) $$ [$Hmclk] as %st -
    wp_apply (lc := 2) hNewTicker d as %tk %tch %γt #Htk
    · ipureintro; exact Hd
    ihave #Htk' := Htk
    iunfold _root_.Perennial.time.isTicker at Htk'
    icases Htk' with ⟨#HtC, #HtI, #HtR, #Htbag⟩
    try wp_auto
    wp_for
    try wp_auto
    wp_apply_core chan.wp_select_blocking
    iapply BigAndL.bigAndL_cons.2
    isplit
    · -- a tick: a warning
      simp only [chan.blockingClausePre]
      iexists _root_.Perennial.time.Time, inferInstance, inferInstance, inferInstance, inferInstance, tch, γt
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply is_bag_is_chan $$ Htbag
      iapply bag_recv_au $$ [$Hlc1 $Hlc2] Htbag
      inext
      iintro %tm0 -
      wp_auto_lc 2
      wp_apply (hSince _) $$ [$Hmclk] as %dur -
      wp_apply hDuration as %f1 -
      wp_apply hInt64 as %f2 -
      wp_apply hBytes as %str -
      wp_apply hString as %f3 -
      wp_apply wp_slice_literal
      try (isplitr; (ipureintro; rfl))
      try iintro %_ ⟨_, -⟩
      try wp_auto
      wp_apply hWarn lg $$ []
      · iexact Hlgn
      wp_for_post
      iframe
    iapply BigAndL.bigAndL_cons.2
    isplit
    · -- `stopc` closed: observe and return
      simp only [chan.blockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, sc, γsc
      isplitr
      · ipureintro; rfl
      isplitr
      · iexact Hsc
      iapply broadcast_chan_receive _ _ _ _ _ $$ HscU
      iintro ⟨-, -⟩
      try wp_auto
      wp_apply (hSince _) $$ [$Hmclk] as %dur -
      wp_apply hSeconds as %secs -
      try wp_auto
      wp_apply Hsst
      wp_for_post
      try wp_auto
      wp_apply hStop tk $$ []
      · iexists tch, γt; iexact Htk
      try wp_auto
      wp_apply (wp_broadcast_chan_close (ty := go.GoType.ChannelType go.ChanDir.sendrecv
        (go.GoType.StructType [])) dc γdc iprop(True)) $$ [$Hdpend] as -
      · imodintro; itrivial
      try wp_auto
      itrivial
    iapply BigAndL.bigAndL_nil.2
    itrivial
  try wp_auto
  -- the snapshot's ghost variable, whole, and its invariant with `stopc`'s close right
  imod (ghostVar_alloc (GF := GF) ((tx, nm) : Loc × DBNames)) with ⟨%γs, Hg⟩
  imod inv_alloc snapN ⊤ iprop((ownBroadcastChan (GF := GF) sc γsc iprop(True) .Pending ∗ (F ∗ ⌜nm.lvl = 0⌝)) ∨
      ghostVar γs 1 (tx, nm)) $$ [Hspend Hrr] with #Hinv
  · inext; ileft; iframe Hspend Hrr
  -- (8) the `*snapshot`, its fields read-only for good
  wp_alloc sp as Hsp
  iStructNamed Hsp
  ipersist Tx
  ipersist stopc
  ipersist donec
  try wp_auto
  -- the deferred `b.mu.RUnlock()`
  ihave Hdbf : bmGuard γ.db b _ $$ [Hdbf Hgq]
  · unfold bmGuard; iexists dbr; iframe Hdbf Hgq
  wp_apply sync.RWMutex.wp_RUnlock $$ [$Hrl $Hdbf] as Hbmu
  try wp_auto
  iapply HΦ
  iframe Hopen HR Hfk
  isplitl [Hg Htx]
  · unfold snapOpenQ
    iexists γs, tx, nm
    iframe Hg Htx
    unfold snapAt
    iexists sc, dc, γsc, γdc
    iframe Tx stopc donec HscU HdcU Hinv
  isplitl [Hrmu Hcr Hbmu]
  · iexists rt2
    iframe Hrt2 Hrmu Hcr
    iexists db2
    iframe Hbmu Hbdb2
  ipureintro; exact HA HQ

/-- The read transaction takes the caller's level-zero slot. Store the chosen
resource `F` with the close right so that `snapshot.Close` returns both. -/
theorem backend.backend.Snapshot.wp_proofWith [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (F : IProp GF)
    (hCommit : backend.batchTxBuffered.Commit.specCnt (GF := GF) (hG := hG))
    (hBegin : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.DB.Begin.spec (GF := GF) (hG := hG))
    (hError : zap.Error.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (hSize : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Size.spec (GF := GF) (hG := hG))
    (hNow : _root_.Perennial.time.Now.spec (GF := GF) (hG := hG))
    (hNewTicker : _root_.Perennial.time.NewTicker.spec (GF := GF) (hG := hG))
    (hStop : _root_.Perennial.time.Ticker.Stop.spec (GF := GF) (hG := hG))
    (hSince : _root_.Perennial.time.Since.spec (GF := GF) (hG := hG))
    (hDuration : zap.Duration.spec (GF := GF) (hG := hG))
    (hInt64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hString : zap.String.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hSeconds : time.Duration.Seconds.spec (GF := GF) (hG := hG)) :
  ∀ [ThreadBoundLe GF (2 ^ 29)] (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (b : Loc) (qo : Qp)
    (R : IProp GF)
    (Q : VData → GMap (GoString × GoString) GoString → GMap GoString BktData → FkVals → Prop),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackend γ P W Pk b Pr ∗ bOpen γ qo ∗ wbTok γ ∗ (levelTok 0 ∗ F) ∗ rdTok γ P b ∗ R ∗
      □ (∀ (vd : VData) (d : GMap (GoString × GoString) GoString) (r : GMap GoString BktData)
          (v : FkVals),
        ∀ X : VData,
        R -∗ W -∗ Pk -∗ viewAtD γ P vd X -∗ dlsOwn γ X -∗ hkOwn γ d -∗ rbOwn γ r -∗ fkdOwn γ v -∗
          ⌜Q vd d r v⌝) }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"Snapshot")) (Val #()))
  {{ (sp : Loc) (D : Data), RET #(interface.mkOk (go.GoType.PointerType snapshot.ty) #sp);
      (∃ γs : GName, snapOpenQ sp D γs 1 F) ∗ bOpen γ qo ∗ rdTok γ P b ∗ R ∗ fkRd γ P (D, ⟨∅, W64 0⟩) ∗
      ⌜Q (sData P D) (hkData P D) (rbData P D) (fkVals D)⌝ }} := by
  intro hTB γ P W Pk Pr b qo R Q
  iintro %Φ ⟨Hpkg, Hb, Hopen, Hwb, Htok, Hrd, HR, #Hw⟩ HΦ
  iapply (backend.backend.Snapshot.wp_proofObserved F hCommit hBegin hError hFatal
    hSize hNow hNewTicker hStop hSince hDuration hInt64 hBytes hString hWarn hSeconds
    γ P W Pk Pr b qo R (fun D => Q (sData P D) (hkData P D) (rbData P D) (fkVals D)) Q) $$ [Hpkg Hb Hopen Hwb Htok Hrd HR] HΦ
  iframe Hpkg Hb Hopen Hwb Htok Hrd HR Hw
  iintro !>
  unfold readObservation
  ileft
  iintro %D
  imodintro
  ipureintro; exact id

/-- `b.Snapshot()`: see the file header. -/
theorem backend.backend.Snapshot.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hCommit : backend.batchTxBuffered.Commit.specCnt (GF := GF) (hG := hG))
    (hBegin : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.DB.Begin.spec (GF := GF) (hG := hG))
    (hError : zap.Error.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (hSize : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.Tx.Size.spec (GF := GF) (hG := hG))
    (hNow : _root_.Perennial.time.Now.spec (GF := GF) (hG := hG))
    (hNewTicker : _root_.Perennial.time.NewTicker.spec (GF := GF) (hG := hG))
    (hStop : _root_.Perennial.time.Ticker.Stop.spec (GF := GF) (hG := hG))
    (hSince : _root_.Perennial.time.Since.spec (GF := GF) (hG := hG))
    (hDuration : zap.Duration.spec (GF := GF) (hG := hG))
    (hInt64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hBytes : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hString : zap.String.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hSeconds : time.Duration.Seconds.spec (GF := GF) (hG := hG)) :
    backend.backend.Snapshot.spec (GF := GF) (hG := hG) := by
  intro hTB γ P W Pk Pr b qo R Q
  unfold snapOpen
  iintro %Φ ⟨Hpkg, Hb, Hopen, Hwb, Htok, Hrest⟩ HΦ
  iapply (backend.backend.Snapshot.wp_proofWith (threadTokFrom 1) hCommit hBegin hError hFatal
    hSize hNow hNewTicker hStop hSince hDuration hInt64 hBytes hString hWarn hSeconds
    γ P W Pk Pr b qo R Q) $$ [Hpkg Hb Hopen Hwb Htok Hrest] HΦ
  iframe Hpkg Hb Hopen Hwb Hrest
  iapply threadTok_level0.1 $$ Htok

end proof

end EtcdGrove
end Perennial
