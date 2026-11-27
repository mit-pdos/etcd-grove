/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/newSnapshot.lean` (pr-nocrash/etcd-21776: the
part of `backend__Snapshot.lean`'s proof after bbolt's `Begin`, moved with the code). The snapshot's two
channels are broadcast channels, `stopc`'s close right returned for `backend.Snapshot`'s invariant `snapN`;
the warning goroutine (its own fork's fuel) ticks at an interval at least `minSnapshotWarningTimeout`
(positive: the backend's package fact holds its value) until `stopc` closes, then observes
`snapshotTransferSec` and closes `donec`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.newSnapshot
public import Spec.go_etcd_io.bbolt.Tx__Size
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
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBatch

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

/-- `newSnapshot(lg, tx)`: see the file header. -/
theorem backend.newSnapshot.wp_proof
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
    backend.newSnapshot.spec (GF := GF) (hG := hG) := by
  replace hSize := bbolt.snapGlue_TxSizeRo hSize
  intro lg tx γd D
  wp_start as ⟨#Hlgn, Htx⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  -- the package's facts the goroutine reads
  ihave Hi : (backendInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, -, -, -, ⟨%hst, #Hgst, #Hsst⟩, #Hmin⟩
  unfold histSpec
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
  wp_apply (hSize tx γd 1 D) $$ [$Htx] as %nb Htx
  try wp_auto
  -- (7) the warning goroutine, its own fork's fuel
  ipersist lg
  ipersist tx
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
    wp_apply wp_ArbitraryInt as %x -
    have h30 : sint.Z (W64 30000000000) = 30000000000 := by decide
    -- the ticker's interval: at least `minSnapshotWarningTimeout`, positive
    wp_join iprop(∃ d : w64, warningTimeout_ptr ↦ d ∗ ⌜0 < sint.Z d⌝) with [warningTimeout]
      as ⟨%d, warningTimeout, %Hd⟩
    · iexists _; iframe warningTimeout; ipureintro; omega
    · iexists _; iframe warningTimeout; ipureintro; omega
    wp_apply hNow as %st -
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
      wp_apply hSince as %dur -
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
      wp_apply hSince as %dur -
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
  iapply HΦ
  iframe Htx Hspend HscU HdcU

end proof

end EtcdGrove
end Perennial
