/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__Snapshot.lean` (backend-snapshot B4,
2026-11-21; until then a trust-boundary axiom, D22 S-f; `notes/backend-snapshot-plan.md`). `b.Snapshot()`
registers the caller's `R` and observation in the commit invariant (`RegSnap.lean`'s `reg_register`)
before its own `Commit()`, whose commit point (or no-op) arms it (`Commit.specCnt`'s counter); then,
read-locking `b.mu` with the slot the caller's `rdTok` lends (`bmSlot`), it begins bbolt's read
transaction, whose update is fired from the commit invariant's half of the committed data `D`, where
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
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RegSnap
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBatch
import Proof.FloatToInt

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

private instance fkRd_timeless (γ : BNames) (P : BParams) (rv : RView) :
    Timeless (fkRd (GF := GF) γ P rv) := by
  unfold fkRd fkRdF fkVR; infer_instance

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- bbolt's `DB.Begin(false)` outside the batch lock, in the backend's vocabulary, at `theFs`: the
read update is fired from the commit invariant's half of the committed data `D` (the backend open, so
not stopped), where the caller's armed registration is taken out (`reg_take`: `R` back, `Q` of `D`)
and the invariant's reader lower bound of the compaction keys' flag at `D` read. -/
private theorem bbolt.snapGlue_DBBegin (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.DB.Begin.spec (GF := GF) (hG := hG)) :
  ∀ (db : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (path : GoString) (qo : Qp) (i n : Nat)
    (R : IProp GF) (Q : ObsQ),
  γ.db.ns = dbNs path → γ.db.lvl = 0 →
  {{ isDB db γ.db ∗ threadTok ∗ cmtInv γ P W Pk ∗ bOpen γ qo ∗ regTok γ P i n R Q ∗
      cntLb γ (n + 1) ∗ £ 1 ∗ £ 1 }}
    (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Begin")) (Val #false))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ D : backend.Data, txLive tx γ.db 1 (bbolt.TxView.ro D) ∗ rdRest γ.db ∗
        bOpen γ qo ∗ R ∗ fkRd γ P (D, ⟨∅, W64 0⟩) ∗ ⌜obsAt P Q D⌝) ∨
      ⌜err ≠ GoInterface.nil⌝ }} := by
  intro db γ P W Pk path qo i n R Q hns hl0
  have hE : (↑cmtN : CoPset) ⊆ ⊤ \ ↑γ.db.ns := by rw [hns]; exact cmtN_dbNs path
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.isDB, onFs_none hfs]
    iintro %Φ ⟨H, -⟩ HΦ
    iexfalso; iexact H
  · simp only [backend.isDB, backend.txLive, onFs_some hfs]
    iintro %Φ ⟨#Hdb, Htok, #Hinv, Hopen, Hrg, #Hlb, Hlc1, Hlc2⟩ HΦ
    ihave Hau : AU <{ ∃∃ (q : Qp) (D : backend.Data), bbolt.boltState γ.db q D }> @ ⊤ \ ↑γ.db.ns, ∅
        <{ bbolt.boltState γ.db q D,
           COMM bOpen γ qo ∗ R ∗ fkRd γ P (D, ⟨∅, W64 0⟩) ∗ ⌜obsAt P Q D⌝ }> $$
        [Hopen Hrg Hlc1 Hlc2]
    · iauintro
      unfold atomic_acc
      iunfold cmtInv at Hinv
      iinv Hinv with Hb Hclose
      try exact hE
      iunfold cmtBody at Hb
      icases Hb with (⟨%Dc, >Hh, >#Hfk, Hregs⟩ | >#Hst)
      rotate_left
      · iexfalso
        iapply bOpen_stopped γ qo $$ [$Hopen $Hst]
      isimp only [backend.dbHalf, onFs_some hfs] at Hh
      iapply fupd_mask_intro Std.LawfulSet.empty_subset
      iintro Hcl
      isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
      iexists (1 : Qp).half, Dc
      iframe Hh
      isplit
      · iintro Hh
        imod Hcl with -
        imod Hclose $$ [Hh Hregs] with -
        · inext
          iunfold cmtBody
          ileft
          iexists Dc
          isimp only [backend.dbHalf, onFs_some hfs]
          iframe Hh Hregs Hfk
        imodintro
        iframe Hopen Hrg Hlc1 Hlc2
      · iintro Hh
        imod Hcl with -
        imod (reg_take γ P W Pk i n R Q Dc _) $$ [$Hrg $Hlb $Hlc1 $Hlc2 $Hregs] with ⟨Hregs, HR, %HQ⟩
        imod Hclose $$ [Hh Hregs] with -
        · inext
          iunfold cmtBody
          ileft
          iexists Dc
          isimp only [backend.dbHalf, onFs_some hfs]
          iframe Hh Hregs Hfk
        imodintro
        iframe Hopen HR Hfk
        ipureintro; exact HQ
    ihave Hau := bbolt.readAU_of_unversioned γ.db _ $$ Hau
    have h' := h false db γ.db false (fun p => iprop(bOpen γ qo ∗ R ∗ fkRd γ P (p.1, ⟨∅, W64 0⟩) ∗
      ⌜obsAt P Q p.1⌝)) 1 false
    simp only [bbolt.ncAUd, Bool.false_eq_true, ↓reduceIte] at h'
    icases rdRest_split γ.db hl0 $$ Htok with ⟨Htok, Hrr⟩
    wp_apply h' $$ [$Hdb $Htok $Hau] as %tx %err Hr
    icases Hr with (⟨%He, -, %D, Htx, %ν, Hq, -⟩ | ⟨%He, -, -⟩)
    · iapply HΦ
      ileft
      isplitr; · ipureintro; exact He
      iexists D
      iframe Htx Hq Hrr
    · iapply HΦ
      iright; ipureintro; exact He.1

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- (G1, 2026-11-28) **`snapGlue_DBBegin` in crash mode**: the record lends its half at its version, of which a
quarter is given to bbolt's read update (unversioned) and a quarter kept, whose agreement recovers the version when
the quarter comes back, so that the record is put back whole (`_putSame`). -/
private theorem bbolt.snapGlue_DBBeginK (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.DB.Begin.spec (GF := GF) (hG := hG)) (i0 : Fs.Ino) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName) (γt : GName) :
  ∀ (db : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (path : GoString) (qo : Qp) (i n : Nat)
    (R : IProp GF) (Q : ObsQ),
  γ.db.ns = dbNs path → γ.db.lvl = 0 →
  {{ isDB db γ.db ∗ threadTok ∗ cmtInvKc γ P W Pk i0 KB IC Out gic gout γt ∗ bOpen γ qo ∗ regTok γ P i n R Q ∗
      cntLb γ (n + 1) ∗ £ 1 ∗ £ 1 }}
    (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Begin")) (Val #false))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ D : backend.Data, txLive tx γ.db 1 (bbolt.TxView.ro D) ∗ rdRest γ.db ∗
        bOpen γ qo ∗ R ∗ fkRd γ P (D, ⟨∅, W64 0⟩) ∗ ⌜obsAt P Q D⌝) ∨
      ⌜err ≠ GoInterface.nil⌝ }} := by
  intro db γ P W Pk path qo i n R Q hns hl0
  have hE : (↑cmtN : CoPset) ⊆ ⊤ \ ↑γ.db.ns := by rw [hns]; exact cmtN_dbNs path
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.isDB, onFs_none hfs]
    iintro %Φ ⟨H, -⟩ HΦ
    iexfalso; iexact H
  · simp only [backend.isDB, backend.txLive, onFs_some hfs]
    iintro %Φ ⟨#Hdb, Htok, #Hinv, Hopen, Hrg, #Hlb, Hlc1, Hlc2⟩ HΦ
    have hq : ∀ (X : backend.Data) (μ : Nat), bbolt.boltStateV (GF := GF) γ.db (1 : Qp).half X μ ⊣⊢
        bbolt.boltStateV γ.db (1 : Qp).half.half X μ ∗ bbolt.boltStateV γ.db (1 : Qp).half.half X μ := by
      intro X μ
      conv => lhs; rw [← Qp.half_add_half ((1 : Qp).half)]
      exact (bbolt.boltStateV_fractional γ.db X μ).fractional _ _
    ihave Hau : iprop(notCrashed -∗ AU <{ ∃∃ (q : Qp) (D : backend.Data), bbolt.boltState γ.db q D }> @ ⊤ \ ↑γ.db.ns, ∅
        <{ bbolt.boltState γ.db q D,
           COMM notCrashed ∗ bOpen γ qo ∗ R ∗ fkRd γ P (D, ⟨∅, W64 0⟩) ∗ ⌜obsAt P Q D⌝ }>) $$
        [Hopen Hrg Hlc1 Hlc2]
    · iintro Hnc
      iauintro
      unfold atomic_acc
      iunfold cmtInvKc at Hinv
      icases Hinv with ⟨-, -, -, -, -, -, -, #Hinv⟩
      iinv Hinv with Hb Hclose
      try exact hE
      imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
      iunfold cmtBodyK at Hb
      icases Hb with (⟨%Dc, %Dl, Hk, HK, >#Hfk, Hregs, Hct⟩ | ⟨>#Hst, -⟩)
      rotate_left
      · iexfalso
        iapply bOpen_stopped γ qo $$ [$Hopen $Hst]
      ihave Hk := later_mono (dbCrashKeep_take γ.db i0 Dl Dc) $$ Hk
      icases Hk with ⟨%ν, Hh, Hhole⟩
      isimp only [backend.dbHalfV, onFs_some hfs] at Hh
      icases Hh with >Hh
      icases (hq Dc ν).1 $$ Hh with ⟨Hq1, Hq2⟩
      iapply fupd_mask_intro Std.LawfulSet.empty_subset
      iintro Hcl
      isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
      iexists (1 : Qp).half.half, Dc
      isplitl [Hq1]
      · iapply (bbolt.boltState_eq_V γ.db (1 : Qp).half.half Dc).2
        iexists ν
        iexact Hq1
      isplit
      · iintro Hq1
        imod Hcl with -
        icases (bbolt.boltState_eq_V γ.db (1 : Qp).half.half Dc).1 $$ Hq1 with ⟨%ν', Hq1⟩
        ihave %HD := bbolt.boltStateV_agree γ.db _ _ Dc Dc ν' ν $$ [Hq1 Hq2]
        · iframe Hq1 Hq2
        obtain ⟨-, rfl⟩ := HD
        ihave Hh := (hq Dc ν').2 $$ [Hq1 Hq2]
        · iframe Hq1 Hq2
        imod Hclose $$ [Hh Hhole HK Hregs Hct] with -
        · inext
          ileft
          iunfold cmtBodyK
          ileft
          iexists Dc, Dl
          iframe HK Hregs Hfk Hct
          iapply dbCrashKeep_putSame γ.db i0 Dl Dc ν'
          iframe Hhole
          isimp only [backend.dbHalfV, onFs_some hfs]
          iexact Hh
        imodintro
        iframe Hnc Hopen Hrg Hlc1 Hlc2
      · iintro Hq1
        imod Hcl with -
        icases (bbolt.boltState_eq_V γ.db (1 : Qp).half.half Dc).1 $$ Hq1 with ⟨%ν', Hq1⟩
        ihave %HD := bbolt.boltStateV_agree γ.db _ _ Dc Dc ν' ν $$ [Hq1 Hq2]
        · iframe Hq1 Hq2
        obtain ⟨-, rfl⟩ := HD
        ihave Hh := (hq Dc ν').2 $$ [Hq1 Hq2]
        · iframe Hq1 Hq2
        imod (reg_take γ P W Pk i n R Q Dc _) $$ [$Hrg $Hlb $Hlc1 $Hlc2 $Hregs] with ⟨Hregs, HR, %HQ⟩
        imod Hclose $$ [Hh Hhole HK Hregs Hct] with -
        · inext
          ileft
          iunfold cmtBodyK
          ileft
          iexists Dc, Dl
          iframe HK Hregs Hfk Hct
          iapply dbCrashKeep_putSame γ.db i0 Dl Dc ν'
          iframe Hhole
          isimp only [backend.dbHalfV, onFs_some hfs]
          iexact Hh
        imodintro
        iframe Hnc Hopen HR Hfk
        ipureintro; exact HQ
    have h' := h true db γ.db false (fun p => iprop(bOpen γ qo ∗ R ∗ fkRd γ P (p.1, ⟨∅, W64 0⟩) ∗
      ⌜obsAt P Q p.1⌝)) 1 false
    simp only [bbolt.ncAUd, Bool.false_eq_true, ↓reduceIte] at h'
    icases rdRest_split γ.db hl0 $$ Htok with ⟨Htok, Hrr⟩
    wp_apply h' $$ [$Hdb $Htok Hau] as %tx %err Hr
    · iintro Hnc
      iapply bbolt.readAU_of_unversioned γ.db (fun D => iprop(notCrashed ∗ bOpen γ qo ∗ R ∗
        fkRd γ P (D, ⟨∅, W64 0⟩) ∗ ⌜obsAt P Q D⌝))
      iapply Hau
      iexact Hnc
    icases Hr with (⟨%He, -, %D, Htx, %ν, Hq, -⟩ | ⟨%He, -, -⟩)
    · iapply HΦ
      ileft
      isplitr; · ipureintro; exact He
      iexists D
      iframe Htx Hq Hrr
    · iapply HΦ
      iright; ipureintro; exact He.1

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- (G1) **`snapGlue_DBBegin` in the backend's mode**. -/
private theorem bbolt.snapGlue_DBBeginM (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.DB.Begin.spec (GF := GF) (hG := hG)) (md : BMode HasLC.hasLC GF) :
  ∀ (db : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (path : GoString) (qo : Qp) (i n : Nat)
    (R : IProp GF) (Q : ObsQ),
  γ.db.ns = dbNs path → γ.db.lvl = 0 →
  {{ isDB db γ.db ∗ threadTok ∗ cmtInvM γ P W Pk md ∗ bOpen γ qo ∗ regTok γ P i n R Q ∗
      cntLb γ (n + 1) ∗ £ 1 ∗ £ 1 }}
    (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Begin")) (Val #false))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ D : backend.Data, txLive tx γ.db 1 (bbolt.TxView.ro D) ∗ rdRest γ.db ∗
        bOpen γ qo ∗ R ∗ fkRd γ P (D, ⟨∅, W64 0⟩) ∗ ⌜obsAt P Q D⌝) ∨
      ⌜err ≠ GoInterface.nil⌝ }} := by
  cases md with
  | plain => simp only [cmtInvM]; exact bbolt.snapGlue_DBBegin h
  | crash i0 KB IC Out gic gout γt _ _ => simp only [cmtInvM]; exact bbolt.snapGlue_DBBeginK h i0 KB IC Out gic gout γt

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
  sorry -- D11 probe

end proof

end EtcdGrove
end Perennial
