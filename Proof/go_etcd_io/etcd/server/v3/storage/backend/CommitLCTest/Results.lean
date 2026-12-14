/-
Isolated test of the `£ 1` route for Interval 2 (#92 7707145973):
* Defines `cmtLastLawRLC`, `cmtInvLastRLC`, `cmtInvKcHLC`, `cmtInvMHLC`, and `certKR_step_last_lc`
  (exact twins of `InvBackend.lean`'s definitions, adding a single `£ 1` premise to `cmtLastLawRLC`
  and `certKR_step_last_lc`, with `cmtLastLawRLC_of_cmtLastLawR` weakening existing credit-free laws).
* Proves `cmtK_commitAU_lc` (normal commit) and `cmtK_stopAU_lc` (stop commit): take `£ 1` linearly
  alongside `Hcert`, preserve `£ 1` untouched across `Tx.Commit` AU aborts, and consume `£ 1` ONLY
  on successful `certKR_step_last_lc`.
* Proves `batchTx.commit.wp_proofG_lc` for the real Go `batchTx.commit`: takes `£ 1` from a real
  pure Go step before `bbolt.Tx.Commit` (`wp_auto_lc 1`), keeping `{hlc : HasLC}` polymorphism
  (`BMode.crash` carries `hlc = HasLC.hasLC`) and requiring ZERO extra caller premise for BOTH
  `stop = false` (normal) and `stop = true` (stop, both `pend = 0` and `pend ≠ 0`).

100% additive isolated test module (`Results.lean` under `storage/backend/CommitLCTest/`):
zero edits to `InvBackend.lean`, `CommitK.lean`, `batchTx__commit.lean`, or any shared backend file.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTx__commit
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__begin
public import Spec.time.Duration__Seconds
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Fatal
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBbolt
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RegLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.GuardedSpecs
public import Spec.go_etcd_io.bbolt.Tx__Commit
public import Spec.go_etcd_io.bbolt.Tx__Stats

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend
namespace CommitLCTest

open Iris Iris.BI Iris.ProofMode Fs go_etcd_io.etcd.server.v3.storage.backend go_uber_org

/-! ### 1. Credit-carrying `cmtLastLawRLC`, `cmtInvLastRLC`, `cmtInvKcHLC`, `cmtInvMHLC`, `certKR_step_last_lc` -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

open Classical in
/-- `cmtLastLawR` with one later credit `£ 1` supplied from a real pure step of `batchTx.commit`
before `Tx.Commit`, kept linear across `CommitK` aborts and consumed only on successful commit. -/
def cmtLastLawRLC (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (KB : Data → Data → IProp GF) (Hk Last : Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (Dl Dn S : Data) (X : VData), KB Dl Dn -∗ Last Dn -∗ obsInX γ P W Pk S X -∗
    Pr (rbData P S) -∗ □ Hk S -∗ £ 1 -∗ |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=>
      KB (if S = Dn then Dl else Dn) S ∗ Last S ∗ obsInX γ P W Pk S X ∗ Pr (rbData P S))

instance cmtLastLawRLC_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (KB : Data → Data → IProp GF) (Hk Last : Data → IProp GF) :
    Persistent (cmtLastLawRLC γ P W Pk Pr KB Hk Last) := by
  unfold cmtLastLawRLC; infer_instance

/-- Every existing credit-free `cmtLastLawR` immediately satisfies `cmtLastLawRLC`. -/
theorem cmtLastLawRLC_of_cmtLastLawR (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (KB : Data → Data → IProp GF) (Hk Last : Data → IProp GF) :
    cmtLastLawR γ P W Pk Pr KB Hk Last ⊢ cmtLastLawRLC γ P W Pk Pr KB Hk Last := by
  unfold cmtLastLawR cmtLastLawRLC
  iintro #H !> %Dl %Dn %S %X HK Hl Ho Hr #Hh -
  iapply H $$ %Dl %Dn %S %X HK Hl Ho Hr Hh

/-- `cmtInvLastR` carrying `cmtLastLawRLC`. -/
def cmtInvLastRLC (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) (γt : GName) (Hk : Data → IProp GF) : IProp GF :=
  iprop(∃ Last : Data → IProp GF, ⌜∀ D, Timeless (Last D)⌝ ∗
    cmtLastLawRLC γ P W Pkh Pr KB Hk Last ∗
    inv cmtN iprop(cmtBodyLast γ P W Pk i0 KB γt Last ∨ (crashed ∗ token γt)))

instance cmtInvLastRLC_persistent (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) (γt : GName) (Hk : Data → IProp GF) :
    Persistent (cmtInvLastRLC γ P W Pk Pkh Pr i0 KB γt Hk) := by
  unfold cmtInvLastRLC; infer_instance

/-- `cmtInvKcH` carrying `cmtInvLastRLC`. -/
def cmtInvKcHLC (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (i0 : Fs.Ino) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName) (γt : GName)
    (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(kbStepI KB IC ∗ kbSyncI KB Out ∗
    bModeGic γ gic ∗ savedPredOwn gic DFrac.discard (fun p : Data × Data => IC p.1 p.2) ∗
    bModeGout γ gout ∗ savedPredOwn gout DFrac.discard Out ∗
    cmtInvLastRLC γ P W Pk Pkh Pr i0 KB γt Hk)

instance cmtInvKcHLC_persistent (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName)
    (γt : GName) (Hk : Data → IProp GF) :
    Persistent (cmtInvKcHLC γ P W Pk Pkh Pr i0 KB IC Out gic gout γt Hk) := by
  unfold cmtInvKcHLC; infer_instance

open Classical in
/-- `certKR_step_last` consuming `£ 1` once on the successful commit/stop arm. -/
theorem certKR_step_last_lc (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (F : IProp GF) (KB : Data → Data → IProp GF)
    (Dl Dn S : Data) {Hk Last : Data → IProp GF} [Timeless (KB Dl Dn)] [Timeless (Last Dn)] :
    cmtLastLawRLC γ P W Pk Pr KB Hk Last ∗ certKR γ P W Pk Pr F S Hk ∗ ▷ KB Dl Dn ∗ ▷ Last Dn ∗ F ∗ £ 1
      ={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=∗ KB (if S = Dn then Dl else Dn) S ∗ Last S ∗ F := by
  unfold certKR cmtLastLawRLC
  iintro ⟨#Hl, ⟨%X, %R, %Hs, #Hh⟩, >HK, >Hlast, HF, Hlc⟩
  icases Hs.1 $$ HF with ⟨Ho, HPr, HR⟩
  imod Hl $$ %Dl %Dn %S %X HK Hlast Ho HPr Hh Hlc with ⟨HK, Hlast, Ho, HPr⟩
  imodintro
  iframe HK Hlast
  iapply Hs.2
  iframe Ho HPr HR

/-! ### 2. `CommitK` AUs (`cmtK_commitAU_lc`, `cmtK_stopAU_lc`) keeping `£ 1` linear across aborts -/

open Classical in
/-- Normal crash-mode commit AU: keeps `£ 1` linear across aborts and consumes it ONLY in
`certKR_step_last_lc` on the successful commit step. -/
theorem cmtK_commitAU_lc [Sx : ExtSemantics fsExt] [okx : FsSemOk] [hasx : HasExt fsExt] (nex : FsNoErrAll)
    (hfs : theFs GF = some ⟨Sx, okx, hasx, nex⟩)
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (i0 : Fs.Ino) (KB : Data → Data → IProp GF)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout : GName) (γt : GName) (D S : Data) (n : Nat) (F : IProp GF) (hA : armStep γ P W Pk γ.db.ns F S n)
    (hE : (↑cmtN : CoPset) ⊆ ⊤ \ ↑γ.db.ns) :
    cmtInvKcHLC γ P W Pk Pkh Pr i0 KB IC Out gic gout γt Hk ∗ fkRd γ P (S, ⟨∅, W64 0⟩) ∗ bbolt.boltState γ.db (1 : Qp).half D ∗
        dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ n ∗ certKR γ P W Pkh Pr F S Hk ∗ £ 1 ⊢
      notCrashed -∗ AU <{ ∃∃ (D' : Data) (ν : Nat), bbolt.boltStateV γ.db 1 D' ν }> @ ⊤ \ ↑γ.db.ns, ∅
        <{ ⌜D' = D⌝ ∗ bbolt.boltSynced γ.db ν ∗ bbolt.boltStateV γ.db 1 S (ν + 1),
           COMM notCrashed ∗ bbolt.boltState γ.db (1 : Qp).half S ∗
             dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ (n + 1) }> := by
  iintro ⟨#Hinv, #Hfk, Hs, Hopn, Hi, #Hlb, Hcert, Hlc⟩ Hnc
  iauintro
  unfold atomic_acc
  iunfold cmtInvKcHLC at Hinv
  icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastRLC at HlastInv
  icases HlastInv with ⟨%Last, %htLast, #Hlaw, #Hinv⟩
  iinv Hinv with Hb Hclose; try exact hE
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dc, %Dl, Hk, HK, Hlast, #Hfk0, Hregs, >Hct⟩ | ⟨>#Hst, -⟩)
  rotate_left
  · unfold bStopped
    icombine Hopn Hst gives %Hcb
    exact absurd Hcb.2 (by decide)
  haveI := hKBt Dl Dc
  haveI := htLast Dc
  icases HK with >HK
  ihave Hk := later_mono (dbCrashKeep_take γ.db i0 Dl Dc) $$ Hk
  icases Hk with ⟨%ν, Hh, Hhole⟩
  isimp only [backend.dbHalfV, onFs_some hfs] at Hh
  icases Hh with >Hh
  icases (bbolt.boltState_eq_V γ.db (1 : Qp).half D).1 $$ Hs with ⟨%ν', Hs⟩
  ihave %HD := bbolt.boltStateV_agree γ.db _ _ D Dc ν' ν $$ [Hs Hh]
  · iframe Hs Hh
  obtain ⟨rfl, rfl⟩ := HD
  have hfr : ∀ (X : Data) (μ : Nat), bbolt.boltStateV (GF := GF) γ.db 1 X μ ⊣⊢
      bbolt.boltStateV γ.db (1 : Qp).half X μ ∗ bbolt.boltStateV γ.db (1 : Qp).half X μ := by
    intro X μ
    conv => lhs; rw [← Qp.half_add_half 1]
    exact (bbolt.boltStateV_fractional γ.db X μ).fractional _ _
  ihave Hw := (hfr D ν').2 $$ [Hs Hh]
  · iframe Hs Hh
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hcl
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists D, ν'
  iframe Hw
  isplit
  · -- abort: `Hlc : £ 1` returned untouched alongside `Hcert`!
    iintro Hw
    imod Hcl with -
    icases (hfr D ν').1 $$ Hw with ⟨Hs, Hh⟩
    imod Hclose $$ [Hh Hhole HK Hlast Hregs Hct] with -
    · inext
      ileft
      iunfold cmtBodyLast
      ileft
      iexists D, Dl
      iframe HK Hlast Hregs Hct
      iframe #
      iapply dbCrashKeep_putSame γ.db i0 Dl D ν'
      iframe Hhole
      isimp only [backend.dbHalfV, onFs_some hfs]
      iexact Hh
    imodintro
    iframe Hopn Hi Hnc Hcert Hlc
    iapply (bbolt.boltState_eq_V γ.db (1 : Qp).half D).2
    iexists ν'
    iexact Hs
  · -- commit: `Hlc : £ 1` consumed ONLY here in `certKR_step_last_lc`!
    iintro ⟨-, -, Hw⟩
    imod Hcl with -
    imod (hA D) $$ [$Hi $Hregs $Hlb] with ⟨Hi, Hregs, #Hlb'⟩
    imod certKR_step_last_lc γ P W Pkh Pr F KB Dl D S $$ [$Hlaw $Hcert $HK $Hlast $Hi $Hlc] with ⟨HK, Hlast, Hi⟩
    icases (hfr S (ν' + 1)).1 $$ Hw with ⟨Hs, Hh⟩
    imod Hclose $$ [Hh Hhole HK Hlast Hregs Hct] with -
    · inext
      ileft
      iunfold cmtBodyLast
      ileft
      iexists S, (if S = D then Dl else D)
      iframe HK Hlast Hregs Hct
      iframe #
      iapply dbCrashKeep_putStep γ.db i0 Dl D S ν'
      iframe Hhole
      isimp only [backend.dbHalfV, onFs_some hfs]
      iexact Hh
    imodintro
    iframe Hnc Hopn Hi Hlb'
    iapply (bbolt.boltState_eq_V γ.db (1 : Qp).half S).2
    iexists (ν' + 1)
    iexact Hs

open Classical in
/-- Stopping crash-mode commit AU: keeps `£ 1` linear across aborts and consumes it ONLY in
`certKR_step_last_lc` on the successful stop commit step. -/
theorem cmtK_stopAU_lc [Sx : ExtSemantics fsExt] [okx : FsSemOk] [hasx : HasExt fsExt] (nex : FsNoErrAll)
    (hfs : theFs GF = some ⟨Sx, okx, hasx, nex⟩)
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (i0 : Fs.Ino) (KB : Data → Data → IProp GF)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout : GName) (γt : GName) (D S : Data)
    (F : IProp GF) (hE : (↑cmtN : CoPset) ⊆ ⊤ \ ↑γ.db.ns) :
    cmtInvKcHLC γ P W Pk Pkh Pr i0 KB IC Out gic gout γt Hk ∗ bbolt.boltState γ.db (1 : Qp).half D ∗
        dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ stopPay γ ∗ F ∗ certKR γ P W Pkh Pr F S Hk ∗ £ 1 ⊢
      notCrashed -∗ AU <{ ∃∃ (D' : Data) (ν : Nat), bbolt.boltStateV γ.db 1 D' ν }> @ ⊤ \ ↑γ.db.ns, ∅
        <{ ⌜D' = D⌝ ∗ bbolt.boltSynced γ.db ν ∗ bbolt.boltStateV γ.db 1 S (ν + 1),
           COMM notCrashed ∗ bbolt.boltState γ.db (1 : Qp).half S ∗ bStopped γ ∗ recTok γ ∗ F }> := by
  iintro ⟨#Hinv, Hs, Hopn, Hsp, HF, Hcert, Hlc⟩ Hnc
  iauintro
  unfold atomic_acc
  iunfold cmtInvKcHLC at Hinv
  icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastRLC at HlastInv
  icases HlastInv with ⟨%Last, %htLast, #Hlaw, #Hinv⟩
  iinv Hinv with Hb Hclose; try exact hE
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dc, %Dl, Hk, HK, Hlast, #Hfk0, Hregs, >Hct⟩ | ⟨>#Hst, -⟩)
  rotate_left
  · unfold bStopped
    icombine Hopn Hst gives %Hcb
    exact absurd Hcb.2 (by decide)
  haveI := hKBt Dl Dc
  haveI := htLast Dc
  icases HK with >HK
  ihave Hk := later_mono (dbCrashKeep_take γ.db i0 Dl Dc) $$ Hk
  icases Hk with ⟨%ν, Hh, Hhole⟩
  isimp only [backend.dbHalfV, onFs_some hfs] at Hh
  icases Hh with >Hh
  icases (bbolt.boltState_eq_V γ.db (1 : Qp).half D).1 $$ Hs with ⟨%ν', Hs⟩
  ihave %HD := bbolt.boltStateV_agree γ.db _ _ D Dc ν' ν $$ [Hs Hh]
  · iframe Hs Hh
  obtain ⟨rfl, rfl⟩ := HD
  have hfr : ∀ (X : Data) (μ : Nat), bbolt.boltStateV (GF := GF) γ.db 1 X μ ⊣⊢
      bbolt.boltStateV γ.db (1 : Qp).half X μ ∗ bbolt.boltStateV γ.db (1 : Qp).half X μ := by
    intro X μ
    conv => lhs; rw [← Qp.half_add_half 1]
    exact (bbolt.boltStateV_fractional γ.db X μ).fractional _ _
  ihave Hw := (hfr D ν').2 $$ [Hs Hh]
  · iframe Hs Hh
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hcl
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists D, ν'
  iframe Hw
  isplit
  · -- abort: `Hlc : £ 1` returned untouched alongside `Hcert`!
    iintro Hw
    imod Hcl with -
    icases (hfr D ν').1 $$ Hw with ⟨Hs, Hh⟩
    imod Hclose $$ [Hh Hhole HK Hlast Hregs Hct] with -
    · inext
      ileft
      iunfold cmtBodyLast
      ileft
      iexists D, Dl
      iframe HK Hlast Hregs Hct
      iframe #
      iapply dbCrashKeep_putSame γ.db i0 Dl D ν'
      iframe Hhole
      isimp only [backend.dbHalfV, onFs_some hfs]
      iexact Hh
    imodintro
    iframe Hopn Hsp Hnc HF Hcert Hlc
    iapply (bbolt.boltState_eq_V γ.db (1 : Qp).half D).2
    iexists ν'
    iexact Hs
  · -- stop commit: `Hlc : £ 1` consumed ONLY here in `certKR_step_last_lc`!
    iintro ⟨-, -, Hw⟩
    imod Hcl with -
    imod opn_stop_cmt γ $$ [$Hopn $Hsp] with #Hbs
    imod certKR_step_last_lc γ P W Pkh Pr F KB Dl D S $$ [$Hlaw $Hcert $HK $Hlast $HF $Hlc] with ⟨HK, -, HF⟩
    icases (hfr S (ν' + 1)).1 $$ Hw with ⟨Hs, Hh⟩
    icases recTokF_halves γ $$ Hct with ⟨Hct, Hct2⟩
    imod Hclose $$ [Hh Hhole HK Hct2] with -
    · inext
      ileft
      iunfold cmtBodyLast
      iright
      iframe Hbs
      ileft
      iexists (if S = D then Dl else D), S
      iframe HK Hct2
      iapply dbCrashKeep_putStep γ.db i0 Dl D S ν'
      iframe Hhole
      isimp only [backend.dbHalfV, onFs_some hfs]
      iexact Hh
    imodintro
    iframe Hnc Hbs Hct HF
    iapply (bbolt.boltState_eq_V γ.db (1 : Qp).half S).2
    iexists (ν' + 1)
    iexact Hs

/-- No-op arming in crash mode over `cmtInvKcHLC` (no `£ 1` needed). -/
theorem cmtK_arm_noop_lc [Sx : ExtSemantics fsExt] [okx : FsSemOk] [hasx : HasExt fsExt] (nex : FsNoErrAll)
    (hfs : theFs GF = some ⟨Sx, okx, hasx, nex⟩)
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (i0 : Fs.Ino) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName)
    (γt : GName) (C : Data) (n : Nat) (F : IProp GF) (hA : armStep γ P W Pk γ.db.ns F C n) :
    cmtInvKcHLC γ P W Pk Pkh Pr i0 KB IC Out gic gout γt Hk ∗ bbolt.boltState γ.db (1 : Qp).half C ∗
        dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ n ⊢
      |NC={⊤}=> bbolt.boltState γ.db (1 : Qp).half C ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
        F ∗ cntLb γ (n + 1) := by
  iintro ⟨#Hinv, Hs, Hopn, Hi, #Hlb⟩ Hnc
  iunfold cmtInvKcHLC at Hinv
  icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastRLC at HlastInv
  icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
  iinv Hinv with Hb Hclose
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dc, %Dl, Hk, HK, Hlast, #Hfk0, Hregs, >Hct⟩ | ⟨>#Hst, -⟩)
  rotate_left
  · unfold bStopped
    icombine Hopn Hst gives %Hcb
    exact absurd Hcb.2 (by decide)
  ihave Hk := later_mono (dbCrashKeep_take γ.db i0 Dl Dc) $$ Hk
  icases Hk with ⟨%ν, Hh, Hhole⟩
  isimp only [backend.dbHalfV, onFs_some hfs] at Hh
  icases Hh with >Hh
  icases (bbolt.boltState_eq_V γ.db (1 : Qp).half C).1 $$ Hs with ⟨%ν', Hs⟩
  ihave %HD := bbolt.boltStateV_agree γ.db _ _ C Dc ν' ν $$ [Hs Hh]
  · iframe Hs Hh
  obtain ⟨rfl, rfl⟩ := HD
  have hsub : cmtMask γ.db.ns ⊆ ⊤ \ ↑cmtN := by
    intro x hx
    rw [Iris.Std.LawfulSet.mem_diff] at hx ⊢
    exact ⟨CoPset.mem_full, hx.2⟩
  imod ((hA C).trans (fupd_mask_mono hsub)) $$ [$Hi $Hregs $Hlb] with ⟨Hi, Hregs, #Hlb'⟩
  imod Hclose $$ [Hh Hhole HK Hlast Hregs Hct] with -
  · inext
    ileft
    iunfold cmtBodyLast
    ileft
    iexists C, Dl
    iframe HK Hlast Hregs Hct
    iframe #
    iapply dbCrashKeep_putSame γ.db i0 Dl C ν'
    iframe Hhole
    isimp only [backend.dbHalfV, onFs_some hfs]
    iexact Hh
  imodintro
  iframe Hnc Hopn Hi Hlb'
  iapply (bbolt.boltState_eq_V γ.db (1 : Qp).half C).2
  iexists ν'
  iexact Hs

/-- Resync in crash mode over `cmtInvKcHLC` (no `£ 1` needed). -/
theorem cmtK_sync_lc [Sx : ExtSemantics fsExt] [okx : FsSemOk] [hasx : HasExt fsExt] (nex : FsNoErrAll)
    (hfs : theFs GF = some ⟨Sx, okx, hasx, nex⟩)
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (i0 : Fs.Ino) (KB : Data → Data → IProp GF)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout : GName) (γt : GName) (tx : Loc) (D S : Data) (G : GoString → Nat) :
    cmtInvKcHLC γ P W Pk Pkh Pr i0 KB IC Out gic gout γt Hk ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
        txLive tx γ.db 1 (wView D S G) ⊢
      |NC={⊤}=> dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ txLive tx γ.db 1 (wView D S G) ∗
        □ Out D := by
  iintro ⟨#Hinv, Hopn, Htx⟩ Hnc
  iunfold cmtInvKcHLC at Hinv
  icases Hinv with ⟨-, #Hsync, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastRLC at HlastInv
  icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
  iinv Hinv with Hb Hclose
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dc, %Dl, Hk, HK, Hlast, #Hfk0, Hregs, Hct⟩ | ⟨>#Hst, -⟩)
  rotate_left
  · unfold bStopped
    icombine Hopn Hst gives %Hcb
    exact absurd Hcb.2 (by decide)
  haveI := hKBt Dl Dc
  haveI := htLast Dc
  icases HK with >HK
  ihave Hk := later_mono (dbCrashKeep_take γ.db i0 Dl Dc) $$ Hk
  icases Hk with ⟨%ν, Hh, Hhole⟩
  isimp only [backend.dbHalfV, onFs_some hfs] at Hh
  icases Hh with >Hh
  isimp only [backend.txLive, onFs_some hfs] at Htx
  icases bbolt.boltTx_synced γ.db tx 1 (1 : Qp).half (wView D S G) rfl Dc ν $$ [$Htx $Hh] with
    ⟨Htx, Hh, %hD, #Hsy⟩
  have hD' : D = Dc := hD
  subst hD'
  ihave Hhole : ▷ dbCrashHole γ.db i0 D D ν $$ [Hhole]
  · isimp only [backend.dbCrashHole, onFs_some hfs] at Hhole
    isimp only [backend.dbCrashHole, onFs_some hfs]
    inext
    iapply bbolt.boltCrashHole_synced γ.db i0 Dl D ν $$ [$Hhole $Hsy]
  iunfold kbSyncI at Hsync
  icases Hsync with #Hsync
  imod Hsync $$ %Dl %D HK with ⟨HK, #Hout⟩
  imod Hclose $$ [Hh Hhole HK Hlast Hregs Hct] with -
  · inext
    ileft
    iunfold cmtBodyLast
    ileft
    iexists D, D
    iframe HK Hlast Hregs Hct
    iframe #
    iapply dbCrashKeep_putSame γ.db i0 D D ν
    iframe Hhole
    isimp only [backend.dbHalfV, onFs_some hfs]
    iexact Hh
  imodintro
  iframe Hnc Hopn Hout
  isimp only [backend.txLive, onFs_some hfs]
  iexact Htx

end defs

/-! ### 3. Real Go `batchTx.commit` proof taking `£ 1` from a pure step before `Tx.Commit` (both normal & stop) -/

section commit_proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [go_etcd_io.bbolt.Assumptions] [go_uber_org.zap.Assumptions] [_root_.Perennial.time.Assumptions]

include sem package_sem in
/-- Mode-polymorphic commit invariant (`cmtInvMH` with `cmtInvKcHLC` in `.crash` mode). -/
def cmtInvMHLC (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (md : BMode hlc GF) (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF := by
  cases md with
  | plain => exact cmtInv γ P W Pk
  | crash i0 KB IC Out gic gout γt hh _ =>
    cases hh; exact cmtInvKcHLC γ P W Pk Pkh Pr i0 KB IC Out gic gout γt Hk

include sem package_sem in
instance cmtInvMHLC_persistent (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (md : BMode hlc GF) (Hk : Data → IProp GF) :
    Persistent (cmtInvMHLC γ P W Pk Pkh Pr md Hk) := by
  cases md with
  | plain => unfold cmtInvMHLC; infer_instance
  | crash i0 KB IC Out gic gout γt hh hKBt =>
    cases hh; unfold cmtInvMHLC; infer_instance

private theorem bbolt.Tx.Commit.spec_upd_lc (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
    bbolt.Tx.Commit.spec (GF := GF) (hG := hG)) :
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (nc : Bool) (tx : Loc) (γ : bbolt.BoltName) (T : bbolt.TxView)
    (Q : Nat → IProp GF),
  {{ bbolt.boltTx (GF := GF) tx γ 1 T ∗ ⌜T.rw = true⌝ ∗
      bbolt.ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (D' : bbolt.Data) (ν : Nat), bbolt.boltStateV γ 1 D' ν }> @ ⊤ \ ↑γ.ns, ∅
        <{ ⌜D' = T.base⌝ ∗ bbolt.boltSynced γ ν ∗ bbolt.boltStateV γ 1 T.cur (ν + 1), COMM Q' (ν + 1) }>)) Q }}
    (App (Val (tx @!! go.GoType.PointerType go_etcd_io.bbolt.Tx.ty @!! go!"Commit")) (Val #()))
  {{ (err : GoInterface), RET #err; bbolt.txDone tx ∗ (∃ q, bbolt.txWr tx γ q ∗ bbolt.boltWr γ q false) ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ ν, Q ν ∗ bbolt.boltSynced γ ν) ∨
       (⌜err ≠ GoInterface.nil⌝ ∗
         ((∃ ν, Q ν) ∨ bbolt.ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (D' : bbolt.Data) (ν : Nat), bbolt.boltStateV γ 1 D' ν }> @ ⊤ \ ↑γ.ns, ∅
                <{ ⌜D' = T.base⌝ ∗ bbolt.boltSynced γ ν ∗ bbolt.boltStateV γ 1 T.cur (ν + 1), COMM Q' (ν + 1) }>)) Q))) }} := by
  intro _ _ _ nc tx γ T Q
  iintro %Φ ⟨Hb, %hrw, Hu⟩ HΦ
  iapply (h nc tx γ T Q (bbolt.ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (D' : bbolt.Data) (ν : Nat), bbolt.boltStateV γ 1 D' ν }> @ ⊤ \ ↑γ.ns, ∅
        <{ ⌜D' = T.base⌝ ∗ bbolt.boltSynced γ ν ∗ bbolt.boltStateV γ 1 T.cur (ν + 1), COMM Q' (ν + 1) }>)) Q)) $$ [Hb Hu]
  · iframe Hb Hu
    isplitr
    · ipureintro; exact hrw
    iintro H; iexact H
  iexact HΦ

private theorem bbolt.kvGlue_Tx_Stats_kv_lc (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
    bbolt.Tx.Stats.spec (GF := GF) (hG := hG)) :
  ∀ (tx : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ backend.txDone tx }}
    (App (Val (tx @!! go.GoType.PointerType go_etcd_io.bbolt.Tx.ty @!! go!"Stats")) (Val #()))
  {{ (s : go_etcd_io.bbolt.TxStats), RET #s; True }} := by
  intro tx
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.txDone, onFs_none hfs]
    iintro %Φ ⟨-, H⟩ HΦ
    iexfalso; iexact H
  · simp only [backend.txDone, onFs_some hfs]
    iintro %Φ ⟨-, #Hd⟩ HΦ
    have h' := h tx
    wp_apply h' $$ [$Hd] as %s -
    iapply HΦ; itrivial

/-- Crash-mode `Tx.Commit` glue taking `£ 1` linearly for both `stop = false` (normal) and
`stop = true` (stop), feeding `cmtK_commitAU_lc` / `cmtK_stopAU_lc`. -/
theorem kvGlue_Tx_Commit_crash_lc
    {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
    [sem : go.Semantics]
    [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    [go_etcd_io.bbolt.Assumptions]
    (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.Commit.spec (GF := GF) (hG := hG))
    (i0 : Fs.Ino) (KB : Data → Data → IProp GF) (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn))
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName)
    (db tx : Loc) (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (path : GoString) (stop : Bool)
    (D S : backend.Data) (n : Nat) (F : IProp GF)
    (hA : armStep γ P W Pk γ.db.ns F S n) (hns : γ.db.ns = dbNs path) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ ownDB db γ.db D ∗ backend.txDB tx γ.db db ∗
        ownWTx tx γ.db D S ∗ cmtInvKcHLC γ P W Pk Pkh Pr i0 KB IC Out gic gout γt Hk ∗
        fkRd γ P (S, ⟨∅, W64 0⟩) ∗
        dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
        (if stop then iprop(stopPay γ ∗ F) else iprop(F ∗ cntLb γ n)) ∗
        certKR γ P W Pkh Pr F S Hk ∗ £ 1 }}
      (App (Val (tx @!! go.GoType.PointerType go_etcd_io.bbolt.Tx.ty @!! go!"Commit")) (Val #()))
    {{ (err : GoInterface), RET #err; backend.txDone tx ∗
        ((⌜err = GoInterface.nil⌝ ∗ ownDB db γ.db S ∗ wrTok γ.db ∗
          (if stop then iprop(bStopped γ ∗ recTok γ ∗ F)
           else iprop(dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗
             cntLb γ (n + 1)))) ∨
          ⌜err ≠ GoInterface.nil⌝) }} := by
  have hE : (↑cmtN : CoPset) ⊆ ⊤ \ ↑γ.db.ns := by rw [hns]; exact cmtN_dbNs path
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.ownDB, backend.txLive, backend.ownWTx, backend.ownWTxG,
      backend.txDone, backend.txDB, onFs_none hfs]
    iintro %Φ ⟨-, ⟨H, -⟩⟩ HΦ
    iexfalso; iexact H
  · simp only [backend.ownDB, backend.txLive, backend.ownWTx,
      backend.ownWTxG, backend.wTxWr, backend.wrTok, backend.txDone,
      backend.txDB, onFs_some hfs]
    iintro %Φ ⟨-, ⟨#Hdb, Hs, Hrest⟩, #Hd, ⟨%G, Hl, #Hw1⟩, #Hinv, #Hfk, Hopn, Hsp, Hcert, Hlc⟩ HΦ
    cases stop
    · -- normal commit (`stop = false`)
      simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hsp with ⟨Hi, #Hlb⟩
      ihave Hau := cmtK_commitAU_lc nex hfs γ P W Pk Pkh Pr Hk i0 KB hKBt IC Out gic gout γt D S n F hA hE $$
        [$Hinv $Hfk $Hs $Hopn $Hi $Hlb $Hcert $Hlc]
      have h' := bbolt.Tx.Commit.spec_upd_lc h true tx γ.db (wView D S G)
        (fun _ => iprop(bbolt.boltState γ.db (1 : Qp).half S ∗
          dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ (n + 1)))
      simp only [bbolt.ncAUd, wView.proj_rw, wView.proj_base, wView.proj_cur] at h'
      wp_apply h' $$ [$Hl $Hau] as %err ⟨#Hdn, Hwq, Hr⟩
      iapply HΦ; iframe Hdn
      icases Hr with (⟨%He, %νc, ⟨Hs, Hopn, Hi, #Hlb'⟩, -⟩ | ⟨%He, -⟩)
      · ileft; isplitr; · ipureintro; exact He
        iframe Hs Hdb Hrest Hopn Hi Hlb'
        iapply (backend.boltWr_back tx γ.db) $$ Hw1 Hwq
      · iright; ipureintro; exact He
    · -- stop commit (`stop = true`)
      simp only [↓reduceIte]
      icases Hsp with ⟨Hsp, HF⟩
      ihave Hau := cmtK_stopAU_lc nex hfs γ P W Pk Pkh Pr Hk i0 KB hKBt IC Out gic gout γt D S F hE $$
        [$Hinv $Hs $Hopn $Hsp $HF $Hcert $Hlc]
      have h' := bbolt.Tx.Commit.spec_upd_lc h true tx γ.db (wView D S G)
        (fun _ => iprop(bbolt.boltState γ.db (1 : Qp).half S ∗ bStopped γ ∗ recTok γ ∗ F))
      simp only [bbolt.ncAUd, wView.proj_rw, wView.proj_base, wView.proj_cur] at h'
      wp_apply h' $$ [$Hl $Hau] as %err ⟨#Hdn, Hwq, Hr⟩
      iapply HΦ; iframe Hdn
      icases Hr with (⟨%He, %νc, ⟨Hs, #Hbs, Hct, HF⟩, -⟩ | ⟨%He, -⟩)
      · ileft; isplitr; · ipureintro; exact He
        iframe Hs Hdb Hrest Hbs Hct HF
        iapply (backend.boltWr_back tx γ.db) $$ Hw1 Hwq
      · iright; ipureintro; exact He

private theorem cmt_arm_noop_crash_lc
    {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
    [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (db : Loc)
    (C : backend.Data) (n : Nat) (F : IProp GF) (hA : armStep γ P W Pk γ.db.ns F C n)
    (i0 : Fs.Ino) (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout γt : GName) {Hk : Data → IProp GF} :
    cmtInvKcHLC γ P W Pk Pkh Pr i0 KB IC Out gic gout γt Hk ∗ ownDB db γ.db C ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ n ⊢
    |NC={⊤}=> ownDB db γ.db C ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      F ∗ cntLb γ (n + 1) := by
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.ownDB, onFs_none hfs]
    iintro ⟨-, H, -⟩
    iexfalso; iexact H
  · simp only [backend.ownDB, onFs_some hfs]
    iintro ⟨#Hinv, ⟨#Hdb, Hs, Hrest⟩, Hopn, Hi, #Hlb⟩ Hnc
    imod cmtK_arm_noop_lc nex hfs γ P W Pk Pkh Pr Hk i0 KB IC Out gic gout γt C n F hA $$
      [$Hinv $Hs $Hopn $Hi $Hlb] Hnc with ⟨Hnc, Hs, Hopn, Hi, #Hlb'⟩
    imodintro
    iframe Hnc Hdb Hs Hrest Hopn Hi Hlb'

private theorem cmt_sync_crash_lc
    {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
    [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (tx : Loc) (D S : backend.Data)
    (i0 : Fs.Ino) (KB : Data → Data → IProp GF) (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn))
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName)
    {Hk : Data → IProp GF} :
    cmtInvKcHLC γ P W Pk Pkh Pr i0 KB IC Out gic gout γt Hk ∗ bModeTag γ (some i0) ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ ownWTx tx γ.db D S ⊢
    |NC={⊤}=> dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ ownWTx tx γ.db D S ∗ bSynced γ D := by
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.ownWTx, backend.ownWTxG, backend.txLive, onFs_none hfs]
    iintro ⟨-, -, -, %G, H, -⟩
    iexfalso; iexact H
  · simp only [backend.ownWTx, backend.ownWTxG]
    iintro ⟨#Hinv, #Htag, Hopn, %G, Hl, #Hw⟩ Hnc
    imod cmtK_sync_lc nex hfs γ P W Pk Pkh Pr Hk i0 KB hKBt IC Out gic gout γt tx D S G $$
      [$Hinv $Hopn $Hl] Hnc with ⟨Hnc, Hopn, Hl, #Hout⟩
    imodintro
    iframe Hnc Hopn
    isplitl [Hl]
    · iexists G; iframe Hl Hw
    unfold bSynced
    iright
    iexists gout, Out
    iframe Hout
    iunfold cmtInvKcHLC at Hinv
    icases Hinv with ⟨-, -, -, -, #Hg, #Hs, -⟩
    iframe Hg Hs

/-- Exact twin of `backend.batchTx.commit.specG` in crash mode with `cmtInvKcHLC`:
**ZERO extra caller premise** (no `£ 1` in caller precondition!). -/
abbrev batchTx_commit_specG_crash_lc
    {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
    [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions] : Prop :=
  ∀ (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (b t db : Loc) (st : BSess)
    (stop : Bool) (n : Nat) (F : IProp GF)
    (i0 : Fs.Ino) (KB : Data → Data → IProp GF) (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn))
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName),
  armStep γ P W Pk γ.db.ns F st.S n →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackendG G γ P W Pk b Pr ∗
      cmtInvKcHLC γ P W Pk Pkh Pr i0 KB IC Out gic gout γt Hk ∗
      bModeTag γ (some i0) ∗ bF go!"batchTx" b ↦□ t ∗ btW γ t st ∗ ownDB db γ.db st.C ∗
      txDB st.tx γ.db db ∗
      sync.ownRWMutex (bF go!"mu" b) (fun q => bF go!"db" b ↦{DFrac.own q} db) ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      (if stop then iprop(stopPay γ ∗ F) else iprop(F ∗ cntLb γ n)) ∗
      certKR γ P W Pkh Pr F st.S Hk ∗
      fkRd γ P (st.S, ⟨∅, W64 0⟩) ∗
      ⌜st.pend = W64 0 → st.S = st.C⌝ }}
    (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"commit")) (Val #stop))
  {{ RET #(); sync.ownRWMutex (bF go!"mu" b) (fun q => bF go!"db" b ↦{DFrac.own q} db) ∗
      ((⌜st.pend = W64 0 ∧ stop = false⌝ ∗ btW γ t st ∗ ownDB db γ.db st.C ∗ txDB st.tx γ.db db ∗
          dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ (n + 1) ∗ bSynced γ st.S) ∨
       (⌜¬ (st.pend = W64 0 ∧ stop = false)⌝ ∗ ownDB db γ.db st.S ∗ pendOf t ↦ W64 0 ∗
        ∃ tx' : Loc, txFOf t ↦ tx' ∗
          (if stop then iprop(bStopped γ ∗ (∃ t, bModeTag γ t ∗ stopOutM γ t st.S) ∗ F)
           else iprop(ownWTx tx' γ.db st.S st.S ∗ txDB tx' γ.db db ∗
             dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ (n + 1) ∗ bSynced γ st.S)))) }}

/-- **Isolated proof of real Go `batchTx.commit` taking `£ 1` from a real pure step before `Tx.Commit`**:
* Takes `£ 1` via `wp_auto_lc 1` from the real pure Go steps in `batchTx.commit` before `Tx.Commit`.
* Threads `£ 1` linearly into `kvGlue_Tx__Commit_crash_lc` (`cmtK_commitAU_lc` / `cmtK_stopAU_lc`),
  preserving `£ 1` across AU aborts and consuming it ONLY on successful `certKR_step_last_lc`.
* Covers **both normal (`stop = false`) and stop (`stop = true`, both `pend = 0` and `pend ≠ 0`)**
  with ZERO extra caller premise! -/
theorem batchTx_commit_wp_proofG_crash_lc
    {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
    [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    [go_etcd_io.bbolt.Assumptions] [go_uber_org.zap.Assumptions] [_root_.Perennial.time.Assumptions]
    (hCommit : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.Commit.spec (GF := GF) (hG := hG))
    (hStats : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.Stats.spec (GF := GF) (hG := hG))
    (hSeconds : time.Duration.Seconds.spec (GF := GF) (hG := hG))
    (hError : zap.Error.spec (GF := GF) (hG := hG))
    (hFatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (hBegin : backend.backend.begin.spec (GF := GF) (hG := hG)) :
    batchTx_commit_specG_crash_lc (GF := GF) (hG := hG) := by
  replace hStats := bbolt.kvGlue_Tx_Stats_kv_lc hStats
  intro G γ P W Pk Pkh Pr Hk b t db st stop n F i0 KB hKBt IC Out gic gout γt hArm
  wp_start as ⟨#Hb, #Hcmt, #Htag, #Ht, Hw, Hown, #Htxdb, Hmu, Hopn, Hsp, Hcert, #HfkS, %hSC⟩
  imod machineClockLb_min with #Hmclk
  icases isBackendG_cmtInvE G γ P W Pk b Pr $$ Hb with ⟨-, %path, %hns⟩
  icases isBackendG_bt G γ P W Pk b t Pr $$ [Hb Ht] with
    ⟨%db0, %lg, %h, %Pkh0, %Sv0, %HkC0, #Hbe, #Hlg, #Hlgn, #-, #-, #-, #-, #-, #-, %HP⟩
  · iframe #
  icases isBackendG_b G γ P W Pk b Pr $$ Hb with ⟨%t', %rt, %db1, %lg', #-, #-, #-, #-, #Hmi, #-⟩
  ihave #Hbc := isBackendG_beginCtx G γ P W Pk b Pr $$ Hb
  ihave Hi : (backendInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨⟨%h1, #Hg1, #Hs1⟩, ⟨%h2, #Hg2, #Hs2⟩, ⟨%h3, #Hg3, #Hs3⟩, ⟨%h4, #Hg4, #Hs4⟩, -⟩
  unfold histSpec
  unfold btW
  icases Hw with ⟨Htxf, Hpend, Hwtx⟩
  icases ownWTx_live st.tx γ.db st.C st.S $$ Hwtx with ⟨%Tw, Hlive, Hback⟩
  icases persistent_entails_right (txLive_nonnull st.tx γ.db 1 Tw) $$ Hlive with ⟨%Hnn, Hlive⟩
  ihave Hwtx := Hback $$ Hlive
  -- Take `£ 1` from a real pure Go step in `batchTx.commit` before the branch and `Tx.Commit`!
  wp_auto_lc 1
  irename Hlc1 => Hlc
  rw [decide_eq_false Hnn]
  wp_auto
  by_cases hA : st.pend = W64 0 ∧ stop = false
  · obtain ⟨hA1, rfl⟩ := hA
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hsp with ⟨Hi, #Hlb⟩
    have hSC' := hSC hA1
    rw [hSC']
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    imod cmt_arm_noop_crash_lc γ P W Pk Pkh Pr db st.C n F (by rw [← hSC']; exact hArm)
        i0 KB IC Out gic gout γt $$ [$Hcmt $Hown $Hopn $Hi $Hlb] Hnc with ⟨Hnc, Hown, Hopn, Hi, #Hlb'⟩
    imod cmt_sync_crash_lc γ P W Pk Pkh Pr st.tx st.C st.C i0 KB hKBt IC Out gic gout γt $$
      [$Hcmt $Htag $Hopn $Hwtx] Hnc with ⟨Hnc, Hopn, Hwtx, #Hsyn⟩
    imodintro
    iframe Hnc
    rw [hA1]
    wp_auto
    iapply HΦ
    iframe Hmu
    ileft
    iframe
    iframe #
    ipureintro
    exact ⟨rfl, trivial⟩
  have Hnot := hA
  wp_if_destruct
  · -- Branch 1: `pend = 0 ∧ stop = true` (stopping commit)
    cases stop
    · exact absurd ⟨Hif, rfl⟩ hA
    try wp_auto
    wp_apply (time.wp_Now _) $$ [$Hmclk] as %start -
    wp_apply (kvGlue_Tx_Commit_crash_lc hCommit i0 KB hKBt IC Out gic gout γt
        db st.tx γ P W Pk Pkh Pr Hk path true st.C st.S n F hArm hns) $$
      [$Hown $Htxdb $Hwtx $Hcmt $HfkS $Hopn $Hsp $Hcert $Hlc] as %err ⟨#Hdone, Hr⟩
    wp_apply (hStats st.tx) $$ [$Hdone] as %s1 -
    wp_apply hSeconds as %f1 -
    wp_apply Hs1
    wp_apply (hStats st.tx) $$ [$Hdone] as %s2 -
    wp_apply hSeconds as %f2 -
    wp_apply Hs2
    wp_apply (hStats st.tx) $$ [$Hdone] as %s3 -
    wp_apply hSeconds as %f3 -
    wp_apply Hs3
    wp_apply (time.wp_Since _) $$ [$Hmclk] as %d -
    wp_apply hSeconds as %f4 -
    wp_apply Hs4
    wp_apply (wp_commitsAdd b (W64 1)) $$ [$Hmi] as %nc -
    icases Hr with (⟨%Herr, Hown, Hwr, Hx⟩ | %Herr)
    · subst Herr
      wp_auto
      try wp_auto
      iapply HΦ
      iframe Hmu
      iright
      iframe Hown Hpend
      isplitr
      · ipureintro; exact Hnot
      iexists _
      iframe Htxf
      simp only [↓reduceIte]
      icases Hx with ⟨#Hbs, Hso, HF⟩
      iframe Hbs HF
      iexists some i0
      simp only [stopOutM]
      iframe Htag Hso
    · rcases err with ei | _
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
  · -- Branch 2: `pend ≠ 0` (BOTH normal `stop = false` AND stop `stop = true`)
    try wp_auto
    wp_apply (time.wp_Now _) $$ [$Hmclk] as %start -
    wp_apply (kvGlue_Tx_Commit_crash_lc hCommit i0 KB hKBt IC Out gic gout γt
        db st.tx γ P W Pk Pkh Pr Hk path stop st.C st.S n F hArm hns) $$
      [$Hown $Htxdb $Hwtx $Hcmt $HfkS $Hopn $Hsp $Hcert $Hlc] as %err ⟨#Hdone, Hr⟩
    wp_apply (hStats st.tx) $$ [$Hdone] as %s1 -
    wp_apply hSeconds as %f1 -
    wp_apply Hs1
    wp_apply (hStats st.tx) $$ [$Hdone] as %s2 -
    wp_apply hSeconds as %f2 -
    wp_apply Hs2
    wp_apply (hStats st.tx) $$ [$Hdone] as %s3 -
    wp_apply hSeconds as %f3 -
    wp_apply Hs3
    wp_apply (time.wp_Since _) $$ [$Hmclk] as %d -
    wp_apply hSeconds as %f4 -
    wp_apply Hs4
    wp_apply (wp_commitsAdd b (W64 1)) $$ [$Hmi] as %nc -
    icases Hr with (⟨%Herr, Hown, Hwr, Hx⟩ | %Herr)
    · subst Herr
      wp_auto
      cases stop
      · -- normal commit (`stop = false`)
        try wp_auto
        simp only [Bool.false_eq_true, ↓reduceIte]
        icases Hx with ⟨Hopn, HF, #Hlb'⟩
        iapply wp_ncfupd_post _ _ rfl
        wp_apply (hBegin γ.db b db st.S true) $$ [$Hmu $Hown Hwr] as %tx' ⟨Hmu, Hown, #Htxdb', Hwtx'⟩
        · iframe #
          simp only [↓reduceIte]
          iexact Hwr
        iintro Hnc
        imod cmt_sync_crash_lc γ P W Pk Pkh Pr tx' st.S st.S i0 KB hKBt IC Out gic gout γt $$
          [$Hcmt $Htag $Hopn $Hwtx'] Hnc with ⟨Hnc, Hopn, Hwtx', #Hsyn⟩
        imodintro
        iframe Hnc
        iapply HΦ
        iframe Hmu
        iright
        iframe Hown Hpend
        isplitr
        · ipureintro; simpa using Hnot
        iexists _
        iframe Htxf
        iframe
        iframe #
      · -- stop commit (`stop = true`)
        try wp_auto
        iapply HΦ
        iframe Hmu
        iright
        iframe Hown Hpend
        isplitr
        · ipureintro; exact Hnot
        iexists _
        iframe Htxf
        simp only [↓reduceIte]
        icases Hx with ⟨#Hbs, Hso, HF⟩
        iframe Hbs HF
        iexists some i0
        simp only [stopOutM]
        iframe Htag Hso
    · rcases err with ei | _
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

end commit_proof

end CommitLCTest
end backend
end EtcdGrove
end Perennial
