/-
(G1, 2026-11-28) **The commit point in crash mode**: bbolt's commit update fired through the crash-mode commit
invariant `cmtInvKc` (`InvBackend.lean`, "The crash mode"), whose committed half is bbolt's crash record
`dbCrashKeep` (C-I1). The record lends its half at its version (`dbCrashKeep_take`), bbolt's `Tx.Commit` gives the
data back at the next version, and the record takes it back (`dbCrashKeep_putStep`; `_putSame` on an abort), the
client payload `KB` moved by its one-update commit law (`kbCmtLaw`, lead 12, #92; until then `kbStepI` with the certificate of the new data, K-15; T10's `kbStep.law` without the batch lock's view, which a payload
reading the committed data will add). `batchTx__commit.lean`'s plain commit point, `kvGlue_Tx__Commit_kv`'s
ordinary case, is the model. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RegLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

open Classical in
/-- **An ordinary commit point in crash mode** (G1): with the crash-mode commit invariant, the batch lock's half of
`boltState` at `D`, its quarter of the open flag (which rules out the stopped case), the readers' lower bound at
the new data `S` and the arming frame, bbolt's versioned commit update (its commit's pre-version synced mark, B8′,
dropped): on commit the batch lock's half is at `S`,
the record at `S` (its fallback `D` unless the commit kept the data), every registration armed there and the
counter up by one (as `kvGlue_Tx__Commit_kv`'s ordinary case). -/
theorem cmtK_commitAU [Sx : ExtSemantics fsExt] [okx : FsSemOk] [hasx : HasExt fsExt] (nex : FsNoErrAll)
    (hfs : theFs GF = some ⟨Sx, okx, hasx, nex⟩)
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (gd : Gen)
    (KB : Data → Data → IProp GF)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout : GName) (γt : GName) (D S : Data) (n : Nat) (F : IProp GF) (hA : armStep γ P W Pk γ.db.ns F S n)
    (hE : (↑cmtN : CoPset) ⊆ ⊤ \ ↑gd.names.ns)
    (o' : Option (GMap (GoString × GoString) GoString)) (X' : GMap (GoString × GoString) GoString) (hb : ∀ X, o' = some X → X = X') (hs : mkStep P D S X') :
    cmtInvKcH γ P W Pk Pkh Pr KB IC Out gic gout γt Hk ∗ genCur γ.db (1 : Qp).half.half (some gd) ∗ fkRd γ P (S, ⟨∅, W64 0⟩) ∗ bbolt.boltState gd.names (1 : Qp).half D ∗
        dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ n ∗ certKR γ P W Pkh Pr F S Hk ∗ £ 1 ∗
        ghostVar γ.dpd (1 : Qp).half o' ⊢
      notCrashed -∗ AU <{ ∃∃ (D' : Data) (ν : Nat), bbolt.boltStateV gd.names 1 D' ν }> @ ⊤ \ ↑gd.names.ns, ∅
        <{ ⌜D' = D⌝ ∗ bbolt.boltSynced gd.names ν ∗ bbolt.boltStateV gd.names 1 S (ν + 1),
           COMM notCrashed ∗ genCur γ.db (1 : Qp).half.half (some gd) ∗ bbolt.boltState gd.names (1 : Qp).half S ∗
             dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ (n + 1) ∗
             ghostVar γ.dpd (1 : Qp).half (some X') }> := by
  iintro ⟨#Hinv, Hgc, #Hfk, Hs, Hopn, Hi, #Hlb, Hcert, Hlc, Hdp⟩ Hnc
  iauintro
  unfold atomic_acc
  iunfold cmtInvKcH at Hinv
  icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastR at HlastInv
  icases HlastInv with ⟨%Last, %htLast, #Hlaw, #Hinv⟩
  iinv Hinv with Hb Hclose <;> try exact hE
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dc, %Dl, %i0, Hq, Hk, HK, Hlast, #Hfk0, Hregs, >Hct, >Hdm⟩ | Hsw | ⟨>#Hst, -⟩)
  rotate_left
  · imod cmtSwapL_gen _ _ _ _ _ _ _ _ $$ [$Hsw $Hgc] with Hf
    iexfalso; iexact Hf
  · unfold bStopped
    icombine Hopn Hst gives %Hcb
    exact absurd Hcb.2 (by decide)
  haveI := hKBt Dl Dc
  haveI := htLast Dc
  icases HK with >HK
  ihave Hk := later_mono (dbCrashKeep_take γ.db i0 Dl Dc) $$ Hk
  icases Hk with ⟨%ν, %nm, Hh, Hhole⟩
  iunfold dbHalfVN at Hh
  icases Hh with ⟨%gd', >Hc', >%hg', Hh⟩
  icases genCur_agree' γ.db _ _ _ _ $$ [$Hgc $Hc'] with ⟨Hgc, Hc', %Hag⟩
  injection Hag with Hag
  subst Hag
  obtain ⟨hnm, hns⟩ := hg'
  subst hnm
  try rw [hns]
  isimp only [onFs_some hfs] at Hh
  icases Hh with >Hh
  icases (bbolt.boltState_eq_V gd.names (1 : Qp).half D).1 $$ Hs with ⟨%ν', Hs⟩
  ihave %HD := bbolt.boltStateV_agree gd.names _ _ D Dc ν' ν $$ [Hs Hh]
  · iframe Hs Hh
  obtain ⟨rfl, rfl⟩ := HD
  have hfr : ∀ (X : Data) (μ : Nat), bbolt.boltStateV (GF := GF) gd.names 1 X μ ⊣⊢
      bbolt.boltStateV gd.names (1 : Qp).half X μ ∗ bbolt.boltStateV gd.names (1 : Qp).half X μ := by
    intro X μ
    conv => lhs; rw [← Qp.half_add_half 1]
    exact (bbolt.boltStateV_fractional gd.names X μ).fractional _ _
  ihave Hw := (hfr D ν').2 $$ [Hs Hh]
  · iframe Hs Hh
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hcl
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists D, ν'
  iframe Hw
  isplit
  · -- abort: the halves back, the record whole again
    iintro Hw
    imod Hcl with -
    icases (hfr D ν').1 $$ Hw with ⟨Hs, Hh⟩
    imod Hclose $$ [Hq Hh Hc' Hhole HK Hlast Hregs Hct Hdm] with -
    · inext
      ileft
      iunfold cmtBodyLast
      ileft
      iexists D, Dl, i0
      iframe Hq
      iframe HK Hlast Hregs Hct Hdm
      iframe #
      iapply dbCrashKeep_putSame γ.db gd.names i0 Dl D ν'
      iframe Hhole
      iunfold dbHalfVN
      iexists gd
      iframe Hc'
      isplitr
      · ipureintro; exact ⟨rfl, hns⟩
      isimp only [onFs_some hfs]
      iexact Hh
    imodintro
    iframe Hgc Hopn Hi Hnc Hcert Hlc Hdp
    iapply (bbolt.boltState_eq_V gd.names (1 : Qp).half D).2
    iexists ν'
    iexact Hs
  · -- commit: the halves at `S` (one version up), the record stepped (K-15: by the step law, with the
    -- certificate of `S`), the registrations armed
    iintro ⟨-, -, Hw⟩
    imod Hcl with -
    imod (hA D) $$ [$Hi $Hregs $Hlb] with ⟨Hi, Hregs, #Hlb'⟩
    imod certKR_step_last γ P W Pkh Pr F KB Dl D S $$ [$Hlaw $Hcert $Hlc $HK $Hlast $Hi] with ⟨HK, Hlast, Hi⟩
    -- (#92 landing 2b-3 stage 2) the mark steps with the commit, as in plain mode
    imod dmarkOk_commit γ P D S X' o' hs hb $$ Hdm Hdp with ⟨Hdm, Hdp⟩
    icases (hfr S (ν' + 1)).1 $$ Hw with ⟨Hs, Hh⟩
    imod Hclose $$ [Hq Hh Hc' Hhole HK Hlast Hregs Hct Hdm] with -
    · inext
      ileft
      iunfold cmtBodyLast
      ileft
      iexists S, (if S = D then Dl else D), i0
      iframe Hq
      iframe HK Hlast Hregs Hct Hdm
      iframe #
      iapply dbCrashKeep_putStep γ.db gd.names i0 Dl D S ν'
      iframe Hhole
      iunfold dbHalfVN
      iexists gd
      iframe Hc'
      isplitr
      · ipureintro; exact ⟨rfl, hns⟩
      isimp only [onFs_some hfs]
      iexact Hh
    imodintro
    iframe Hgc Hnc Hopn Hi Hlb' Hdp
    iapply (bbolt.boltState_eq_V gd.names (1 : Qp).half S).2
    iexists (ν' + 1)
    iexact Hs

/-- **A no-op commit arms the registrations, in crash mode** (G1; `batchTx__commit.lean`'s `cmt_arm_noop`):
nothing pending, the writer's contents the committed data `C`, so the batch lock's inputs at it arm every
registration there, the counter up by one, the record untouched. The batch lock's half at `C` agrees with the
record's. -/
theorem cmtK_arm_noop [Sx : ExtSemantics fsExt] [okx : FsSemOk] [hasx : HasExt fsExt] (nex : FsNoErrAll)
    (hfs : theFs GF = some ⟨Sx, okx, hasx, nex⟩)
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (gd : Gen)
    (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName)
    (γt : GName) (C : Data) (n : Nat) (F : IProp GF) (hA : armStep γ P W Pk γ.db.ns F C n) :
    cmtInvKcH γ P W Pk Pkh Pr KB IC Out gic gout γt Hk ∗ genCur γ.db (1 : Qp).half.half (some gd) ∗ bbolt.boltState gd.names (1 : Qp).half C ∗
        dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ n ⊢
      |NC={⊤}=> genCur γ.db (1 : Qp).half.half (some gd) ∗ bbolt.boltState gd.names (1 : Qp).half C ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
        F ∗ cntLb γ (n + 1) := by
  iintro ⟨#Hinv, Hgc, Hs, Hopn, Hi, #Hlb⟩ Hnc
  iunfold cmtInvKcH at Hinv
  icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastR at HlastInv
  icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
  iinv Hinv with Hb Hclose
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dc, %Dl, %i0, Hq, Hk, HK, Hlast, #Hfk0, Hregs, >Hct⟩ | Hsw | ⟨>#Hst, -⟩)
  rotate_left
  · imod cmtSwapL_gen _ _ _ _ _ _ _ _ $$ [$Hsw $Hgc] with Hf
    iexfalso; iexact Hf
  · unfold bStopped
    icombine Hopn Hst gives %Hcb
    exact absurd Hcb.2 (by decide)
  -- the record's committed data is the batch lock's `C` (its half, lent and put back)
  ihave Hk := later_mono (dbCrashKeep_take γ.db i0 Dl Dc) $$ Hk
  icases Hk with ⟨%ν, %nm, Hh, Hhole⟩
  iunfold dbHalfVN at Hh
  icases Hh with ⟨%gd', >Hc', >%hg', Hh⟩
  icases genCur_agree' γ.db _ _ _ _ $$ [$Hgc $Hc'] with ⟨Hgc, Hc', %Hag⟩
  injection Hag with Hag
  subst Hag
  obtain ⟨hnm, hns⟩ := hg'
  subst hnm
  try rw [hns]
  isimp only [onFs_some hfs] at Hh
  icases Hh with >Hh
  icases (bbolt.boltState_eq_V gd.names (1 : Qp).half C).1 $$ Hs with ⟨%ν', Hs⟩
  ihave %HD := bbolt.boltStateV_agree gd.names _ _ C Dc ν' ν $$ [Hs Hh]
  · iframe Hs Hh
  obtain ⟨rfl, rfl⟩ := HD
  have hsub : cmtMask γ.db.ns ⊆ ⊤ \ ↑cmtN := by
    intro x hx
    rw [Iris.Std.LawfulSet.mem_diff] at hx ⊢
    exact ⟨CoPset.mem_full, hx.2⟩
  imod ((hA C).trans (fupd_mask_mono hsub)) $$ [$Hi $Hregs $Hlb] with ⟨Hi, Hregs, #Hlb'⟩
  imod Hclose $$ [Hq Hh Hc' Hhole HK Hlast Hregs Hct] with -
  · inext
    ileft
    iunfold cmtBodyLast
    ileft
    iexists C, Dl, i0
    iframe Hq
    iframe HK Hlast Hregs Hct
    iframe #
    iapply dbCrashKeep_putSame γ.db gd.names i0 Dl C ν'
    iframe Hhole
    iunfold dbHalfVN
    iexists gd
    iframe Hc'
    isplitr
    · ipureintro; exact ⟨rfl, hns⟩
    isimp only [onFs_some hfs]
    iexact Hh
  imodintro
  iframe Hgc Hnc Hopn Hi Hlb'
  iapply (bbolt.boltState_eq_V gd.names (1 : Qp).half C).2
  iexists ν'
  iexact Hs

/-- (d6 (3b), 2026-12-07) **The resync after a commit, in crash mode**: the batch transaction's live writer (its view
begun at the committed data `D`) knows `D`'s version synced (bbolt's `boltTx_synced`: the writer's registration carries
the synced mark of its base version), so the record, whose committed data is `D` (the writer's quarter of the committed
state agrees with the record's half), falls back to its own data (`boltCrashHole_synced`), and the payload resyncs to
`(D, D)` by the opener's law (`kbSyncI`), giving the client's output `Out D`. The batch lock's quarter of the open flag
rules out the stopped side. -/
theorem cmtK_sync [Sx : ExtSemantics fsExt] [okx : FsSemOk] [hasx : HasExt fsExt] (nex : FsNoErrAll)
    (hfs : theFs GF = some ⟨Sx, okx, hasx, nex⟩)
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (gd : Gen)
    (KB : Data → Data → IProp GF)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout : GName) (γt : GName) (tx : Loc) (D S : Data) (G : GoString → Nat) :
    cmtInvKcH γ P W Pk Pkh Pr KB IC Out gic gout γt Hk ∗ genCur γ.db (1 : Qp).half.half (some gd) ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
        txLive tx gd.names 1 (wView D S G) ⊢
      |NC={⊤}=> genCur γ.db (1 : Qp).half.half (some gd) ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ txLive tx gd.names 1 (wView D S G) ∗
        □ Out D := by
  iintro ⟨#Hinv, Hgc, Hopn, Htx⟩ Hnc
  iunfold cmtInvKcH at Hinv
  icases Hinv with ⟨-, #Hsync, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastR at HlastInv
  icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
  iinv Hinv with Hb Hclose
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dc, %Dl, %i0, Hq, Hk, HK, Hlast, #Hfk0, Hregs, Hct⟩ | Hsw | ⟨>#Hst, -⟩)
  rotate_left
  · imod cmtSwapL_gen _ _ _ _ _ _ _ _ $$ [$Hsw $Hgc] with Hf
    iexfalso; iexact Hf
  · unfold bStopped
    icombine Hopn Hst gives %Hcb
    exact absurd Hcb.2 (by decide)
  haveI := hKBt Dl Dc
  haveI := htLast Dc
  icases HK with >HK
  ihave Hk := later_mono (dbCrashKeep_take γ.db i0 Dl Dc) $$ Hk
  icases Hk with ⟨%ν, %nm, Hh, Hhole⟩
  iunfold dbHalfVN at Hh
  icases Hh with ⟨%gd', >Hc', >%hg', Hh⟩
  icases genCur_agree' γ.db _ _ _ _ $$ [$Hgc $Hc'] with ⟨Hgc, Hc', %Hag⟩
  injection Hag with Hag
  subst Hag
  obtain ⟨hnm, hns⟩ := hg'
  subst hnm
  try rw [hns]
  isimp only [onFs_some hfs] at Hh
  icases Hh with >Hh
  isimp only [backend.txLive, onFs_some hfs] at Htx
  icases bbolt.boltTx_synced gd.names tx 1 (1 : Qp).half (wView D S G) rfl Dc ν $$ [$Htx $Hh] with
    ⟨Htx, Hh, %hD, #Hsy⟩
  have hD' : D = Dc := hD
  subst hD'
  ihave Hhole : ▷ dbCrashHole gd.names i0 D D ν $$ [Hhole]
  · isimp only [backend.dbCrashHole, onFs_some hfs] at Hhole
    isimp only [backend.dbCrashHole, onFs_some hfs]
    inext
    icases Hhole with ⟨Hhole, #Hi⟩
    iframe Hi
    iapply bbolt.boltCrashHole_synced gd.names i0 Dl D ν $$ [$Hhole $Hsy]
  iunfold kbSyncI at Hsync
  icases Hsync with #Hsync
  imod Hsync $$ %Dl %D HK with ⟨HK, #Hout⟩
  imod Hclose $$ [Hq Hh Hc' Hhole HK Hlast Hregs Hct] with -
  · inext
    ileft
    iunfold cmtBodyLast
    ileft
    iexists D, D, i0
    iframe Hq
    iframe HK Hlast Hregs Hct
    iframe #
    iapply dbCrashKeep_putSame γ.db gd.names i0 D D ν
    iframe Hhole
    iunfold dbHalfVN
    iexists gd
    iframe Hc'
    isplitr
    · ipureintro; exact ⟨rfl, hns⟩
    isimp only [onFs_some hfs]
    iexact Hh
  imodintro
  iframe Hgc Hnc Hopn Hout
  isimp only [backend.txLive, onFs_some hfs]
  iexact Htx

open Classical in
/-- **A stopping commit point in crash mode** (G1): as `cmtK_commitAU`, paid with the rest of the open flag
(`stopPay`): the backend stops there (`opn_stop_cmt`) and the record, stepped to `S`, stays in the invariant beside
`bStopped` (for `Close`, which reaches it there: bbolt's W5), where the plain stop takes the invariant's half out.
The batch lock's half at `S` is given back, with half the record's token (`recTok`, for `Close`; T1: the other half
stays beside the record). -/
theorem cmtK_stopAU [Sx : ExtSemantics fsExt] [okx : FsSemOk] [hasx : HasExt fsExt] (nex : FsNoErrAll)
    (hfs : theFs GF = some ⟨Sx, okx, hasx, nex⟩)
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (gd : Gen)
    (KB : Data → Data → IProp GF)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout : GName) (γt : GName) (D S : Data)
    (F : IProp GF) (hE : (↑cmtN : CoPset) ⊆ ⊤ \ ↑gd.names.ns)
    (o' : Option (GMap (GoString × GoString) GoString)) (X' : GMap (GoString × GoString) GoString) :
    cmtInvKcH γ P W Pk Pkh Pr KB IC Out gic gout γt Hk ∗ genCur γ.db (1 : Qp).half.half (some gd) ∗ bbolt.boltState gd.names (1 : Qp).half D ∗
        dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ stopPay γ ∗ F ∗ certKR γ P W Pkh Pr F S Hk ∗ £ 1 ∗
        ghostVar γ.dpd (1 : Qp).half o' ⊢
      notCrashed -∗ AU <{ ∃∃ (D' : Data) (ν : Nat), bbolt.boltStateV gd.names 1 D' ν }> @ ⊤ \ ↑gd.names.ns, ∅
        <{ ⌜D' = D⌝ ∗ bbolt.boltSynced gd.names ν ∗ bbolt.boltStateV gd.names 1 S (ν + 1),
           COMM notCrashed ∗ genCur γ.db (1 : Qp).half.half (some gd) ∗ bbolt.boltState gd.names (1 : Qp).half S ∗ bStopped γ ∗ recTok γ ∗ F ∗
             ghostVar γ.dpd (1 : Qp).half (some X') }> := by
  iintro ⟨#Hinv, Hgc, Hs, Hopn, Hsp, HF, Hcert, Hlc, Hdp⟩ Hnc
  iauintro
  unfold atomic_acc
  iunfold cmtInvKcH at Hinv
  icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastR at HlastInv
  icases HlastInv with ⟨%Last, %htLast, #Hlaw, #Hinv⟩
  iinv Hinv with Hb Hclose <;> try exact hE
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dc, %Dl, %i0, Hq, Hk, HK, Hlast, #Hfk0, Hregs, >Hct, >Hdm⟩ | Hsw | ⟨>#Hst, -⟩)
  rotate_left
  · imod cmtSwapL_gen _ _ _ _ _ _ _ _ $$ [$Hsw $Hgc] with Hf
    iexfalso; iexact Hf
  · unfold bStopped
    icombine Hopn Hst gives %Hcb
    exact absurd Hcb.2 (by decide)
  haveI := hKBt Dl Dc
  haveI := htLast Dc
  icases HK with >HK
  ihave Hk := later_mono (dbCrashKeep_take γ.db i0 Dl Dc) $$ Hk
  icases Hk with ⟨%ν, %nm, Hh, Hhole⟩
  iunfold dbHalfVN at Hh
  icases Hh with ⟨%gd', >Hc', >%hg', Hh⟩
  icases genCur_agree' γ.db _ _ _ _ $$ [$Hgc $Hc'] with ⟨Hgc, Hc', %Hag⟩
  injection Hag with Hag
  subst Hag
  obtain ⟨hnm, hns⟩ := hg'
  subst hnm
  try rw [hns]
  isimp only [onFs_some hfs] at Hh
  icases Hh with >Hh
  icases (bbolt.boltState_eq_V gd.names (1 : Qp).half D).1 $$ Hs with ⟨%ν', Hs⟩
  ihave %HD := bbolt.boltStateV_agree gd.names _ _ D Dc ν' ν $$ [Hs Hh]
  · iframe Hs Hh
  obtain ⟨rfl, rfl⟩ := HD
  have hfr : ∀ (X : Data) (μ : Nat), bbolt.boltStateV (GF := GF) gd.names 1 X μ ⊣⊢
      bbolt.boltStateV gd.names (1 : Qp).half X μ ∗ bbolt.boltStateV gd.names (1 : Qp).half X μ := by
    intro X μ
    conv => lhs; rw [← Qp.half_add_half 1]
    exact (bbolt.boltStateV_fractional gd.names X μ).fractional _ _
  ihave Hw := (hfr D ν').2 $$ [Hs Hh]
  · iframe Hs Hh
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hcl
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists D, ν'
  iframe Hw
  isplit
  · -- abort: as `cmtK_commitAU`'s
    iintro Hw
    imod Hcl with -
    icases (hfr D ν').1 $$ Hw with ⟨Hs, Hh⟩
    imod Hclose $$ [Hq Hh Hc' Hhole HK Hlast Hregs Hct Hdm] with -
    · inext
      ileft
      iunfold cmtBodyLast
      ileft
      iexists D, Dl, i0
      iframe Hq
      iframe HK Hlast Hregs Hct Hdm
      iframe #
      iapply dbCrashKeep_putSame γ.db gd.names i0 Dl D ν'
      iframe Hhole
      iunfold dbHalfVN
      iexists gd
      iframe Hc'
      isplitr
      · ipureintro; exact ⟨rfl, hns⟩
      isimp only [onFs_some hfs]
      iexact Hh
    imodintro
    iframe Hgc Hopn Hsp Hnc HF Hcert Hlc Hdp
    iapply (bbolt.boltState_eq_V gd.names (1 : Qp).half D).2
    iexists ν'
    iexact Hs
  · -- the stop: the backend stopped, the record stepped to `S` kept beside it
    iintro ⟨-, -, Hw⟩
    imod Hcl with -
    imod opn_stop_cmt γ $$ [$Hopn $Hsp] with #Hbs
    imod certKR_step_last γ P W Pkh Pr F KB Dl D S $$ [$Hlaw $Hcert $Hlc $HK $Hlast $HF] with ⟨HK, -, HF⟩
    icases (hfr S (ν' + 1)).1 $$ Hw with ⟨Hs, Hh⟩
    icases recTokF_halves γ $$ Hct with ⟨Hct, Hct2⟩
    -- (#92 landing 2b-3 stage 2) the mark's halves stopped, the batch lock's half of the delete variable set
    ihave Hds := dmarkOk_stop γ P D $$ Hdm
    imod dmarkStop_set γ o' (some X') $$ Hds Hdp with ⟨Hds, Hdp⟩
    imod Hclose $$ [Hq Hh Hc' Hhole HK Hct2 Hds] with -
    · inext
      ileft
      iunfold cmtBodyLast
      iright; iright
      iframe Hbs
      isplitl [Hds]
      · ileft; iexact Hds
      ileft
      iexists (if S = D then Dl else D), S, i0
      iframe Hq
      iframe HK Hct2
      iapply dbCrashKeep_putStep γ.db gd.names i0 Dl D S ν'
      iframe Hhole
      iunfold dbHalfVN
      iexists gd
      iframe Hc'
      isplitr
      · ipureintro; exact ⟨rfl, hns⟩
      isimp only [onFs_some hfs]
      iexact Hh
    imodintro
    iframe Hgc Hnc Hbs Hct HF Hdp
    iapply (bbolt.boltState_eq_V gd.names (1 : Qp).half S).2
    iexists (ν' + 1)
    iexact Hs

end proof

section glue
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt Fs in
/-- (#92 landing 1) **The batch lock's database, opened at its generation**, at the instances: the generation `gd`
(its names `nm`), the batch lock's quarter of `genCur`, half of the committed data's `boltState`, and the rest,
which takes both back at any data. -/
theorem ownDBN_open [S : ExtSemantics fsExt] [ok : FsSemOk] [has : HasExt fsExt] [FsNoErrAll]
    (db : Loc) (γv : VDB) (nm : DBNames) (D : backend.Data) :
    ownDBN (GF := GF) db γv nm D ⊢ ∃ gd : Gen, ⌜gd.names = nm ∧ gd.db = db ∧ nm.ns = γv.ns⌝ ∗
      genCur γv (1 : Qp).half.half (some gd) ∗ bbolt.boltState nm (1 : Qp).half D ∗
      (∀ D' : backend.Data, genCur γv (1 : Qp).half.half (some gd) -∗ bbolt.boltState nm (1 : Qp).half D' -∗
        ownDBN db γv nm D') := by
  unfold ownDBN
  simp only [onFs_eq]
  iintro ⟨%gd, Hc, #Ha, %hg, Hs, Hr⟩
  icases genAt_facts γv gd.k gd $$ Ha with %hf
  iexists gd
  iframe Hc Hs
  isplitr
  · ipureintro; exact ⟨hg.2, hg.1, hg.2 ▸ hf.2.1⟩
  iintro %D' Hc Hs
  iexists gd
  iframe Hc Ha Hs Hr
  ipureintro; exact hg

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt Fs in
/-- (#92 landing 1) **The commit invariant's half, at the batch lock's generation**: the batch lock's share of
`genCur` agrees with the invariant's, so its half of `boltState` is at the generation's names; and back. -/
theorem dbHalf_agree [S : ExtSemantics fsExt] [ok : FsSemOk] [has : HasExt fsExt] [FsNoErrAll]
    (γv : VDB) (gd : Gen) (q : Qp) (Dc : backend.Data) :
    genCur (GF := GF) γv q (some gd) ∗ dbHalf γv Dc ⊢ genCur γv q (some gd) ∗
      bbolt.boltState gd.names (1 : Qp).half Dc ∗
      (∀ D' : backend.Data, bbolt.boltState gd.names (1 : Qp).half D' -∗ dbHalf γv D') := by
  unfold dbHalf dbHalfN
  simp only [onFs_eq]
  iintro ⟨Hg, %nm', %gd', Hc', %h', Hs⟩
  icases genCur_agree' γv _ _ _ _ $$ [$Hg $Hc'] with ⟨Hg, Hc', %Hag⟩
  have hge : gd' = gd := (Option.some.inj Hag).symm
  have hnm : nm' = gd.names := by rw [← h'.1, hge]
  rw [hnm]
  iframe Hg Hs
  iintro %D' Hs'
  iexists gd.names, gd'
  iframe Hc' Hs'
  ipureintro; exact ⟨h'.1.trans hnm, hnm ▸ h'.2⟩

/-- (#92 landing 2a) **`dbHalf_agree` at the generation `gd'`** (the plain commit invariant's open case): it is the
current generation `gd`, and back at it. -/
theorem dbHalfAt_agree [S : ExtSemantics fsExt] [ok : FsSemOk] [has : HasExt fsExt] [FsNoErrAll]
    (γv : VDB) (gd : Gen) (q : Qp) (gd' : Gen) (Dc : backend.Data) :
    genCur (GF := GF) γv q (some gd) ∗ dbHalfAt γv gd' Dc ⊢ genCur γv q (some gd) ∗ ⌜gd' = gd⌝ ∗
      bbolt.boltState gd.names (1 : Qp).half Dc ∗
      (∀ D' : backend.Data, bbolt.boltState gd.names (1 : Qp).half D' -∗ dbHalfAt γv gd D') := by
  unfold dbHalfAt
  simp only [onFs_eq]
  iintro ⟨Hg, Hc', %h', Hs⟩
  icases genCur_agree' γv _ _ _ _ $$ [$Hg $Hc'] with ⟨Hg, Hc', %Hag⟩
  have hge : gd' = gd := (Option.some.inj Hag).symm
  subst hge
  iframe Hg Hs
  isplitr
  · ipureintro; rfl
  iintro %D' Hs'
  iframe Hc' Hs'
  ipureintro; exact h'

end glue

end backend
end EtcdGrove
end Perennial
