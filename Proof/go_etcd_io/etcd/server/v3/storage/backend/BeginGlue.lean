/-
**bbolt's `DB.Begin(false)` for the backend's bulk readers** (defrag plan step 2, 2026-12-17; factored out
of `backend__Snapshot.lean`, `notes/defrag-proof/plan.md`). A reader of the whole database outside the batch
lock (`backend.Snapshot`, and `Defrag`'s bulk copy, `backend.go`'s `defragdbAndTrackLastKeys`) begins bbolt's
read transaction with an update fired from the commit invariant's half of the committed data `D`: the
caller's armed registration is taken out there (`reg_take`: `R` back, `Q` of `D`), the invariant's reader
lower bound of the compaction keys' flag at `D` is read (`fkRd`), and the caller's hook `B` runs at `D`
(`□ ∀ D, |={(⊤ ∖ γ.db.ns) ∖ cmtN}=> B D`, with the commit invariant open; `Snapshot` passes `True`). The
hook is persistent, so that an error of `Begin` loses nothing the caller gave. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.bbolt.DB__Begin
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RegSnap
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBatch
public import Proof.go_uber_org.zap.zapcore.ErrEncodable

@[expose] public section

set_option linter.iris.dupNamespace false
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
variable [go_etcd_io.bbolt.Assumptions]

instance fkRd_timeless_glue (γ : BNames) (P : BParams) (rv : RView) :
    Timeless (fkRd (GF := GF) γ P rv) := by
  unfold fkRd fkRdF fkVR; infer_instance

private theorem splitReaderFrame (F : IProp GF) (nm : DBNames) (hl : nm.lvl = 0) :
    levelTok 0 ∗ F ⊢ levelTok nm.lvl ∗ (F ∗ ⌜nm.lvl = 0⌝) := by
  rw [hl]
  iintro ⟨Htok, HF⟩
  iframe Htok HF
  try (ipureintro; rfl)

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- bbolt's `DB.Begin(false)` outside the batch lock, in the backend's vocabulary, at `theFs`: the
read update is fired from the commit invariant's half of the committed data `D` (the backend open, so
not stopped), where the caller's armed registration is taken out (`reg_take`: `R` back, `Q` of `D`)
and the invariant's reader lower bound of the compaction keys' flag at `D` read. (#92 landing 1) The
reader holds a share of the current generation (`genCurAt`, its share of `b.mu`'s guard), at the database
`db` it read from `b.db`: its share agrees with the commit invariant's, so bbolt's update is at the current
generation's names `nm`, which the transaction is at. -/
theorem bbolt.beginGlue_DBBeginWith (F : IProp GF) (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.DB.Begin_storage.spec (GF := GF) (hG := hG)) (B : backend.Data → IProp GF) :
  ∀ (db : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (path : GoString) (qo qg : Qp) (i n : Nat)
    (R : IProp GF) (Q : ObsQ),
  γ.db.ns = dbNs path → γ.db.lvl = 0 →
  {{ genCurAt γ.db qg db ∗ (levelTok 0 ∗ F) ∗ (cmtInv γ P W Pk ∗ inoInvP γ.db) ∗ bOpen γ qo ∗ regTok γ P i n R Q ∗
      cntLb γ (n + 1) ∗ £ 1 ∗ £ 1 ∗ □ (∀ D : backend.Data, |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=> B D) }}
    (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Begin")) (Val #false))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ (nm : DBNames) (D : backend.Data), ⌜nm.ns = γ.db.ns ∧ nm.lvl = 0⌝ ∗
        txLive tx nm 1 (bbolt.TxView.ro D) ∗ (F ∗ ⌜nm.lvl = 0⌝) ∗ backend.txDB tx nm db ∗ backend.isDB db nm ∗ genCurAt γ.db qg db ∗
        bOpen γ qo ∗ R ∗ fkRd γ P (D, ⟨∅, W64 0⟩) ∗ ⌜obsAt P Q D⌝ ∗ B D) ∨
      ⌜err ≠ GoInterface.nil⌝ ∗ zapcore.errEncodable err }} := by
  intro db γ P W Pk path qo qg i n R Q hns hl0
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · iintro %Φ ⟨Hg, -⟩ HΦ
    iunfold genCurAt at Hg
    icases Hg with ⟨%gd, -, Hga, -⟩
    iunfold genAt at Hga
    icases Hga with ⟨-, -, H⟩
    isimp only [onFs_none hfs] at H
    iexfalso; iexact H
  · simp only [backend.txLive, backend.isDB, backend.txDB, onFs_some hfs]
    iintro %Φ ⟨Hg, Htok, ⟨#Hinv, -⟩, Hopen, Hrg, #Hlb, Hlc1, Hlc2, #Hu⟩ HΦ
    iunfold genCurAt at Hg
    icases Hg with ⟨%gd, Hgc, #Hga, %hgd⟩
    icases genAt_facts γ.db gd.k gd $$ Hga with %hf
    have hnsg : gd.names.ns = γ.db.ns := hf.2.1
    have hlg : gd.names.lvl = 0 := hf.2.2.trans hl0
    ihave #Hdb : bbolt.isBolt db gd.names $$ []
    · iunfold genAt at Hga
      icases Hga with ⟨-, -, H⟩
      isimp only [onFs_some hfs] at H
      rw [← hgd]; iexact H
    rw [← hnsg]
    have hE : (↑cmtN : CoPset) ⊆ ⊤ \ ↑gd.names.ns := by rw [hnsg, hns]; exact cmtN_dbNs path
    ihave Hau : AU <{ ∃∃ (q : Qp) (D : backend.Data), bbolt.boltState gd.names q D }> @ ⊤ \ ↑gd.names.ns, ∅
        <{ bbolt.boltState gd.names q D,
           COMM genCur γ.db qg (some gd) ∗ bOpen γ qo ∗ R ∗ fkRd γ P (D, ⟨∅, W64 0⟩) ∗ ⌜obsAt P Q D⌝ ∗
             B D }> $$
        [Hgc Hopen Hrg Hlc1 Hlc2]
    · iauintro
      unfold atomic_acc
      iunfold cmtInv at Hinv
      iinv Hinv with Hb Hclose
      try exact hE
      iunfold cmtBody at Hb
      icases Hb with (⟨%Dc, %dbm, >Hh, >#Hfk, Hregs, >Hdm⟩ | ⟨>#Hst, -⟩)
      rotate_left
      · iexfalso
        iapply bOpen_stopped γ qo $$ [$Hopen $Hst]
      -- (#92 landing 2a) not swapping: the reader's share of the current generation is at `some gd`
      icases Hh with (Hh | ⟨Hsw, -⟩)
      rotate_left
      · ihave %Hag := genCur_agree γ.db _ _ _ _ $$ [$Hgc $Hsw]
        exact absurd Hag (Option.some_ne_none gd)
      iunfold dbHalfAt at Hh
      icases Hh with ⟨Hc', %hgd', Hh⟩
      icases genCur_agree' γ.db _ _ _ _ $$ [$Hgc $Hc'] with ⟨Hgc, Hc', %Hag⟩
      have hge : dbm = gd := (Option.some.inj Hag).symm
      rw [hge]
      isimp only [onFs_some hfs] at Hh
      iapply fupd_mask_intro Std.LawfulSet.empty_subset
      iintro Hcl
      isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
      iexists (1 : Qp).half, Dc
      iframe Hh
      isplit
      · iintro Hh
        imod Hcl with -
        imod Hclose $$ [Hh Hc' Hregs Hdm] with -
        · inext
          iunfold cmtBody
          ileft
          iexists Dc, gd
          iframe Hregs Hfk Hdm
          ileft
          unfold dbHalfAt
          iframe Hc'
          isplitr
          · ipureintro; exact hnsg
          rw [onFs_some hfs]; iexact Hh
        imodintro
        iframe Hgc Hopen Hrg Hlc1 Hlc2
      · iintro Hh
        imod Hcl with -
        imod (reg_take γ P W Pk i n R Q Dc _) $$ [$Hrg $Hlb $Hlc1 $Hlc2 $Hregs] with ⟨Hregs, HR, %HQ⟩
        ihave HuD := Hu $$ %Dc
        imod HuD with HB
        imod Hclose $$ [Hh Hc' Hregs Hdm] with -
        · inext
          iunfold cmtBody
          ileft
          iexists Dc, gd
          iframe Hregs Hfk Hdm
          ileft
          unfold dbHalfAt
          iframe Hc'
          isplitr
          · ipureintro; exact hnsg
          rw [onFs_some hfs]; iexact Hh
        imodintro
        iframe Hgc Hopen HR Hfk HB
        ipureintro; exact HQ
    ihave Hau := bbolt.readAU_of_unversioned gd.names _ $$ Hau
    have h' := h false db gd.names false (fun p => iprop(genCur γ.db qg (some gd) ∗ bOpen γ qo ∗ R ∗
      fkRd γ P (p.1, ⟨∅, W64 0⟩) ∗ ⌜obsAt P Q p.1⌝ ∗ B p.1)) 1 false false false
    simp only [bbolt.ncAUd, Bool.false_eq_true, ↓reduceIte] at h'
    icases splitReaderFrame F gd.names hlg $$ Htok with ⟨Htok, Hrr⟩
    wp_apply h' $$ [$Hdb $Htok $Hau] as %tx %err Hr
    icases Hr with (⟨%He, #Htxdb, %D, Htx, %ν, ⟨Hgc, Hq⟩, -⟩ | ⟨%He, #Hee, -⟩)
    · iapply HΦ
      ileft
      isplitr; · ipureintro; exact He
      iexists gd.names, D
      iframe Htx Hq Hrr Htxdb Hdb
      isplitr
      · ipureintro; exact ⟨rfl, hlg⟩
      unfold genCurAt
      iexists gd
      iframe Hgc Hga
      ipureintro; exact hgd
    · iapply HΦ
      iright; isplitr; (ipureintro; exact He.1)
      iapply zapcore.errEncodable_of_storage $$ Hee

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- Borrow the record at the version that bbolt actually opens. The
registration is for this same image, even if another commit intervened
since the caller forced its batch. Both the record and the registration
remain untouched on an aborted atomic update. -/
theorem bbolt.beginGlue_DBBeginLastWith (F : IProp GF) (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.DB.Begin_storage.spec (GF := GF) (hG := hG)) (B : backend.Data → IProp GF) (KB : Data → Data → IProp GF)
    (γt : GName) (Last : Data → IProp GF) (htLast : ∀ D, Timeless (Last D)) :
  ∀ (db : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (path : GoString) (qo qg : Qp) (i n : Nat)
    (R : IProp GF) (Q : ObsQ),
  γ.db.ns = dbNs path → γ.db.lvl = 0 →
  {{ genCurAt γ.db qg db ∗ (levelTok 0 ∗ F) ∗
      inv cmtN iprop(cmtBodyLast γ P W Pk KB γt Last ∨ (crashed ∗ token γt)) ∗ bOpen γ qo ∗
      regTok γ P i n R Q ∗
      cntLb γ (n + 1) ∗ £ 1 ∗ £ 1 ∗ □ (∀ D : backend.Data,
        ⌜obsAt P Q D⌝ -∗ Last D ={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=∗ Last D ∗ B D) }}
    (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Begin")) (Val #false))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ (nm : DBNames) (D : backend.Data), ⌜nm.ns = γ.db.ns ∧ nm.lvl = 0⌝ ∗
        txLive tx nm 1 (bbolt.TxView.ro D) ∗ (F ∗ ⌜nm.lvl = 0⌝) ∗ backend.txDB tx nm db ∗ backend.isDB db nm ∗ genCurAt γ.db qg db ∗
        bOpen γ qo ∗ R ∗ fkRd γ P (D, ⟨∅, W64 0⟩) ∗ ⌜obsAt P Q D⌝ ∗ B D) ∨
      ⌜err ≠ GoInterface.nil⌝ ∗ zapcore.errEncodable err }} := by
  intro db γ P W Pk path qo qg i n R Q hns hl0
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · iintro %Φ ⟨Hg, -⟩ HΦ
    iunfold genCurAt at Hg
    icases Hg with ⟨%gd, -, Hga, -⟩
    iunfold genAt at Hga
    icases Hga with ⟨-, -, H⟩
    isimp only [onFs_none hfs] at H
    iexfalso; iexact H
  · simp only [backend.txLive, backend.isDB, backend.txDB, onFs_some hfs]
    iintro %Φ ⟨Hg, Htok, #Hinv, Hopen, Hrg, #Hlb, Hlc1, Hlc2, #Hu⟩ HΦ
    iunfold genCurAt at Hg
    icases Hg with ⟨%gd, Hgc, #Hga, %hgd⟩
    icases genAt_facts γ.db gd.k gd $$ Hga with %hf
    have hnsg : gd.names.ns = γ.db.ns := hf.2.1
    have hlg : gd.names.lvl = 0 := hf.2.2.trans hl0
    ihave #Hdb : bbolt.isBolt db gd.names $$ []
    · iunfold genAt at Hga
      icases Hga with ⟨-, -, H⟩
      isimp only [onFs_some hfs] at H
      rw [← hgd]; iexact H
    rw [← hnsg]
    have hE : (↑cmtN : CoPset) ⊆ ⊤ \ ↑gd.names.ns := by rw [hnsg, hns]; exact cmtN_dbNs path
    have hq : ∀ (X : backend.Data) (μ : Nat), bbolt.boltStateV (GF := GF) gd.names (1 : Qp).half X μ ⊣⊢
        bbolt.boltStateV gd.names (1 : Qp).half.half X μ ∗ bbolt.boltStateV gd.names (1 : Qp).half.half X μ := by
      intro X μ
      conv => lhs; rw [← Qp.half_add_half ((1 : Qp).half)]
      exact (bbolt.boltStateV_fractional gd.names X μ).fractional _ _
    ihave Hau : iprop(notCrashed -∗ AU <{ ∃∃ (q : Qp) (D : backend.Data), bbolt.boltState gd.names q D }>
        @ ⊤ \ ↑gd.names.ns, ∅
        <{ bbolt.boltState gd.names q D,
           COMM notCrashed ∗ genCur γ.db qg (some gd) ∗ bOpen γ qo ∗ R ∗ fkRd γ P (D, ⟨∅, W64 0⟩) ∗
             ⌜obsAt P Q D⌝ ∗ B D }>) $$
        [Hgc Hopen Hrg Hlc1 Hlc2]
    · iintro Hnc
      iauintro
      unfold atomic_acc
      iinv Hinv with Hb Hclose
      try exact hE
      imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
      iunfold cmtBodyLast at Hb
      icases Hb with (⟨%Dc, %Dl, %i0, Hq, Hk, HK, Hlast, >#Hfk, Hregs, Hct⟩ | Hsw | ⟨>#Hst, -⟩)
      rotate_left
      · imod cmtSwapL_gen _ _ _ _ _ _ _ _ $$ [$Hsw $Hgc] with Hf
        iexfalso; iexact Hf
      · iexfalso
        iapply bOpen_stopped γ qo $$ [$Hopen $Hst]
      ihave Hk := later_mono (dbCrashKeep_take γ.db i0 Dl Dc) $$ Hk
      icases Hk with ⟨%ν, %nm', Hh, Hhole⟩
      iunfold dbHalfVN at Hh
      icases Hh with ⟨%gd', >Hc', >%hgd', Hh⟩
      icases genCur_agree' γ.db _ _ _ _ $$ [$Hgc $Hc'] with ⟨Hgc, Hc', %Hag⟩
      have hge : gd' = gd := (Option.some.inj Hag).symm
      rw [hge] at hgd'
      rw [hge]
      obtain ⟨hn1, -⟩ := hgd'
      rw [← hn1]
      isimp only [onFs_some hfs] at Hh
      icases Hh with >Hh
      icases (hq Dc ν).1 $$ Hh with ⟨Hq1, Hq2⟩
      iapply fupd_mask_intro Std.LawfulSet.empty_subset
      iintro Hcl
      isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
      iexists (1 : Qp).half.half, Dc
      isplitl [Hq1]
      · iapply (bbolt.boltState_eq_V gd.names (1 : Qp).half.half Dc).2
        iexists ν
        iexact Hq1
      isplit
      · iintro Hq1
        imod Hcl with -
        icases (bbolt.boltState_eq_V gd.names (1 : Qp).half.half Dc).1 $$ Hq1 with ⟨%ν', Hq1⟩
        ihave %HD := bbolt.boltStateV_agree gd.names _ _ Dc Dc ν' ν $$ [Hq1 Hq2]
        · iframe Hq1 Hq2
        obtain ⟨-, rfl⟩ := HD
        ihave Hh := (hq Dc ν').2 $$ [Hq1 Hq2]
        · iframe Hq1 Hq2
        imod Hclose $$ [Hq Hh Hc' Hhole HK Hlast Hregs Hct] with -
        · inext
          ileft
          iunfold cmtBodyLast
          ileft
          iexists Dc, Dl, i0
          iframe Hq
          iframe HK Hlast Hregs Hfk Hct
          iapply dbCrashKeep_putSame γ.db gd.names i0 Dl Dc ν'
          iframe Hhole
          unfold dbHalfVN
          iexists gd
          iframe Hc'
          isplitr
          · ipureintro; exact ⟨rfl, hnsg⟩
          rw [onFs_some hfs]; iexact Hh
        imodintro
        iframe Hnc Hgc Hopen Hrg Hlc1 Hlc2
      · iintro Hq1
        imod Hcl with -
        icases (bbolt.boltState_eq_V gd.names (1 : Qp).half.half Dc).1 $$ Hq1 with ⟨%ν', Hq1⟩
        ihave %HD := bbolt.boltStateV_agree gd.names _ _ Dc Dc ν' ν $$ [Hq1 Hq2]
        · iframe Hq1 Hq2
        obtain ⟨-, rfl⟩ := HD
        ihave Hh := (hq Dc ν').2 $$ [Hq1 Hq2]
        · iframe Hq1 Hq2
        imod (reg_take γ P W Pk i n R Q Dc _) $$ [$Hrg $Hlb $Hlc1 $Hlc2 $Hregs] with ⟨Hregs, HR, %HQ⟩
        icases Hlast with >Hlast
        imod Hu $$ %Dc %HQ Hlast with ⟨Hlast, HB⟩
        imod Hclose $$ [Hq Hh Hc' Hhole HK Hlast Hregs Hct] with -
        · inext
          ileft
          iunfold cmtBodyLast
          ileft
          iexists Dc, Dl, i0
          iframe Hq
          iframe HK Hlast Hregs Hfk Hct
          iapply dbCrashKeep_putSame γ.db gd.names i0 Dl Dc ν'
          iframe Hhole
          unfold dbHalfVN
          iexists gd
          iframe Hc'
          isplitr
          · ipureintro; exact ⟨rfl, hnsg⟩
          rw [onFs_some hfs]; iexact Hh
        imodintro
        iframe Hnc Hgc Hopen HR Hfk HB
        ipureintro; exact HQ
    have h' := h true db gd.names false (fun p => iprop(genCur γ.db qg (some gd) ∗ bOpen γ qo ∗ R ∗
      fkRd γ P (p.1, ⟨∅, W64 0⟩) ∗ ⌜obsAt P Q p.1⌝ ∗ B p.1)) 1 false false false
    simp only [bbolt.ncAUd, Bool.false_eq_true, ↓reduceIte] at h'
    icases splitReaderFrame F gd.names hlg $$ Htok with ⟨Htok, Hrr⟩
    wp_apply h' $$ [$Hdb $Htok Hau] as %tx %err Hr
    · iintro Hnc
      iapply bbolt.readAU_of_unversioned gd.names (fun D => iprop(notCrashed ∗ genCur γ.db qg (some gd) ∗
        bOpen γ qo ∗ R ∗ fkRd γ P (D, ⟨∅, W64 0⟩) ∗ ⌜obsAt P Q D⌝ ∗ B D))
      iapply Hau
      iexact Hnc
    icases Hr with (⟨%He, #Htxdb, %D, Htx, %ν, ⟨Hgc, Hq⟩, -⟩ | ⟨%He, #Hee, -⟩)
    · iapply HΦ
      ileft
      isplitr; · ipureintro; exact He
      iexists gd.names, D
      iframe Htx Hq Hrr Htxdb Hdb
      isplitr
      · ipureintro; exact ⟨rfl, hlg⟩
      unfold genCurAt
      iexists gd
      iframe Hgc Hga
      ipureintro; exact hgd
    · iapply HΦ
      iright; isplitr; (ipureintro; exact He.1)
      iapply zapcore.errEncodable_of_storage $$ Hee

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- (G1, 2026-11-28) **`snapGlue_DBBegin` in crash mode**: the record lends its half at its version, of which a
quarter is given to bbolt's read update (unversioned) and a quarter kept, whose agreement recovers the version when
the quarter comes back, so that the record is put back whole (`_putSame`). -/
theorem bbolt.beginGlue_DBBeginKWith (F : IProp GF) (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.DB.Begin_storage.spec (GF := GF) (hG := hG)) (B : backend.Data → IProp GF) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName) (γt : GName) (Hk : Data → IProp GF) :
  ∀ (db : Loc) (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (path : GoString) (qo qg : Qp) (i n : Nat)
    (R : IProp GF) (Q : ObsQ),
  γ.db.ns = dbNs path → γ.db.lvl = 0 →
  {{ genCurAt γ.db qg db ∗ (levelTok 0 ∗ F) ∗ cmtInvKcH γ P W Pk Pkh Pr KB IC Out gic gout γt Hk ∗ bOpen γ qo ∗
      regTok γ P i n R Q ∗
      cntLb γ (n + 1) ∗ £ 1 ∗ £ 1 ∗ □ (∀ D : backend.Data, |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=> B D) }}
    (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Begin")) (Val #false))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ (nm : DBNames) (D : backend.Data), ⌜nm.ns = γ.db.ns ∧ nm.lvl = 0⌝ ∗
        txLive tx nm 1 (bbolt.TxView.ro D) ∗ (F ∗ ⌜nm.lvl = 0⌝) ∗ backend.txDB tx nm db ∗ backend.isDB db nm ∗ genCurAt γ.db qg db ∗
        bOpen γ qo ∗ R ∗ fkRd γ P (D, ⟨∅, W64 0⟩) ∗ ⌜obsAt P Q D⌝ ∗ B D) ∨
      ⌜err ≠ GoInterface.nil⌝ ∗ zapcore.errEncodable err }} := by
  intro db γ P W Pk Pkh Pr path qo qg i n R Q hns hl0
  iintro %Φ ⟨Hg, Htok, #Hinv, Hopen, Hrg, #Hlb, Hlc1, Hlc2, #Hu⟩ HΦ
  iunfold cmtInvKcH at Hinv
  icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastR at HlastInv
  icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
  iapply (bbolt.beginGlue_DBBeginLastWith F h B KB γt Last htLast db γ P W Pk path qo qg i n R Q hns hl0)
    $$ [Hg Htok Hopen Hrg Hlc1 Hlc2] HΦ
  iframe Hg Htok Hinv Hopen Hrg Hlb Hlc1 Hlc2
  iintro !> %D - HL
  imod Hu $$ %D with HB
  imodintro
  iframe HL HB

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- (G1) **`snapGlue_DBBegin` in the backend's mode**. -/
theorem bbolt.beginGlue_DBBeginMWith (F : IProp GF) (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.DB.Begin_storage.spec (GF := GF) (hG := hG)) (B : backend.Data → IProp GF) (md : BMode HasLC.hasLC GF) (Hk : Data → IProp GF) :
  ∀ (db : Loc) (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (path : GoString) (qo qg : Qp) (i n : Nat)
    (R : IProp GF) (Q : ObsQ),
  γ.db.ns = dbNs path → γ.db.lvl = 0 →
  {{ genCurAt γ.db qg db ∗ (levelTok 0 ∗ F) ∗ cmtInvMH γ P W Pk Pkh Pr md Hk ∗ bOpen γ qo ∗ regTok γ P i n R Q ∗
      cntLb γ (n + 1) ∗ £ 1 ∗ £ 1 ∗ □ (∀ D : backend.Data, |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=> B D) }}
    (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Begin")) (Val #false))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ (nm : DBNames) (D : backend.Data), ⌜nm.ns = γ.db.ns ∧ nm.lvl = 0⌝ ∗
        txLive tx nm 1 (bbolt.TxView.ro D) ∗ (F ∗ ⌜nm.lvl = 0⌝) ∗ backend.txDB tx nm db ∗ backend.isDB db nm ∗ genCurAt γ.db qg db ∗
        bOpen γ qo ∗ R ∗ fkRd γ P (D, ⟨∅, W64 0⟩) ∗ ⌜obsAt P Q D⌝ ∗ B D) ∨
      ⌜err ≠ GoInterface.nil⌝ ∗ zapcore.errEncodable err }} := by
  cases md with
  | plain => simp only [cmtInvMH]; exact fun db γ P W Pk _ _ => bbolt.beginGlue_DBBeginWith F h B db γ P W Pk
  | crash i0 KB IC Out gic gout γt gq _ _ => simp only [cmtInvMH]; exact bbolt.beginGlue_DBBeginKWith F h B KB IC Out gic gout γt Hk

/-- A bulk read can use an ordinary hook or a named last-commit
record. In the latter case its hook also sees the armed observation. -/
def backend.readObservation (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Q : ObsQ) (B : Data → IProp GF) : IProp GF :=
  iprop((∀ D : Data, |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=> B D) ∨
    ∃ (KB : Data → Data → IProp GF) (γt : GName) (Last : Data → IProp GF),
      ⌜∀ D, Timeless (Last D)⌝ ∗
      inv cmtN iprop(cmtBodyLast γ P W Pk KB γt Last ∨ (crashed ∗ token γt)) ∗
      □ (∀ D : Data, ⌜obsAt P Q D⌝ -∗ Last D ={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=∗ Last D ∗ B D))

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
theorem bbolt.beginGlue_DBBeginObservedWith (F : IProp GF) (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.DB.Begin_storage.spec (GF := GF) (hG := hG)) (B : backend.Data → IProp GF) (md : BMode HasLC.hasLC GF) (Hk : Data → IProp GF) :
  ∀ (db : Loc) (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (path : GoString) (qo qg : Qp) (i n : Nat)
    (R : IProp GF) (Q : ObsQ),
  γ.db.ns = dbNs path → γ.db.lvl = 0 →
  {{ genCurAt γ.db qg db ∗ (levelTok 0 ∗ F) ∗ cmtInvMH γ P W Pk Pkh Pr md Hk ∗ bOpen γ qo ∗ regTok γ P i n R Q ∗
      cntLb γ (n + 1) ∗ £ 1 ∗ £ 1 ∗ □ readObservation γ P W Pk Q B }}
    (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Begin")) (Val #false))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ (nm : DBNames) (D : backend.Data), ⌜nm.ns = γ.db.ns ∧ nm.lvl = 0⌝ ∗
        txLive tx nm 1 (bbolt.TxView.ro D) ∗ (F ∗ ⌜nm.lvl = 0⌝) ∗ backend.txDB tx nm db ∗ backend.isDB db nm ∗ genCurAt γ.db qg db ∗
        bOpen γ qo ∗ R ∗ fkRd γ P (D, ⟨∅, W64 0⟩) ∗ ⌜obsAt P Q D⌝ ∗ B D) ∨
      ⌜err ≠ GoInterface.nil⌝ ∗ zapcore.errEncodable err }} := by
  intro db γ P W Pk Pkh Pr path qo qg i n R Q hns hl0
  iintro %Φ ⟨Hg, Htok, #Hinv, Hopen, Hrg, #Hlb, Hlc1, Hlc2, #Hobs⟩ HΦ
  iunfold readObservation at Hobs
  icases Hobs with (#Hu | ⟨%KB, %γt, %Last, %ht, #Hnamed, #Hu⟩)
  · iapply (bbolt.beginGlue_DBBeginMWith F h B md Hk db γ P W Pk Pkh Pr path qo qg i n R Q hns hl0)
      $$ [$Hg $Htok $Hinv $Hopen $Hrg $Hlb $Hlc1 $Hlc2 $Hu] HΦ
  · iapply (bbolt.beginGlue_DBBeginLastWith F h B KB γt Last ht db γ P W Pk path qo qg i n R Q hns hl0)
      $$ [$Hg $Htok $Hnamed $Hopen $Hrg $Hlb $Hlc1 $Hlc2 $Hu] HΦ

/- Specializing the frame to the remaining levels recovers the whole-thread APIs. -/
open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
theorem bbolt.beginGlue_DBBegin (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.DB.Begin_storage.spec (GF := GF) (hG := hG)) (B : backend.Data → IProp GF) :
  ∀ (db : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (path : GoString) (qo qg : Qp) (i n : Nat)
    (R : IProp GF) (Q : ObsQ),
  γ.db.ns = dbNs path → γ.db.lvl = 0 →
  {{ genCurAt γ.db qg db ∗ threadTok ∗ (cmtInv γ P W Pk ∗ inoInvP γ.db) ∗ bOpen γ qo ∗ regTok γ P i n R Q ∗
      cntLb γ (n + 1) ∗ £ 1 ∗ £ 1 ∗ □ (∀ D : backend.Data, |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=> B D) }}
    (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Begin")) (Val #false))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ (nm : DBNames) (D : backend.Data), ⌜nm.ns = γ.db.ns ∧ nm.lvl = 0⌝ ∗
        txLive tx nm 1 (bbolt.TxView.ro D) ∗ rdRest nm ∗ backend.txDB tx nm db ∗ backend.isDB db nm ∗ genCurAt γ.db qg db ∗
        bOpen γ qo ∗ R ∗ fkRd γ P (D, ⟨∅, W64 0⟩) ∗ ⌜obsAt P Q D⌝ ∗ B D) ∨
      ⌜err ≠ GoInterface.nil⌝ ∗ zapcore.errEncodable err }} := by
  intro db γ P W Pk path qo qg i n R Q hns hl0
  unfold rdRest
  iintro %Φ ⟨Hg, Htok, Hrest⟩ HΦ
  iapply (bbolt.beginGlue_DBBeginWith (threadTokFrom 1) h B
    db γ P W Pk path qo qg i n R Q hns hl0) $$ [Hg Htok Hrest] HΦ
  iframe Hg Hrest
  iapply threadTok_level0.1 $$ Htok

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
theorem bbolt.beginGlue_DBBeginK (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.DB.Begin_storage.spec (GF := GF) (hG := hG)) (B : backend.Data → IProp GF) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName) (γt : GName) (Hk : Data → IProp GF) :
  ∀ (db : Loc) (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (path : GoString) (qo qg : Qp) (i n : Nat)
    (R : IProp GF) (Q : ObsQ),
  γ.db.ns = dbNs path → γ.db.lvl = 0 →
  {{ genCurAt γ.db qg db ∗ threadTok ∗ cmtInvKcH γ P W Pk Pkh Pr KB IC Out gic gout γt Hk ∗ bOpen γ qo ∗
      regTok γ P i n R Q ∗
      cntLb γ (n + 1) ∗ £ 1 ∗ £ 1 ∗ □ (∀ D : backend.Data, |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=> B D) }}
    (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Begin")) (Val #false))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ (nm : DBNames) (D : backend.Data), ⌜nm.ns = γ.db.ns ∧ nm.lvl = 0⌝ ∗
        txLive tx nm 1 (bbolt.TxView.ro D) ∗ rdRest nm ∗ backend.txDB tx nm db ∗ backend.isDB db nm ∗ genCurAt γ.db qg db ∗
        bOpen γ qo ∗ R ∗ fkRd γ P (D, ⟨∅, W64 0⟩) ∗ ⌜obsAt P Q D⌝ ∗ B D) ∨
      ⌜err ≠ GoInterface.nil⌝ ∗ zapcore.errEncodable err }} := by
  intro db γ P W Pk Pkh Pr path qo qg i n R Q hns hl0
  unfold rdRest
  iintro %Φ ⟨Hg, Htok, Hrest⟩ HΦ
  iapply (bbolt.beginGlue_DBBeginKWith (threadTokFrom 1) h B KB IC Out gic gout γt Hk
    db γ P W Pk Pkh Pr path qo qg i n R Q hns hl0) $$ [Hg Htok Hrest] HΦ
  iframe Hg Hrest
  iapply threadTok_level0.1 $$ Htok

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
theorem bbolt.beginGlue_DBBeginM (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
, bbolt.DB.Begin_storage.spec (GF := GF) (hG := hG)) (B : backend.Data → IProp GF) (md : BMode HasLC.hasLC GF) (Hk : Data → IProp GF) :
  ∀ (db : Loc) (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (path : GoString) (qo qg : Qp) (i n : Nat)
    (R : IProp GF) (Q : ObsQ),
  γ.db.ns = dbNs path → γ.db.lvl = 0 →
  {{ genCurAt γ.db qg db ∗ threadTok ∗ cmtInvMH γ P W Pk Pkh Pr md Hk ∗ bOpen γ qo ∗ regTok γ P i n R Q ∗
      cntLb γ (n + 1) ∗ £ 1 ∗ £ 1 ∗ □ (∀ D : backend.Data, |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=> B D) }}
    (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Begin")) (Val #false))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ (nm : DBNames) (D : backend.Data), ⌜nm.ns = γ.db.ns ∧ nm.lvl = 0⌝ ∗
        txLive tx nm 1 (bbolt.TxView.ro D) ∗ rdRest nm ∗ backend.txDB tx nm db ∗ backend.isDB db nm ∗ genCurAt γ.db qg db ∗
        bOpen γ qo ∗ R ∗ fkRd γ P (D, ⟨∅, W64 0⟩) ∗ ⌜obsAt P Q D⌝ ∗ B D) ∨
      ⌜err ≠ GoInterface.nil⌝ ∗ zapcore.errEncodable err }} := by
  intro db γ P W Pk Pkh Pr path qo qg i n R Q hns hl0
  unfold rdRest
  iintro %Φ ⟨Hg, Htok, Hrest⟩ HΦ
  iapply (bbolt.beginGlue_DBBeginMWith (threadTokFrom 1) h B md Hk
    db γ P W Pk Pkh Pr path qo qg i n R Q hns hl0) $$ [Hg Htok Hrest] HΦ
  iframe Hg Hrest
  iapply threadTok_level0.1 $$ Htok

end proof

end EtcdGrove
end Perennial
