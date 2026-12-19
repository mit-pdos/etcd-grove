/-
**The defragmentation mark's laws in the backend's mode** (#92 landing 2b-3 stage 3b, ledger 2026-12-19 "landing 2b-3
stage 3b"): `DefragMark.lean`'s laws over the commit invariant in either mode (`cmtInvMH`). In plain mode each is the
plain law; in crash mode the crash commit invariant (`cmtInvKcH`) is opened under `notCrashed` (its crashed side, and the
stopped case's `crashed`, refuted), its live and swapping cases holding the mark as the plain ones do (`dmarkOk`, stage 2
(A)):

- `dmark_clearM`: the mark back to `none`, live, swapping or stopped;
- `dmark_swapFactsM`: during the swap (`swpHeld`, `swap_enter_invM`'s), the mark's facts at the swapped data (crash: the
  swapping case's `swpGen` agrees the data);
- `dmark_armObsM`: the arm inside `ForceCommit`'s observation (crash: the live case's data agreed with the batch lock's
  by the record's half at its version, `dbCrashKeep_take`/`_putSame`);
- `dmark_beginM`: the bulk read's `Begin` (crash: bbolt's crash-aware read update through the live case's record, as
  `beginGlue_DBBeginK`); the error's give-back under `|NC={⊤}=>` in either mode.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragMark
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.SwapLawsK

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

/-- **`dmark_clear` in the backend's mode**: the mark back to `none`, open, swapping or stopped. -/
theorem dmark_clearM (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (md : BMode HasLC.hasLC GF) (Hk : Data → IProp GF) (m : Option Data) :
    cmtInvMH γ P W Pk Pkh Pr md Hk ∗ ghostVar γ.dmark (1 : Qp).half m ⊢
    |NC={⊤}=> ghostVar γ.dmark (1 : Qp).half (none : Option Data) := by
  cases md with
  | plain =>
    iintro ⟨#Hc, Hmk⟩
    iapply ncfupd_of_fupd
    icases cmtInvMH_plain γ P W Pk Pkh Pr Hk $$ Hc with ⟨#Hc, -⟩
    iapply dmark_clear γ P W Pk m $$ [$Hc $Hmk]
  | crash i0 KB IC Out gic gout γt gq hh hKBt =>
    simp only [cmtInvMH]
    iintro ⟨#Hc, Hmk⟩ Hnc
    iunfold cmtInvKcH at Hc
    icases Hc with ⟨-, -, -, -, -, -, #HlastInv⟩
    iunfold cmtInvLastR at HlastInv
    icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
    iinv Hinv with Hbody Hclose
    imod notCrashed_or_crashed $$ [$Hnc $Hbody] with ⟨Hnc, Hbody⟩
    iunfold cmtBodyLast at Hbody
    icases Hbody with (⟨%Dc, %Dl, %i, Hq, Hk, HK, Hlast, Hfk0, Hregs, Hct, >Hdm⟩ | Hsw | ⟨Hst, Hds, Hrest⟩)
    · imod dmarkOk_clear γ P Dc m $$ Hdm Hmk with ⟨Hdm, Hmk⟩
      imod Hclose $$ [Hq Hk HK Hlast Hfk0 Hregs Hct Hdm] with -
      · inext
        ileft
        iunfold cmtBodyLast
        ileft
        iexists Dc, Dl, i
        iframe Hq Hk HK Hlast Hfk0 Hregs Hct Hdm
      imodintro
      iframe Hnc Hmk
    · iunfold cmtSwapL at Hsw
      icases Hsw with ⟨Hg, Hr, %Dc, %Dl, %i, %gd, Hi, Hrec, HK, Hlast, Hfk0, Hregs, >Hdm⟩
      imod dmarkOk_clear γ P Dc m $$ Hdm Hmk with ⟨Hdm, Hmk⟩
      imod Hclose $$ [Hg Hr Hi Hrec HK Hlast Hfk0 Hregs Hdm] with -
      · inext
        ileft
        iunfold cmtBodyLast
        iright; ileft
        iunfold cmtSwapL
        iframe Hg Hr
        iexists Dc, Dl, i, gd
        iframe Hi Hrec HK Hlast Hfk0 Hregs Hdm
      imodintro
      iframe Hnc Hmk
    · icases Hds with (>Hds | >#Hcr)
      rotate_left
      · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
      iunfold dmarkStop at Hds
      icases Hds with ⟨%m', %o, H1, H2⟩
      icombine H1 Hmk gives %he
      have he2 := he.2
      subst he2
      imod ghostVar_update_halves (none : Option Data) γ.dmark _ _ $$ H1 Hmk with ⟨H1, Hmk⟩
      imod Hclose $$ [Hst H1 H2 Hrest] with -
      · inext
        ileft
        iunfold cmtBodyLast
        iright; iright
        iframe Hst Hrest
        ileft
        unfold dmarkStop
        iexists none, o
        iframe H1 H2
      imodintro
      iframe Hnc Hmk

/-- **`dmark_swapFacts` in the backend's mode**: during the swap (the swapper's quarter of the generation at `none`, its
part of the swap `swpHeld`, a share of the open flag), the mark set at `D0` has its facts at the swapped data `D`. -/
theorem dmark_swapFactsM (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (md : BMode HasLC.hasLC GF) (Hk : Data → IProp GF) (qn : Qp) (gd : Gen) (D D0 : Data) :
    cmtInvMH γ P W Pk Pkh Pr md Hk ∗ genCur γ.db (1 : Qp).half.half none ∗ swpHeld γ md gd D ∗
      dghostVar γ.opn (DFrac.own qn) false ∗ ghostVar γ.dmark (1 : Qp).half (some D0 : Option Data) ⊢
    |NC={⊤}=> genCur γ.db (1 : Qp).half.half none ∗ swpHeld γ md gd D ∗
      dghostVar γ.opn (DFrac.own qn) false ∗ ghostVar γ.dmark (1 : Qp).half (some D0 : Option Data) ∗
      ⌜markFacts P.SB D0 D⌝ := by
  cases md with
  | plain =>
    simp only [swpHeld]
    iintro ⟨#Hc, Hgc, ⟨Hsw, Hst⟩, Hopn, Hmk⟩
    iapply ncfupd_of_fupd
    icases cmtInvMH_plain γ P W Pk Pkh Pr Hk $$ Hc with ⟨#Hc, -⟩
    imod dmark_swapFacts γ P W Pk qn D D0 $$ [$Hc $Hgc $Hsw $Hopn $Hmk] with ⟨Hgc, Hsw, Hopn, Hmk, %hf⟩
    imodintro
    iframe Hgc Hsw Hst Hopn Hmk
    ipureintro; exact hf
  | crash i0 KB IC Out gic gout γt gq hh hKBt =>
    simp only [cmtInvMH, swpHeld]
    iintro ⟨#Hc, Hgc, ⟨Hsw, Hrt⟩, Hopn, Hmk⟩ Hnc
    iunfold cmtInvKcH at Hc
    icases Hc with ⟨-, -, -, -, -, -, #HlastInv⟩
    iunfold cmtInvLastR at HlastInv
    icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
    iinv Hinv with Hbody Hclose
    imod notCrashed_or_crashed $$ [$Hnc $Hbody] with ⟨Hnc, Hbody⟩
    iunfold cmtBodyLast at Hbody
    icases Hbody with (⟨%Dc, %Dl, %i, -, Hk, -⟩ | Hsw' | ⟨>#Hstp, -⟩)
    · ihave Hk := later_mono (dbCrashKeep_split γ.db i Dl Dc) $$ Hk
      icases Hk with ⟨%gd', >Hc', -⟩
      ihave %Hag := genCur_agree γ.db _ _ _ _ $$ [$Hgc $Hc']
      exact absurd Hag (by simp)
    rotate_right
    · unfold bStopped
      icombine Hopn Hstp gives %Hcb
      exact absurd Hcb.2 (by decide)
    iunfold cmtSwapL at Hsw'
    icases Hsw' with ⟨Hcn, Hr', %Dc, %Dl, %i, %gd', Hq, Hrec, HK, Hlast, Hfk0, Hregs, >Hdm⟩
    icases Hrec with (⟨>Hs', Hrec⟩ | ⟨>Hs', -⟩)
    rotate_right
    · icases swpGen_agree γ.db _ _ _ _ _ _ $$ [$Hsw $Hs'] with ⟨-, -, %h⟩
      exact absurd h.2.2 (by decide)
    icases swpGen_agree γ.db _ _ _ _ _ _ $$ [$Hsw $Hs'] with ⟨Hsw, Hs', %h⟩
    obtain ⟨hD, hg, -⟩ := h
    subst hD
    subst hg
    icases dmarkOk_facts γ P D (some D0) $$ [$Hdm $Hmk] with ⟨Hdm, Hmk, %hmf⟩
    imod Hclose $$ [Hcn Hr' Hq Hs' Hrec HK Hlast Hfk0 Hregs Hdm] with -
    · inext
      ileft
      iunfold cmtBodyLast
      iright; ileft
      iunfold cmtSwapL
      iframe Hcn Hr'
      iexists D, Dl, i, gd
      iframe Hq HK Hlast Hfk0 Hregs Hdm
      ileft
      iframe Hs' Hrec
    imodintro
    iframe Hnc Hgc Hsw Hrt Hopn Hmk
    ipureintro; exact hmf D0 rfl

/-- **`dmark_armObs` in the backend's mode** (`ForceCommit.specObs`'s observation, under the batch lock after its
commit, nothing pending): the delete variable set to the session's deleted entries and the mark armed at `some ∅`. In
crash mode the live case's committed data is the batch lock's (the record's half at its version agrees with the batch
lock's half of bbolt's state). -/
theorem dmark_armObsM (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr' : GMap GoString BktData → IProp GF)
    (md : BMode HasLC.hasLC GF) (Hk : Data → IProp GF) (Pr : GMap GoString BktData → IProp GF) (b : Loc) (qo : Qp) :
    cmtInvMH γ P W Pk Pkh Pr' md Hk ∗ bModeTag γ md.tagOf ∗ ghostVar γ.dmark (1 : Qp).half (none : Option Data) ⊢
      batchSyncObs γ P W Pk Pr b qo (ghostVar γ.dmark (1 : Qp).half (some ∅ : Option Data)) := by
  cases md with
  | plain =>
    simp only [BMode.tagOf]
    iintro ⟨#Hc, #Ht, Hmk⟩
    icases cmtInvMH_plain γ P W Pk Pkh Pr' Hk $$ Hc with ⟨#Hc, -⟩
    iapply dmark_armObs γ P W Pk Pr b qo $$ [$Hc $Ht $Hmk]
  | crash i0 KB IC Out gic gout γt gq hh hKBt =>
    simp only [cmtInvMH]
    iintro ⟨#Hc, -, Hmk⟩
    iunfold batchSyncObs
    iintro %st %t %db %hst Hph Hg HW HPk HPr Hopen Hnc
    obtain ⟨-, hSC⟩ := hst
    icases batchGhostAt_dpd γ P st true false $$ Hg with ⟨%hdl, Hd, Hgb⟩
    icases batchPhys_db γ P b t db st $$ Hph with ⟨Hown, Hphb⟩
    rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
    · iunfold ownDBN at Hown
      icases Hown with ⟨%g, -, -, -, H⟩
      isimp only [onFs_none hfs] at H
      iexfalso; iexact H
    icases ownDBN_open db γ.db st.nm st.C $$ Hown with ⟨%g, %hg, Hgc, Hs, Hback⟩
    obtain ⟨hgn, -, hgns⟩ := hg
    rw [← hgn]
    rw [← hgn] at hgns
    unfold dpdHalf
    icases Hd with ⟨%o, H1, -⟩
    iunfold cmtInvKcH at Hc
    icases Hc with ⟨-, -, -, -, -, -, #HlastInv⟩
    iunfold cmtInvLastR at HlastInv
    icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
    iinv Hinv with Hbody Hclose
    imod notCrashed_or_crashed $$ [$Hnc $Hbody] with ⟨Hnc, Hbody⟩
    iunfold cmtBodyLast at Hbody
    icases Hbody with (⟨%Dc, %Dl, %i, Hq, Hk, HK, Hlast, #Hfk, Hregs, Hct, >Hdm⟩ | Hsw | ⟨>#Hst, -⟩)
    rotate_left
    · imod cmtSwapL_gen _ _ _ _ _ _ _ _ $$ [$Hsw $Hgc] with Hf
      iexfalso; iexact Hf
    · iexfalso
      iapply bOpen_stopped γ qo $$ [$Hopen $Hst]
    -- the live case's data is the batch lock's (the record's half at its version)
    ihave Hk := later_mono (dbCrashKeep_take γ.db i Dl Dc) $$ Hk
    icases Hk with ⟨%ν, %nm', Hh, Hhole⟩
    iunfold dbHalfVN at Hh
    icases Hh with ⟨%gd', >Hc', >%hgd', Hh⟩
    icases genCur_agree' γ.db _ _ _ _ $$ [$Hgc $Hc'] with ⟨Hgc, Hc', %Hag⟩
    have hge : g = gd' := Option.some.inj Hag
    subst hge
    obtain ⟨hn1, -⟩ := hgd'
    subst hn1
    isimp only [onFs_some hfs] at Hh
    icases Hh with >Hh
    icases (bbolt.boltState_eq_V g.names _ st.C).1 $$ Hs with ⟨%ν', Hs⟩
    ihave %HD := bbolt.boltStateV_agree g.names _ _ st.C Dc ν' ν $$ [Hs Hh]
    · iframe Hs Hh
    obtain ⟨hCD, hν⟩ := HD
    subst hCD
    subst hν
    ihave Hs : bbolt.boltState g.names (1 : Qp).half st.C $$ [Hs]
    · iapply (bbolt.boltState_eq_V g.names _ st.C).2; iexists ν'; iexact Hs
    iunfold dmarkOk at Hdm
    icases Hdm with ⟨%m, %o', G1, G2, %hf⟩
    icombine G1 Hmk gives %he
    have he2 := he.2
    subst he2
    imod ghostVar_update_halves (some (dlR P st.dl) : Option (GMap (GoString × GoString) GoString)) γ.dpd _ _
      $$ G2 H1 with ⟨G2, H1⟩
    imod ghostVar_update_halves (some ∅ : Option Data) γ.dmark _ _ $$ G1 Hmk with ⟨G1, Hmk⟩
    have hab : dlAbsent (dlR P st.dl) st.C := by rw [← hSC]; exact dlAbsent_of_dlsS hdl
    imod Hclose $$ [Hq Hhole Hc' Hh HK Hlast Hregs Hct G1 G2] with -
    · inext
      ileft
      iunfold cmtBodyLast
      ileft
      iexists st.C, Dl, i
      iframe Hq HK Hlast Hfk Hregs Hct
      isplitl [Hhole Hc' Hh]
      · iapply dbCrashKeep_putSame γ.db g.names i Dl st.C ν'
        iframe Hhole
        unfold dbHalfVN
        iexists g
        iframe Hc'
        isplitr
        · ipureintro; exact ⟨rfl, hgns⟩
        rw [onFs_some hfs]; iexact Hh
      unfold dmarkOk
      iexists some ∅, some (dlR P st.dl)
      iframe G1 G2
      ipureintro
      unfold dmFacts
      refine ⟨(fun _ h => by cases h), fun X hX => ?_, fun D0 h => ?_⟩
      · cases hX; exact hab
      · cases h; exact markFacts_empty P.SB st.C
    imodintro
    iframe HW HPk HPr Hopen Hnc Hmk
    isplitl [Hphb Hback Hgc Hs]
    · iapply Hphb
      iapply Hback $$ Hgc Hs
    iapply Hgb
    iexists some (dlR P st.dl)
    iframe H1
    ipureintro; intro X hX; cases hX; rfl

open Fs in
/-- **`dmark_begin` in the backend's mode** (the bulk read's `odb.Begin(false)`, `defragdbAndTrackLastKeys`'s parameter
triple): with the commit invariant, the backend open, a share of the current generation at `gd` with its history entry,
a reader slot and the armed mark, the mark raised to the data `D` the read transaction sees. In crash mode bbolt's read
update is the crash-aware one (`ncAUd true`), through the live case's record (its half at its version, a quarter lent,
as `beginGlue_DBBeginK`). On an error the mark is raised too, at some data, under `|NC={⊤}=>`. -/
theorem dmark_beginM [S : ExtSemantics fsExt] [ok : FsSemOk] [has : HasExt fsExt] [FsNoErrAll]
    (h : bbolt.DB.Begin_storage.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (md : BMode HasLC.hasLC GF) (Hk : Data → IProp GF) (path : GoString) (qo q : Qp) (gd : Gen) (D0 : Data)
    (g : FkG) (hg1 : g.1.1 = true) (hns : γ.db.ns = dbNs path) :
  {{ cmtInvMH γ P W Pk Pkh Pr md Hk ∗ bOpen γ qo ∗ genCur γ.db q (some gd) ∗ genAt γ.db gd.k gd ∗
      levelTok gd.names.lvl ∗ fkVR γ g ∗ ghostVar γ.dmark (1 : Qp).half (some D0 : Option Data) }}
    (App (Val (gd.db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Begin")) (Val #false))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
      (⌜err = GoInterface.nil⌝ ∗ genCur γ.db q (some gd) ∗ ∃ D : Data, bbolt.boltTx tx gd.names 1 (bbolt.TxView.ro D) ∗
        bOpen γ qo ∗ ghostVar γ.dmark (1 : Qp).half (some D : Option Data) ∗ ⌜entWfD (fkEnt P) D⌝) ∨
      (⌜err ≠ GoInterface.nil⌝ ∗ storageErr err ∗ levelTok gd.names.lvl ∗ |NC={⊤}=> genCur γ.db q (some gd) ∗ ∃ D : Data,
        bOpen γ qo ∗ ghostVar γ.dmark (1 : Qp).half (some D : Option Data)) }} := by
  cases md with
  | plain =>
    iintro %Φ ⟨#Hc, Hopen, Hgc, #Hga, Hlt, #Hfv, Hmk⟩ HΦ
    icases cmtInvMH_plain γ P W Pk Pkh Pr Hk $$ Hc with ⟨#Hc, -⟩
    wp_apply (dmark_begin h γ P W Pk path qo q gd D0 g hg1 hns) $$ [$Hc $Hopen $Hgc $Hga $Hlt $Hfv $Hmk]
      as %tx %err Hr
    iapply HΦ
    icases Hr with (Hok | ⟨%He, #Hfmt, Hlt, Hu⟩)
    · ileft; iexact Hok
    · iright
      iframe Hlt
      isplitr
      · ipureintro; exact He
      iframe Hfmt
      iapply ncfupd_of_fupd
      iexact Hu
  | crash i0 KB IC Out gic gout γt gq hh hKBt =>
    simp only [cmtInvMH]
    iintro %Φ ⟨#Hc, Hopen, Hgc, #Hga, Hlt, #Hfv, Hmk⟩ HΦ
    icases genAt_facts γ.db gd.k gd $$ Hga with %hf
    have hnsg : gd.names.ns = γ.db.ns := hf.2.1
    ihave #Hdb : bbolt.isBolt gd.db gd.names $$ []
    · iunfold genAt at Hga
      icases Hga with ⟨-, -, H⟩
      isimp only [onFs_eq] at H
      iexact H
    have hE : (↑cmtN : CoPset) ⊆ ⊤ \ ↑gd.names.ns := by rw [hnsg, hns]; exact cmtN_dbNs path
    have hq : ∀ (X : Data) (μ : Nat), bbolt.boltStateV (GF := GF) gd.names (1 : Qp).half X μ ⊣⊢
        bbolt.boltStateV gd.names (1 : Qp).half.half X μ ∗ bbolt.boltStateV gd.names (1 : Qp).half.half X μ := by
      intro X μ
      conv => lhs; rw [← Qp.half_add_half ((1 : Qp).half)]
      exact (bbolt.boltStateV_fractional gd.names X μ).fractional _ _
    iunfold cmtInvKcH at Hc
    icases Hc with ⟨-, -, -, -, -, -, #HlastInv⟩
    iunfold cmtInvLastR at HlastInv
    icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
    ihave Hau : iprop(notCrashed -∗ AU <{ ∃∃ (q' : Qp) (D : Data), bbolt.boltState gd.names q' D }>
        @ ⊤ \ ↑gd.names.ns, ∅
        <{ bbolt.boltState gd.names q' D,
           COMM notCrashed ∗ genCur γ.db q (some gd) ∗ bOpen γ qo ∗
             ghostVar γ.dmark (1 : Qp).half (some D : Option Data) ∗ ⌜entWfD (fkEnt P) D⌝ }>) $$
        [Hgc Hopen Hmk]
    · iintro Hnc
      iauintro
      unfold atomic_acc
      iinv Hinv with Hb Hclose
      try exact hE
      imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
      iunfold cmtBodyLast at Hb
      icases Hb with (⟨%Dc, %Dl, %i, Hq, Hk, HK, Hlast, >#Hfk, Hregs, Hct, >Hdm⟩ | Hsw | ⟨>#Hst, -⟩)
      rotate_left
      · imod cmtSwapL_gen _ _ _ _ _ _ _ _ $$ [$Hsw $Hgc] with Hf
        iexfalso; iexact Hf
      · iexfalso
        iapply bOpen_stopped γ qo $$ [$Hopen $Hst]
      ihave %hwf := fkRd_wf γ P g Dc hg1 $$ [$Hfv $Hfk]
      ihave Hk := later_mono (dbCrashKeep_take γ.db i Dl Dc) $$ Hk
      icases Hk with ⟨%ν, %nm', Hh, Hhole⟩
      iunfold dbHalfVN at Hh
      icases Hh with ⟨%gd', >Hc', >%hgd', Hh⟩
      icases genCur_agree' γ.db _ _ _ _ $$ [$Hgc $Hc'] with ⟨Hgc, Hc', %Hag⟩
      have hge : gd = gd' := Option.some.inj Hag
      subst hge
      obtain ⟨hn1, -⟩ := hgd'
      subst hn1
      isimp only [onFs_eq] at Hh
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
        imod Hclose $$ [Hq Hh Hc' Hhole HK Hlast Hregs Hct Hdm] with -
        · inext
          ileft
          iunfold cmtBodyLast
          ileft
          iexists Dc, Dl, i
          iframe Hq HK Hlast Hregs Hfk Hct Hdm
          iapply dbCrashKeep_putSame γ.db gd.names i Dl Dc ν'
          iframe Hhole
          unfold dbHalfVN
          iexists gd
          iframe Hc'
          isplitr
          · ipureintro; exact ⟨rfl, hnsg⟩
          rw [onFs_eq]; iexact Hh
        imodintro
        iframe Hnc Hgc Hopen Hmk
      · iintro Hq1
        imod Hcl with -
        icases (bbolt.boltState_eq_V gd.names (1 : Qp).half.half Dc).1 $$ Hq1 with ⟨%ν', Hq1⟩
        ihave %HD := bbolt.boltStateV_agree gd.names _ _ Dc Dc ν' ν $$ [Hq1 Hq2]
        · iframe Hq1 Hq2
        obtain ⟨-, rfl⟩ := HD
        ihave Hh := (hq Dc ν').2 $$ [Hq1 Hq2]
        · iframe Hq1 Hq2
        imod dmarkOk_raise γ P Dc D0 $$ Hdm Hmk with ⟨Hdm, Hmk⟩
        imod Hclose $$ [Hq Hh Hc' Hhole HK Hlast Hregs Hct Hdm] with -
        · inext
          ileft
          iunfold cmtBodyLast
          ileft
          iexists Dc, Dl, i
          iframe Hq HK Hlast Hregs Hfk Hct Hdm
          iapply dbCrashKeep_putSame γ.db gd.names i Dl Dc ν'
          iframe Hhole
          unfold dbHalfVN
          iexists gd
          iframe Hc'
          isplitr
          · ipureintro; exact ⟨rfl, hnsg⟩
          rw [onFs_eq]; iexact Hh
        imodintro
        iframe Hnc Hgc Hopen Hmk
        ipureintro; exact hwf
    have h' := h true gd.db gd.names false (fun p => iprop(genCur γ.db q (some gd) ∗ bOpen γ qo ∗
      ghostVar γ.dmark (1 : Qp).half (some p.1 : Option Data) ∗ ⌜entWfD (fkEnt P) p.1⌝)) 1 false false false
    simp only [bbolt.ncAUd, Bool.false_eq_true, ↓reduceIte] at h'
    wp_apply h' $$ [$Hdb $Hlt Hau] as %tx %err Hr
    · iintro Hnc
      iapply bbolt.readAU_of_unversioned gd.names (fun D => iprop(notCrashed ∗ genCur γ.db q (some gd) ∗
        bOpen γ qo ∗ ghostVar γ.dmark (1 : Qp).half (some D : Option Data) ∗ ⌜entWfD (fkEnt P) D⌝))
      iapply Hau
      iexact Hnc
    icases Hr with (⟨%He, -, %D, Htx, %ν, ⟨Hgc, Hopen, Hmk, %hwf⟩, -⟩ | ⟨%He, #Hfmt, Hlt, Hau⟩)
    · iapply HΦ
      ileft
      isplitr
      · ipureintro; exact He
      iframe Hgc
      iexists D
      iframe Htx Hopen Hmk
      ipureintro; exact hwf
    · iapply HΦ
      iright
      isplitr
      · ipureintro; exact He.1
      iframe Hfmt Hlt
      iintro Hnc
      ihave Hau := Hau $$ Hnc
      imod readAU_fire_any gd.names (fun p => iprop(notCrashed ∗ genCur γ.db q (some gd) ∗ bOpen γ qo ∗
          ghostVar γ.dmark (1 : Qp).half (some p.1 : Option Data) ∗ ⌜entWfD (fkEnt P) p.1⌝)) $$ Hau
        with ⟨%p, Hnc, Hgc, Hopen, Hmk, -⟩
      imodintro
      iframe Hnc Hgc
      iexists p.1
      iframe Hopen Hmk

end proof

end EtcdGrove
end Perennial
