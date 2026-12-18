/-
**The closer token's lent half** (gap 6, #92 landing 2a-bis; ledger 2026-12-18, "the closer token's lent half,
`dfInv`"; `notes/defrag-proof/plan.md`, "Gap 6"): the laws of `dfInv` (`InvBackend.lean`). The non-blocking
defragmentation reads `b.db.Path()` outside the batch lock, whose `dbRestF` keeps half of the closer token; `dfInv`
keeps the other half, which a holder of `defragRes`'s lend token (`dfTok`) lends out for the call (the read is not
atomic, so the half cannot be read inside the invariant) and gives back (`df_lend`, `df_return`; `dfGen_path` for the
call), and the swap lends while it closes and reopens the database (`swap_enter_inv`, `swap_back_own`,
`finishDefrag`). `Close`, once the backend stopped (`cmtInv_stopped` in plain mode), takes it for good (`df_close`).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Spec.go_etcd_io.bbolt.DB__Path

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode

section clo
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A quarter of the current generation is an eighth and two sixteenths. -/
theorem genCur_quarter (γv : VDB) (a : Option Gen) :
    genCur (GF := GF) γv (1 : Qp).half.half a ⊣⊢
      genCur γv (1 : Qp).half.half.half a ∗ genCur γv (1 : Qp).half.half.half.half a ∗
        genCur γv (1 : Qp).half.half.half.half a := by
  have e : (1 : Qp).half.half =
      (1 : Qp).half.half.half + ((1 : Qp).half.half.half.half + (1 : Qp).half.half.half.half) := by
    rw [Qp.half_add_half, Qp.half_add_half]
  have hf := (ghostVar_fractional (GF := GF) γv.cur a).fractional
  unfold genCur
  rw [show ghostVar (GF := GF) γv.cur (1 : Qp).half.half a = ghostVar γv.cur
    ((1 : Qp).half.half.half + ((1 : Qp).half.half.half.half + (1 : Qp).half.half.half.half)) a by rw [← e]]
  constructor
  · iintro H
    icases (hf _ _).1 $$ H with ⟨H1, H2⟩
    icases (hf _ _).1 $$ H2 with ⟨H2, H3⟩
    iframe H1 H2 H3
  · iintro ⟨H1, H2, H3⟩
    iapply (hf _ _).2
    iframe H1
    iapply (hf _ _).2
    iframe H2 H3

/-- **Lend the closer's half** (gap 6): with the lend token not lent, a share of the current generation `gd` (which
names the invariant's half) and a share `f` of the open flag (which refutes the closed case; it stays in the invariant
as the lend's mark, which `Close` refutes by `bStopped`): the invariant's sixteenth of `genCur` and half of `gd`'s
closer come out, the token lent at `f`. -/
theorem df_lend (γ : BNames) (q f : Qp) (gd : Gen) :
    dfTok (GF := GF) γ ∗ genCur γ.db q (some gd) ∗ dghostVar γ.opn (DFrac.own f) false ⊢
    |={⊤}=> dfLentTok γ f ∗ genCur γ.db q (some gd) ∗ genCur γ.db (1 : Qp).half.half.half.half (some gd) ∗
      onFs (bbolt.boltCloserQ gd.names (1 : Qp).half) := by
  iintro ⟨Ht, Hc, Hop⟩
  iunfold dfTok at Ht
  icases Ht with ⟨%γL, #Hinv, Hl⟩
  iunfold dfInv at Hinv
  iinv Hinv with Hb Hclose
  iunfold dfBody at Hb
  icases Hb with (⟨>Ha, >Hl'⟩ | Hlb | ⟨>#Hst, -, -⟩)
  · iunfold dfAt at Ha
    icases Ha with ⟨%gd', Hc', Hcl⟩
    icases genCur_agree' γ.db _ _ _ _ $$ [$Hc $Hc'] with ⟨Hc, Hc', %Hag⟩
    have he : gd = gd' := Option.some.inj Hag
    subst he
    imod ghostVar_update_halves (GF := GF) (some f) γL none none $$ Hl Hl' with ⟨Hl, Hl'⟩
    imod Hclose $$ [Hl' Hop] with -
    · inext; iunfold dfBody; iright; ileft; iexists f; iframe Hl' Hop
    imodintro
    iframe Hc Hc' Hcl
    iunfold dfLentTok; iexists γL; iframe Hl; iunfold dfInv; iexact Hinv
  · icases Hlb with >Hlb
    icases Hlb with ⟨%f', Hl', -⟩
    icombine Hl Hl' gives %h
    exact absurd h.2 (by simp)
  · icombine Hop Hst gives %h
    exact absurd h.2 (by decide)

/-- **Give the closer's half back** (gap 6), at the current generation `gd` (the same as at the lend, or the swap's
new one): the invariant open again, the lend token not lent, the share of the open flag back. -/
theorem df_return (γ : BNames) (f : Qp) (gd : Gen) :
    dfLentTok (GF := GF) γ f ∗ genCur γ.db (1 : Qp).half.half.half.half (some gd) ∗
      onFs (bbolt.boltCloserQ gd.names (1 : Qp).half) ⊢
    |={⊤}=> dfTok γ ∗ dghostVar γ.opn (DFrac.own f) false := by
  iintro ⟨Ht, Hc, Hcl⟩
  iunfold dfLentTok at Ht
  icases Ht with ⟨%γL, #Hinv, Hl⟩
  iunfold dfInv at Hinv
  iinv Hinv with Hb Hclose
  iunfold dfBody at Hb
  icases Hb with (⟨-, >Hl'⟩ | Hlb | ⟨-, -, >Hl'⟩)
  · icombine Hl Hl' gives %h
    exact absurd h.2 (by simp)
  · icases Hlb with >Hlb
    icases Hlb with ⟨%f', Hl', Hop⟩
    icombine Hl Hl' gives %h
    have hf : f = f' := Option.some.inj h.2
    subst hf
    imod ghostVar_update_halves (GF := GF) (none : Option Qp) γL _ _ $$ Hl Hl' with ⟨Hl, Hl'⟩
    imod Hclose $$ [Hl' Hc Hcl] with -
    · inext; iunfold dfBody; ileft; iframe Hl'; iunfold dfAt; iexists gd; iframe Hc Hcl
    imodintro
    iframe Hop
    iunfold dfTok; iexists γL; iframe Hl; iunfold dfInv; iexact Hinv
  · icombine Hl Hl' gives %h
    exact absurd h.2 (by simp)

/-- **`Close` takes the closer's half** (gap 6), once the backend stopped: a lend is refuted by `bStopped`, a second
close by the swap's data (whole in the closed case and in the closer's `dbRestF`); the generation is the closer's
(its share of `genCur`). -/
theorem df_close (γ : BNames) (γL : GName) (q : Qp) (gd : Gen) (X : Data) :
    dfInv (GF := GF) γ γL ∗ bStopped γ ∗ genCur γ.db q (some gd) ∗ swpTok γ.db 1 X ⊢
    |={⊤}=> genCur γ.db q (some gd) ∗ onFs (bbolt.boltCloserQ gd.names (1 : Qp).half) := by
  iintro ⟨#Hinv, #Hst, Hc, Hs⟩
  iunfold dfInv at Hinv
  iinv Hinv with Hb Hclose
  iunfold dfBody at Hb
  icases Hb with (⟨>Ha, >Hl'⟩ | Hlb | ⟨-, >Hsx, -⟩)
  · iunfold dfAt at Ha
    icases Ha with ⟨%gd', Hc', Hcl⟩
    icases genCur_agree' γ.db _ _ _ _ $$ [$Hc $Hc'] with ⟨Hc, -, %Hag⟩
    have he : gd = gd' := Option.some.inj Hag
    subst he
    imod Hclose $$ [Hl' Hs] with -
    · inext; iunfold dfBody; iright; iright; unfold bStopped; iframe Hst Hl'; iexists X; iexact Hs
    imodintro
    iframe Hc Hcl
  · icases Hlb with >Hlb
    icases Hlb with ⟨%f', -, Hop⟩
    unfold bStopped
    icombine Hop Hst gives %h
    exact absurd h.2 (by decide)
  · icases Hsx with ⟨%X', Hs'⟩
    unfold swpTok
    icombine Hs Hs' gives %h
    exact absurd h.1 (Qp_one_add_not_le 1)

/-- Two halves and any share of the current generation are too much. -/
theorem genCur_excl3 (γv : VDB) (q : Qp) (x y z : Option Gen) :
    genCur (GF := GF) γv (1 : Qp).half x ∗ genCur γv (1 : Qp).half y ∗ genCur γv q z ⊢ False := by
  unfold genCur
  iintro ⟨H1, H2, H3⟩
  icombine H1 H2 gives %h
  obtain ⟨-, rfl⟩ := h
  ihave H12 : ghostVar (GF := GF) γv.cur 1 x $$ [H1 H2]
  · iapply (ghostVar_split_half (GF := GF) γv.cur 1 x).2; iframe H1 H2
  icombine H12 H3 gives %h
  exact absurd h.1 (Qp_one_add_not_le q)

/-- **The plain backend stopped** (gap 6, for `Close`): with the commit invariant's half of bbolt's state (`dbHalf`,
which the stop took out) and another share of the current generation, the commit invariant is in its stopped case. -/
theorem cmtInv_stopped (γ : BNames) (P : BParams) (W Pk : IProp GF) (D : Data) (q : Qp) (db : Loc) :
    cmtInv (GF := GF) γ P W Pk ∗ dbHalf γ.db D ∗ genCurAt γ.db q db ⊢
    |={⊤}=> bStopped γ ∗ dbHalf γ.db D ∗ genCurAt γ.db q db := by
  iintro ⟨#Hinv, Hh, Hc⟩
  iunfold genCurAt at Hc
  icases Hc with ⟨%gd0, Hc, #Ha0, %h0⟩
  iunfold cmtInv at Hinv
  iinv Hinv with Hbody Hclose
  iunfold cmtBody at Hbody
  icases Hbody with (⟨%Dc', %dbm, >Hh', -, -, -⟩ | ⟨>#Hstp, Hrest⟩)
  · iunfold dbHalf at Hh
    icases Hh with ⟨%nm, Hh⟩
    iunfold dbHalfN at Hh
    icases Hh with ⟨%gd, Hc1, -, -⟩
    icases Hh' with (Hh' | ⟨Hc2, -⟩)
    · iunfold dbHalfAt at Hh'
      icases Hh' with ⟨Hc2, -, -⟩
      iexfalso; iapply genCur_excl3 γ.db q _ _ (some gd0); iframe Hc1 Hc2 Hc
    · iexfalso; iapply genCur_excl3 γ.db q _ _ (some gd0); iframe Hc1 Hc2 Hc
  imod Hclose $$ [Hrest] with -
  · inext; iunfold cmtBody; iright; iframe Hstp Hrest
  imodintro
  iframe Hstp Hh
  iunfold genCurAt; iexists gd0; iframe Hc Ha0; ipureintro; exact h0

/-- **The non-blocking `Path`** (gap 6; `createDefragTmpDB.spec`'s parameter triple, and `backend.go:720`): with a
share `q` of the open token and `defragRes` but `b.db`'s quarter (`dfGen γ db`: the current generation at `db`, the
lend token), at the backend's file `path`, `db.Path()` returns `path`: the closer's half lent for the call. -/
theorem dfGen_path [package_sem : go_etcd_io.bbolt.Assumptions] (hP : bbolt.DB.Path.spec (GF := GF) (hG := hG))
    (γ : BNames) (db : Loc) (q : Qp) (path : GoString) :
    {{ bFile (GF := GF) γ path ∗ bOpen γ q ∗ dfGen γ db }}
      (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Path")) (Val #()))
    {{ RET #path; bFile γ path ∗ bOpen γ q ∗ dfGen γ db }} := by
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · iintro %Φ ⟨-, -, Hg⟩ HΦ
    iunfold dfGen at Hg
    icases Hg with ⟨Hg, -⟩
    iunfold genCurAt at Hg
    icases Hg with ⟨%gd, -, Ha, -⟩
    iunfold genAt at Ha
    icases Ha with ⟨-, -, Ha⟩
    isimp only [onFs_none hfs] at Ha
    iexfalso; iexact Ha
  · iintro %Φ ⟨#Hbf, Ho, Hg⟩ HΦ
    iunfold dfGen at Hg
    icases Hg with ⟨Hg, Htok⟩
    iunfold genCurAt at Hg
    icases Hg with ⟨%gd, Hc, #Ha, %hdb⟩
    subst hdb
    iunfold bOpen at Ho
    icases Ho with ⟨Hop, Hcls⟩
    imod df_lend γ _ _ gd $$ [$Htok $Hc $Hop] with ⟨Hlt, Hc, Hc', Hcl⟩
    isimp only [onFs_some hfs] at Hcl
    ihave #Hbf' := Hbf
    iunfold bFile at Hbf'
    icases Hbf' with ⟨-, %hns⟩
    icases genAt_path_eq γ.db gd.k gd path hns.1 $$ Ha with %hp
    ihave #Hb : bbolt.isBolt gd.db gd.names $$ []
    · iunfold genAt at Ha
      icases Ha with ⟨-, -, H⟩
      isimp only [onFs_some hfs] at H
      iexact H
    iapply wp_fupd
    wp_apply (hP gd.db gd.names (1 : Qp).half) $$ [$Hb $Hcl] as Hcl
    ihave Hcl : onFs (GF := GF) (bbolt.boltCloserQ gd.names (1 : Qp).half) $$ [Hcl]
    · rw [onFs_some hfs]; iexact Hcl
    imod df_return γ _ gd $$ [$Hlt $Hc' $Hcl] with ⟨Htok, Hop⟩
    rw [hp]
    imodintro
    iapply HΦ
    iframe Hbf
    isplitl [Hop Hcls]
    · iunfold bOpen; iframe Hop Hcls
    iunfold dfGen
    iframe Htok
    iunfold genCurAt; iexists gd; iframe Hc Ha; ipureintro; rfl

end clo

end backend
end EtcdGrove
end Perennial
