/-
Lean-first (no Rocq counterpart).

# etcdapi: the round's start and close (2026-12-06, W2f of `notes/bbolt-etcdapi-proof.md`)

The ghost laws `checkRound` needs around its clients, beside `Ghost.lean`'s (the lend, a token's issue):
- **the start**: the clock moves to the new round (`clk_round`), the round's names are allocated
  (`round_alloc`), and an earlier round's pending transaction is issued again, unrecorded, while the
  checker holds the whole permission (`tok_reissue`: no other token is issued yet, and the
  transaction's `recTok` is the checker's, so its token is in neither map);
- **the close**: with the whole permission back, the history's invariant is closed (`hist_close`): its
  fields are at rest (for the unlocked read of `h.ops`), and no token is parked, so the issued ones are
  the recorded ones.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Witness

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProofMode
open github_com.anishathalye.porcupine
open bbolt (Data BktData BoltEnt bktEnts)

section round
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [eg : EtcdapiGS]

/-- **The clock moves to round `ρ + 1`** (its reading `(ρ+1, 0)`, after every earlier one). -/
theorem clk_round (E : CoPset) (hE : ↑clkN ⊆ E) (ρ c : Nat) :
    £ 1 ∗ clkCtx (GF := GF) ∗ ghostVar eg.cur (1 : Qp).half ((ρ, c) : Clk) ⊢ |={E}=>
      ghostVar eg.cur (1 : Qp).half ((ρ + 1, 0) : Clk) ∗ clkLb ((ρ + 1, 0) : Clk) := by
  iintro ⟨Hlc, #Hclk, Hc'⟩
  unfold clkCtx
  imod inv_acc (E := E) hE $$ Hclk with ⟨Hci, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hci with Hci
  unfold clkInv
  icases Hci with ⟨%L, %cur, Ha, Hc, %hL⟩
  ihave %Hcur := ghostVar_agree eg.cur cur (1 : Qp).half ((ρ, c) : Clk) (1 : Qp).half $$ Hc Hc'
  subst Hcur
  have hlt : ∀ a ∈ L, clkLt a ((ρ + 1, 0) : Clk) := by
    intro a ha
    rcases clk_le_last hL.1 hL.2 ha with rfl | h
    · unfold clkLt; left; exact Nat.lt_succ_self _
    · unfold clkLt at *; simp only at h; omega
  imod monoListAuthOwn_update_app (GF := GF) (γ := eg.clk) (l := L) [((ρ + 1, 0) : Clk)] $$ Ha
    with ⟨Ha, Hlb⟩
  imod ghostVar_update_halves ((ρ + 1, 0) : Clk) eg.cur _ _ $$ Hc Hc' with ⟨Hc, Hc'⟩
  imod Hclose $$ [Ha Hc] with -
  · inext
    iexists L ++ [((ρ + 1, 0) : Clk)], ((ρ + 1, 0) : Clk)
    iframe
    ipureintro
    refine ⟨List.getLast?_concat .., ?_⟩
    rw [List.pairwise_append]
    exact ⟨hL.2, List.pairwise_singleton _ _, fun a ha b hb => by
      rw [List.mem_singleton] at hb; subst hb; exact hlt a ha⟩
  imodintro
  iframe Hc'
  unfold clkLb
  iexists L ++ [((ρ + 1, 0) : Clk)]
  iframe
  ipureintro; simp

/-- **A round's names**: no token issued or parked, the whole permission, no record, nothing lent. -/
theorem round_alloc :
    ⊢ |==> ∃ γr : RoundNames, ghostMapAuth (GF := GF) γr.iss 1 (∅ : GMap Tok Unit) ∗
      ghostMapAuth γr.un 1 (∅ : GMap Tok Qp) ∗ ghostVar γr.w 1 () ∗
      ghostVar γr.abs (1 : Qp).half ([] : List Rec) ∗ ghostVar γr.abs (1 : Qp).half ([] : List Rec) ∗
      ghostVar γr.lend (1 : Qp).half (none : Option (Qp × Nat × GoSlice)) ∗
      ghostVar γr.lend (1 : Qp).half (none : Option (Qp × Nat × GoSlice)) := by
  imod ghost_map_alloc_empty (GF := GF) (K := Tok) (V := Unit) with ⟨%γi, Hi⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Tok) (V := Qp) with ⟨%γu, Hu⟩
  imod ghostVar_alloc (GF := GF) () with ⟨%γw, Hw⟩
  imod ghostVar_alloc (GF := GF) ([] : List Rec) with ⟨%γa, Ha⟩
  imod ghostVar_alloc (GF := GF) (none : Option (Qp × Nat × GoSlice)) with ⟨%γl, Hl⟩
  icases (ghostVar_split_half γa 1 ([] : List Rec)).1 $$ Ha with ⟨Ha1, Ha2⟩
  icases (ghostVar_split_half γl 1 (none : Option (Qp × Nat × GoSlice))).1 $$ Hl with ⟨Hl1, Hl2⟩
  imodintro
  iexists ⟨γi, γu, γw, γa, γl⟩
  iframe

/-- **An earlier round's pending transaction issued again** (at the round's start, the checker
holding the whole permission and the transaction's `recTok`): unrecorded, parking half of the
permission. -/
theorem tok_reissue (E : CoPset) (hE : ↑histN ⊆ E) (ρ : Nat) (h : Loc) (γr : RoundNames) (tok : Tok) :
    £ 1 ∗ inv histN (histInv (GF := GF) ρ h γr) ∗ roundIs ρ γr ∗ ghostVar γr.w 1 () ∗ recTok tok
      ⊢ |={E}=> ghostVar γr.w (1 : Qp).half () ∗ recTok tok ∗ tokUnrec ρ tok (1 : Qp).half := by
  iintro ⟨Hlc, #Hinv, #Hround, Hw, Htok⟩
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  unfold histInv
  icases Hi with (Hi | Hcl)
  · unfold histOpen
    icases Hi with ⟨%c', %sl', %ops', %abs', %I, %U, %hc', %hcb, Hf, #Hsl', Hcur, Habs', Hrecs, Htoks,
      HI, HU, HUw, %HIU⟩
    cases hU : U !! tok with
    | some q =>
      icases (BigSepM.bigSepM_delete hU).1 $$ HUw with ⟨Hq, -⟩
      ihave %Hv := ghostVar_valid_2 γr.w () q () 1 $$ Hq Hw
      exact (qp_add_one_not_le q Hv.1).elim
    | none =>
    cases hI : I !! tok with
    | some u =>
      rcases HIU tok (by rw [hI]; rfl) with h1 | h1
      · obtain ⟨r, hr, hrt⟩ := List.mem_map.1 h1
        icases BigSepL.bigSepL_mem (Φ := fun r : Rec => recTok (GF := GF) r.tok) hr $$ Htoks with Htr
        rw [hrt]
        unfold recTok
        iexfalso
        iapply token_exclusive $$ Htr Htok
      · rw [hU] at h1; cases h1
    | none =>
    imod ghost_map_insert_persist tok () hI $$ HI with ⟨HI, -⟩
    imod ghost_map_insert tok (1 : Qp).half hU $$ HU with ⟨HU, Hun⟩
    icases (ghostVar_split_half γr.w 1 ()).1 $$ Hw with ⟨Hw1, Hw2⟩
    imod Hclose $$ [Hf Hcur Habs' Hrecs Htoks HI HU HUw Hw2] with -
    · inext
      ileft
      iexists c', sl', ops', abs', I.insert tok (), U.insert tok (1 : Qp).half
      isplitr
      · ipureintro; exact hc'
      isplitr
      · ipureintro; exact hcb
      iframe Hf Hcur Habs' Hrecs Htoks HI HU
      isplitr
      · iexact Hsl'
      isplitl [HUw Hw2]
      · iapply (BigSepM.bigSepM_insert hU).2
        iframe
      ipureintro
      intro tok' htok
      by_cases ht : tok' = tok
      · subst ht; right; rw [GMap.lookup_insert]; rfl
      · rw [GMap.lookup_insert_ne _ _ (Ne.symm ht)] at htok
        rcases HIU tok' htok with h1 | h1
        · left; exact h1
        · right; rw [GMap.lookup_insert_ne _ _ (Ne.symm ht)]; exact h1
    imodintro
    iframe Hw1 Htok
    unfold tokUnrec
    iexists γr
    iframe Hround Hun
  · ihave %Hv := ghostVar_valid_2 γr.w () 1 () 1 $$ Hw Hcl
    exact (qp_add_one_not_le 1 Hv.1).elim

/-- **The round's close** (the whole permission back): the fields at rest (half of `h.ops`, for the
unlocked read), the clock's half, the records with their facts and `recTok`s, the issued tokens, each
recorded (no token is parked: a parked fraction with the whole permission would exceed `1`). -/
theorem hist_close (ρ : Nat) (h : Loc) (γr : RoundNames) :
    £ 1 ∗ inv histN (histInv (GF := GF) ρ h γr) ∗ ghostVar γr.w 1 () ⊢ |={⊤}=>
    ∃ (c : Nat) (sl : GoSlice) (ops : List Operation) (abs : List Rec) (I : GMap Tok Unit),
      hOps h ↦{DFrac.own (1 : Qp).half} sl ∗ sl ↦*□ ops ∗
      ghostVar eg.cur (1 : Qp).half ((ρ, c) : Clk) ∗
      ([∗list] o;r ∈ ops;abs, opRec ρ o r) ∗ ([∗list] r ∈ abs, recTok r.tok) ∗
      ghostMapAuth γr.iss 1 I ∗
      ⌜c < 2 ^ 63 ∧ (∀ r ∈ abs, r.call < neverN) ∧ ∀ tok, (I !! tok).isSome → tok ∈ abs.map Rec.tok⌝ := by
  iintro ⟨Hlc, #Hinv, Hw⟩
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  unfold histInv
  icases Hi with (Hi | Hcl)
  · unfold histOpen
    icases Hi with ⟨%c, %sl, %ops, %abs, %I, %U, %hc, %hcb, Hf, #Hsl, Hcur, Habs, Hrecs, Htoks,
      HI, HU, HUw, %HIU⟩
    by_cases hU : ∃ k q, U !! k = some q
    · obtain ⟨k, q, hk⟩ := hU
      icases (BigSepM.bigSepM_delete hk).1 $$ HUw with ⟨Hq, -⟩
      ihave %Hv := ghostVar_valid_2 γr.w () q () 1 $$ Hq Hw
      exact (qp_add_one_not_le q Hv.1).elim
    unfold histFields
    icases Hf with (⟨-, Ho, -⟩ | ⟨%q, -, Hq⟩)
    · imod Hclose $$ [Hw] with -
      · inext; iright; iexact Hw
      imodintro
      iexists c, sl, ops, abs, I
      iframe Ho Hcur Hrecs Htoks HI
      isplitr
      · iexact Hsl
      ipureintro
      refine ⟨hc, hcb, fun tok htok => ?_⟩
      rcases HIU tok htok with h1 | h1
      · exact h1
      · exfalso
        cases e : U !! tok with
        | none => rw [e] at h1; cases h1
        | some q => exact hU ⟨tok, q, e⟩
    · ihave %Hv := ghostVar_valid_2 γr.w () q () 1 $$ Hq Hw
      exact (qp_add_one_not_le q Hv.1).elim
  · ihave %Hv := ghostVar_valid_2 γr.w () 1 () 1 $$ Hw Hcl
    exact (qp_add_one_not_le 1 Hv.1).elim

end round

end bbolt_etcdapi
end EtcdGrove
end Perennial
