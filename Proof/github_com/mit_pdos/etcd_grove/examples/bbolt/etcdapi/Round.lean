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


/-! ## Pure lemmas for the round's facts -/

section pure
variable [GooseExts]

/-- The durable prefix is a prefix of the log. -/
theorem durPre_prefix : ∀ (evs : List Ev) (δ : Nat), durPre evs δ <+: evs
  | [], _ => List.prefix_refl _
  | .read tok τ :: es, δ => by
    simp only [durPre]; exact List.prefix_cons_inj _ |>.2 (durPre_prefix es δ)
  | .commit tok t τ :: es, δ => by
    simp only [durPre]
    split
    · exact List.nil_prefix
    · exact List.prefix_cons_inj _ |>.2 (durPre_prefix es (δ - 1))

theorem commitToks_append (es es' : List Ev) :
    commitToks (es ++ es') = commitToks es ++ commitToks es' := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [commitToks, ih]

theorem mem_commitToks {es : List Ev} {tok : Tok} {t : TxnA} {τ : Clk} (h : Ev.commit tok t τ ∈ es) :
    tok ∈ commitToks es := by
  induction es with
  | nil => cases h
  | cons e es ih =>
    rcases List.mem_cons.1 h with h | h
    · subst h; simp [commitToks]
    · have := ih h
      cases e <;> simp [commitToks, this]

/-- A list with no commit has no commit event. -/
theorem nCommits_zero_not_mem {es : List Ev} (h : nCommits es = 0) (tok : Tok) (t : TxnA) (τ : Clk) :
    Ev.commit tok t τ ∉ es := by
  intro hm
  have := mem_commitToks hm
  unfold nCommits at h
  rw [List.length_eq_zero_iff] at h
  induction es with
  | nil => cases hm
  | cons e es ih =>
    cases e with
    | commit _ _ _ => simp [commitsOf] at h
    | read _ _ =>
      simp only [commitsOf] at h
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm
      · exact ih h hm (by simpa [commitToks] using this)

theorem nCommits_append (es es' : List Ev) : nCommits (es ++ es') = nCommits es + nCommits es' := by
  unfold nCommits; rw [commitsOf_append, List.length_append]

theorem nCommits_prefix {es es' : List Ev} (h : es <+: es') : nCommits es ≤ nCommits es' := by
  obtain ⟨r, rfl⟩ := h; rw [nCommits_append]; omega

/-- **The window's pure step**: a commit durable at an index at most that of `es_a` (both prefixes of
the log, comparable) is in `es_a`, so a commit of the same token after `es_a` would be a second one. -/
theorem commit_not_after {evs es_a es'' : List Ev} {δ : Nat} (wf : LogWf evs δ)
    (hpa : es_a <+: evs) (hp'' : es'' <+: evs) (hle : nCommits es'' ≤ nCommits es_a)
    {tok : Tok} {t t' : TxnA} {τ τ' : Clk} (h'' : Ev.commit tok t' τ' ∈ es'')
    (hd : Ev.commit tok t τ ∈ evs.drop es_a.length) : False := by
  have hin : Ev.commit tok t' τ' ∈ es_a := by
    rcases List.prefix_or_prefix_of_prefix hpa hp'' with h | h
    · obtain ⟨rest, rfl⟩ := h
      rw [nCommits_append] at hle
      rcases List.mem_append.1 h'' with h1 | h1
      · exact h1
      · exact absurd h1 (nCommits_zero_not_mem (by omega) tok t' τ')
    · exact h.subset h''
  obtain ⟨rest, hrest⟩ := hpa
  have hdr : evs.drop es_a.length = rest := by rw [← hrest, List.drop_left]
  rw [hdr] at hd
  have hnd := wf.commits_nodup
  rw [← hrest, commitToks_append] at hnd
  exact (List.nodup_append.1 hnd).2.2 _ (mem_commitToks hin) _ (mem_commitToks hd) rfl

/-- A list of pairs whose equal keys have equal values maps each key to its value. -/
theorem lookup_of_consistent {β : Type} : ∀ (l : List (Tok × β)),
    (∀ p1 ∈ l, ∀ p2 ∈ l, p1.1 = p2.1 → p1.2 = p2.2) → ∀ p ∈ l, l.lookup p.1 = some p.2
  | [], _, p, hp => by cases hp
  | (a, b) :: l, hc, p, hp => by
    simp only [List.lookup]
    by_cases hpa : p.1 = a
    · have : (p.1 == a) = true := by simp [hpa]
      rw [this]
      exact congrArg some (hc (a, b) (List.mem_cons_self ..) p hp hpa.symm)
    · have : (p.1 == a) = false := by simp [hpa]
      rw [this]
      rcases List.mem_cons.1 hp with h | h
      · subst h; exact absurd rfl hpa
      · exact lookup_of_consistent l (fun p1 h1 p2 h2 => hc p1 (List.mem_cons_of_mem _ h1) p2
          (List.mem_cons_of_mem _ h2)) p h

end pure

section round
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [eg : EtcdapiGS]


/-! ## Facts from persistent families (for `RoundFacts`' functions and prefixes) -/

/-- **A function from an agreeing persistent family**: the pairs `l`, each holding `Q`, whose equal
keys agree, are the graph of `fun tok => (l.lookup tok).getD default` (`callOf`, `decided`). -/
theorem fn_of_agree {β : Type} [Inhabited β] (Q : Tok → β → IProp GF) [∀ t b, Persistent (Q t b)]
    (hag : ∀ t b1 b2, (Q t b1 ∗ Q t b2 : IProp GF) ⊢ ⌜b1 = b2⌝) (l : List (Tok × β)) :
    ([∗list] p ∈ l, Q p.1 p.2) ⊢ ⌜∀ p ∈ l, (l.lookup p.1).getD default = p.2⌝ := by
  iintro #H
  ihave Hc : (⌜∀ pp : (Tok × β) × (Tok × β), pp.1 ∈ l → pp.2 ∈ l → pp.1.1 = pp.2.1 →
      pp.1.2 = pp.2.2⌝ : IProp GF) $$ []
  · iapply (pure_forall (PROP := IProp GF)).2
    iintro %pp
    obtain ⟨⟨k1, b1⟩, ⟨k2, b2⟩⟩ := pp
    by_cases h1 : (k1, b1) ∈ l
    · by_cases h2 : (k2, b2) ∈ l
      · by_cases h3 : k1 = k2
        · subst h3
          ihave Q1 := BigSepL.bigSepL_mem (Φ := fun p : Tok × β => Q p.1 p.2) h1 $$ H
          ihave Q2 := BigSepL.bigSepL_mem (Φ := fun p : Tok × β => Q p.1 p.2) h2 $$ H
          ihave %He := hag k1 b1 b2 $$ [Q1 Q2]
          · iframe Q1 Q2
          ipureintro; intro _ _ _; exact He
        · ipureintro; intro _ _ h; exact absurd h h3
      · ipureintro; intro _ h; exact absurd h h2
    · ipureintro; intro h; exact absurd h h1
  icases Hc with %Hc
  ipureintro
  intro p hp
  rw [lookup_of_consistent l (fun p1 h1 p2 h2 h => Hc (p1, p2) h1 h2 h) p hp]
  rfl

/-- The lower bounds `Ls` of a monotone list are prefixes of its authority (kept). -/
theorem auth_lbs {A : Type} [Pos.Countable A] (γ : GName) (q : Qp) (L : List A) :
    ∀ Ls : List (List A), monoListAuthOwn (GF := GF) γ q L ∗ ([∗list] l ∈ Ls, monoListLbOwn γ l) ⊢
      monoListAuthOwn γ q L ∗ ⌜∀ l ∈ Ls, l <+: L⌝
  | [] => by
    iintro ⟨Ha, -⟩
    iframe Ha
    ipureintro; intro l hl; cases hl
  | l0 :: Ls => by
    iintro ⟨Ha, Hl0, Hls⟩
    ihave %H0 := mono_list_auth_lb_valid γ q L l0 $$ Ha Hl0
    icases auth_lbs γ q L Ls $$ [Ha Hls] with ⟨Ha, %Hs⟩
    · iframe
    iframe Ha
    ipureintro
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact H0.2
    · exact Hs l hl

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
