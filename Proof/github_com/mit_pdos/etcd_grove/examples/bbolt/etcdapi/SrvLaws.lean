/-
Lean-first (no Rocq counterpart).

# etcdapi: the server's laws, proved (2026-12-06, W3a of `notes/bbolt-etcdapi-proof.md`, §B)

A defs module (no linked result is needed): the proofs `<law>_law_holds` of the laws stated in
`SrvInv.lean` (`srvRaise`, `srvReset`, `srvCommit`, `srvRead`, `srvOpenAU`), which the server's proofs
take as `=<law>_law_holds` callees (CLAUDE.md, "Import tiers"), and the log's lemmas they rest on: an
event appended at the clock's current reading (`LogWf_snoc_read`, `LogWf_snoc_commit`), the clock's
readings bounding every recorded time (`evOks_clk`), a spent token's freshness (`lpR_fresh`,
`lpC_fresh`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvInv

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProofMode
open bbolt (Data BktData BoltEnt bktEnts)

/-! ## The log's pure lemmas (an event appended) -/

section pure
variable [GooseExts]

theorem clkLe_refl (a : Clk) : clkLe a a := .inr ⟨rfl, Nat.le_refl _⟩

theorem clkLt_le {a b : Clk} (h : clkLt a b) : clkLe a b := by
  rcases h with h | ⟨h1, h2⟩
  · exact .inl h
  · exact .inr ⟨h1, Nat.le_of_lt h2⟩

theorem clkLe_trans {a b c : Clk} (h1 : clkLe a b) (h2 : clkLe b c) : clkLe a c := by
  unfold clkLe at *; omega

/-- Every reading is at most the last one. -/
theorem clk_le_last {L : List Clk} {cur τ : Clk} (hl : L.getLast? = some cur)
    (hs : L.Pairwise clkLt) (hm : τ ∈ L) : clkLe τ cur := by
  obtain ⟨L0, rfl⟩ : ∃ L0, L = L0 ++ [cur] := by
    have hne : L ≠ [] := by rintro rfl; simp at hl
    refine ⟨L.dropLast, ?_⟩
    rw [List.getLast?_eq_some_getLast hne] at hl
    rw [← Option.some.inj hl]; exact (List.dropLast_concat_getLast hne).symm
  rcases List.mem_append.1 hm with hm | hm
  · exact clkLt_le ((List.pairwise_append.1 hs).2.2 τ hm cur (List.mem_singleton_self _))
  · rw [List.mem_singleton.1 hm]; exact clkLe_refl _

/-- The whole log is durable once its commits are. -/
theorem durPre_of_le {es : List Ev} {δ : Nat} (h : nCommits es ≤ δ) : durPre es δ = es := by
  induction es generalizing δ with
  | nil => simp [durPre]
  | cons e es ih =>
    cases e with
    | read tok τ =>
      simp only [durPre]; rw [ih (by simpa [nCommits, commitsOf] using h)]
    | commit tok t τ =>
      have h' : nCommits es + 1 ≤ δ := by simpa [nCommits, commitsOf] using h
      have h0 : δ ≠ 0 := by omega
      simp only [durPre, h0, ite_false]; rw [ih (by omega)]

/-- The durable prefix of a longer log is longer. -/
theorem durPre_prefix_mono {a b : List Ev} (h : a <+: b) (δ : Nat) : durPre a δ <+: durPre b δ := by
  induction a generalizing b δ with
  | nil => simp [durPre]
  | cons e a ih =>
    obtain ⟨t, rfl⟩ := h
    have ht : a <+: a ++ t := List.prefix_append _ _
    cases e with
    | read tok τ =>
      simp only [List.cons_append, durPre]
      exact List.cons_prefix_cons.2 ⟨rfl, ih ht δ⟩
    | commit tok t' τ =>
      simp only [List.cons_append, durPre]
      by_cases h0 : δ = 0
      · simp [h0]
      · simp only [h0, ite_false]
        exact List.cons_prefix_cons.2 ⟨rfl, ih ht (δ - 1)⟩

theorem commitsOf_snoc_read (es : List Ev) (tok : Tok) (τ : Clk) :
    commitsOf (es ++ [Ev.read tok τ]) = commitsOf es := by
  rw [commitsOf_append]; simp [commitsOf]

theorem commitsOf_snoc_commit (es : List Ev) (tok : Tok) (t : TxnA) (τ : Clk) :
    commitsOf (es ++ [Ev.commit tok t τ]) = commitsOf es ++ [t] := by
  rw [commitsOf_append]; simp [commitsOf]

theorem nCommits_snoc_read (es : List Ev) (tok : Tok) (τ : Clk) :
    nCommits (es ++ [Ev.read tok τ]) = nCommits es := by
  unfold nCommits; rw [commitsOf_snoc_read]

theorem nCommits_snoc_commit (es : List Ev) (tok : Tok) (t : TxnA) (τ : Clk) :
    nCommits (es ++ [Ev.commit tok t τ]) = nCommits es + 1 := by
  unfold nCommits; rw [commitsOf_snoc_commit, List.length_append]; rfl

theorem stOf_snoc_read (es : List Ev) (tok : Tok) (τ : Clk) (k : Nat) :
    stOf (es ++ [Ev.read tok τ]) k = stOf es k := by
  unfold stOf; rw [commitsOf_snoc_read]

theorem stEnd_snoc_read (es : List Ev) (tok : Tok) (τ : Clk) :
    stEnd (es ++ [Ev.read tok τ]) = stEnd es := by
  unfold stEnd; rw [commitsOf_snoc_read]

theorem stOf_snoc_commit_le (es : List Ev) (tok : Tok) (t : TxnA) (τ : Clk) (k : Nat)
    (hk : k ≤ nCommits es) : stOf (es ++ [Ev.commit tok t τ]) k = stOf es k := by
  unfold stOf; rw [commitsOf_snoc_commit, List.take_append_of_le_length hk]

theorem stEnd_snoc_commit (es : List Ev) (tok : Tok) (t : TxnA) (τ : Clk) :
    stEnd (es ++ [Ev.commit tok t τ]) = (runTxnA (stEnd es) t).1 := by
  unfold stEnd stAfter; rw [commitsOf_snoc_commit, List.foldl_append]; rfl

/-- **A read appended** at a time no earlier than the log's, by a token that has not read. -/
theorem LogWf_snoc_read {evs : List Ev} {δ : Nat} (h : LogWf evs δ) (tok : Tok) (τ : Clk)
    (hfr : tok ∉ readToks evs) (hτ : ∀ e ∈ evs, clkLe (evClk e) τ) :
    LogWf (evs ++ [Ev.read tok τ]) δ where
  dur_le := by rw [nCommits_snoc_read]; exact h.dur_le
  commit_wc := fun tok' t τ' hm => by
    rcases List.mem_append.1 hm with hm | hm
    · exact h.commit_wc tok' t τ' hm
    · simp at hm
  vals := fun k hk => by
    rw [stOf_snoc_read]; rw [nCommits_snoc_read] at hk; exact h.vals k hk
  reads_nodup := by
    rw [readToks_append]; simp only [readToks]
    exact List.nodup_append.2 ⟨h.reads_nodup, (by simp),
      fun a ha b hb => by rw [List.mem_singleton.1 hb]; rintro rfl; exact hfr ha⟩
  commits_nodup := by
    rw [commitToks_append]; simpa [commitToks] using h.commits_nodup
  sorted := by
    rw [List.map_append]
    refine List.pairwise_append.2 ⟨h.sorted, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb; exact hτ e he

/-- **A commit appended** at a time no earlier than the log's, by a token that has not committed, of
a writable transaction that commits, whose state holds no empty value. -/
theorem LogWf_snoc_commit {evs : List Ev} {δ : Nat} (h : LogWf evs δ) (tok : Tok) (t : TxnA)
    (τ : Clk) (hfr : tok ∉ commitToks evs) (hτ : ∀ e ∈ evs, clkLe (evClk e) τ)
    (hwc : t.writable = true ∧ t.commit = true) (hv : valsNE (runTxnA (stEnd evs) t).1) :
    LogWf (evs ++ [Ev.commit tok t τ]) δ where
  dur_le := by rw [nCommits_snoc_commit]; have := h.dur_le; omega
  commit_wc := fun tok' t' τ' hm => by
    rcases List.mem_append.1 hm with hm | hm
    · exact h.commit_wc tok' t' τ' hm
    · simp only [List.mem_singleton, Ev.commit.injEq] at hm
      obtain ⟨-, rfl, -⟩ := hm; exact hwc
  vals := fun k hk => by
    rw [nCommits_snoc_commit] at hk
    by_cases hk' : k ≤ nCommits evs
    · rw [stOf_snoc_commit_le _ _ _ _ _ hk']; exact h.vals k hk'
    · have : k = nCommits (evs ++ [Ev.commit tok t τ]) := by rw [nCommits_snoc_commit]; omega
      rw [this, stOf_nCommits, stEnd_snoc_commit]; exact hv
  reads_nodup := by
    rw [readToks_append]; simpa [readToks] using h.reads_nodup
  commits_nodup := by
    rw [commitToks_append]; simp only [commitToks]
    exact List.nodup_append.2 ⟨h.commits_nodup, (by simp),
      fun a ha b hb => by rw [List.mem_singleton.1 hb]; rintro rfl; exact hfr ha⟩
  sorted := by
    rw [List.map_append]
    refine List.pairwise_append.2 ⟨h.sorted, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb; exact hτ e he

end pure

/-! ## The ghost state's lemmas -/

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [eg : EtcdapiGS]

instance evOk_persistent (e : Ev) : Persistent (evOk (GF := GF) e) := by
  unfold evOk; cases e <;> infer_instance
instance evOk_timeless (e : Ev) : Timeless (evOk (GF := GF) e) := by
  cases e <;> dsimp only [evOk, evTok, evClk, clkLb, tokCall, issuedIn, roundIs, askedCommit] <;>
    infer_instance
instance evSpent_timeless (e : Ev) : Timeless (evSpent (GF := GF) e) := by
  unfold evSpent lpC lpR; cases e <;> infer_instance
instance logInv_timeless : Timeless (logInv (GF := GF)) := by
  unfold logInv
  have h1 : ∀ evs : List Ev, Timeless (iprop([∗list] e ∈ evs, evOk (GF := GF) e)) :=
    fun _ => BigSepL.bigSepL_timeless (fun _ => inferInstance)
  have h2 : ∀ evs : List Ev, Timeless (iprop([∗list] e ∈ evs, evSpent (GF := GF) e)) :=
    fun _ => BigSepL.bigSepL_timeless (fun _ => inferInstance)
  infer_instance
instance clkInv_timeless : Timeless (clkInv (GF := GF)) := by
  unfold clkInv; infer_instance

/-- Every recorded time is a reading of the clock. -/
theorem evOks_clk (L : List Clk) : ∀ evs : List Ev,
    monoListAuthOwn (GF := GF) eg.clk 1 L ∗ ([∗list] e ∈ evs, evOk e) ⊢
      monoListAuthOwn eg.clk 1 L ∗ ([∗list] e ∈ evs, evOk e) ∗ ⌜∀ e ∈ evs, evClk e ∈ L⌝
  | [] => by
    iintro ⟨Ha, Hl⟩; iframe Ha Hl; ipureintro; intro e he; cases he
  | e :: evs => by
    iintro ⟨Ha, Hl⟩
    icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨#He, Hl⟩
    icases evOks_clk L evs $$ [Ha Hl] with ⟨Ha, Hl, %hl⟩
    · iframe Ha Hl
    ihave #He' := He
    unfold evOk clkLb
    icases He' with ⟨⟨%L', Hlb, %hm⟩, -⟩
    icases mono_list_auth_lb_valid eg.clk 1 L L' $$ Ha Hlb with %hv
    iframe Ha
    isplitl
    · iapply BigSepL.bigSepL_cons.2; iframe He Hl
    ipureintro
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · obtain ⟨t, rfl⟩ := hv.2; exact List.mem_append_left _ hm
    · exact hl e' he'

/-- A reading is in the clock's readings. -/
theorem clkLb_mem (L : List Clk) (τ : Clk) :
    monoListAuthOwn (GF := GF) eg.clk 1 L ∗ clkLb τ ⊢ monoListAuthOwn eg.clk 1 L ∗ ⌜τ ∈ L⌝ := by
  unfold clkLb
  iintro ⟨Ha, %L', Hlb, %hm⟩
  icases mono_list_auth_lb_valid eg.clk 1 L L' $$ Ha Hlb with %hv
  iframe Ha
  ipureintro
  obtain ⟨t, rfl⟩ := hv.2; exact List.mem_append_left _ hm

/-- A token whose `lpR` is held has not read. -/
theorem lpR_fresh (tok : Tok) : ∀ evs : List Ev,
    lpR (GF := GF) tok ∗ ([∗list] e ∈ evs, evSpent e) ⊢
      lpR tok ∗ ([∗list] e ∈ evs, evSpent e) ∗ ⌜tok ∉ readToks evs⌝
  | [] => by
    iintro ⟨Ht, Hl⟩; iframe Ht Hl; ipureintro; simp [readToks]
  | e :: evs => by
    iintro ⟨Ht, Hl⟩
    icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨He, Hl⟩
    icases lpR_fresh tok evs $$ [Ht Hl] with ⟨Ht, Hl, %hl⟩
    · iframe Ht Hl
    cases e with
    | commit tok' t τ =>
      iframe Ht
      isplitl
      · iapply BigSepL.bigSepL_cons.2; iframe He Hl
      ipureintro; simpa [readToks] using hl
    | read tok' τ =>
      by_cases htok : tok' = tok
      · subst htok
        unfold evSpent lpR
        iexfalso
        iapply token_exclusive $$ Ht He
      · iframe Ht
        isplitl
        · iapply BigSepL.bigSepL_cons.2; iframe He Hl
        ipureintro
        simp only [readToks, List.mem_cons, not_or]
        exact ⟨fun h => htok h.symm, hl⟩

/-- A token whose `lpC` is held has not committed. -/
theorem lpC_fresh (tok : Tok) : ∀ evs : List Ev,
    lpC (GF := GF) tok ∗ ([∗list] e ∈ evs, evSpent e) ⊢
      lpC tok ∗ ([∗list] e ∈ evs, evSpent e) ∗ ⌜tok ∉ commitToks evs⌝
  | [] => by
    iintro ⟨Ht, Hl⟩; iframe Ht Hl; ipureintro; simp [commitToks]
  | e :: evs => by
    iintro ⟨Ht, Hl⟩
    icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨He, Hl⟩
    icases lpC_fresh tok evs $$ [Ht Hl] with ⟨Ht, Hl, %hl⟩
    · iframe Ht Hl
    cases e with
    | read tok' τ =>
      iframe Ht
      isplitl
      · iapply BigSepL.bigSepL_cons.2; iframe He Hl
      ipureintro; simpa [commitToks] using hl
    | commit tok' t τ =>
      by_cases htok : tok' = tok
      · subst htok
        unfold evSpent lpC
        iexfalso
        iapply token_exclusive $$ Ht He
      · iframe Ht
        isplitl
        · iapply BigSepL.bigSepL_cons.2; iframe He Hl
        ipureintro
        simp only [commitToks, List.mem_cons, not_or]
        exact ⟨fun h => htok h.symm, hl⟩

/-- Generation `g`'s lower bound is a prefix of the log of the current generation `g`. -/
theorem evLbG_prefix (g : Nat) (gs : List GName) (γE : GName) (evs es : List Ev)
    (hg : gs[g]? = some γE) :
    monoListAuthOwn (GF := GF) eg.gens 1 gs ∗ monoListAuthOwn γE 1 evs ∗ evLbG g es ⊢
      monoListAuthOwn eg.gens 1 gs ∗ monoListAuthOwn γE 1 evs ∗ ⌜es <+: evs⌝ := by
  unfold evLbG
  iintro ⟨Hgs, Hev, %γE', #Hidx, #Hlb⟩
  icases mono_list_auth_idx_lookup eg.gens 1 gs g γE' $$ Hgs Hidx with %h
  rw [hg] at h
  cases h
  icases mono_list_auth_lb_valid γE 1 evs es $$ Hev Hlb with %hv
  iframe Hgs Hev
  ipureintro; exact hv.2

end ghost

/-! ## The laws -/

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [eg : EtcdapiGS]

theorem srvN_sub_top : (↑srvN : CoPset) ⊆ ⊤ := by solve_ndisj
theorem logN_sub_srv : (↑logN : CoPset) ⊆ ⊤ \ ↑srvN := by
  unfold logN srvN; solve_ndisj
theorem clkN_sub_srv_log : (↑clkN : CoPset) ⊆ (⊤ \ ↑srvN) \ ↑logN := by
  unfold clkN logN srvN; solve_ndisj

/-- **The raise's record step** (`srvRaise`): with the event's version synced, the live phase's
record moves to `jx'` with `max δ k ≤ jx'`. -/
theorem srvRec_raise (j : Fs.Ino) (c : DbCfg) (evs : List Ev) (δ k ν : Nat)
    (hk : k ≤ nCommits evs) (hν : ν + c.n0 = c.ν0 + k) :
    srvRec (GF := GF) j c evs δ ∗
      bbolt.boltStateV c.γ (1 : Qp).half (stEnd evs) (c.ν0 + (nCommits evs - c.n0)) ∗
      bbolt.boltSynced c.γ ν ⊢
    srvRec j c evs (max δ k) ∗
      bbolt.boltStateV c.γ (1 : Qp).half (stEnd evs) (c.ν0 + (nCommits evs - c.n0)) := by
  unfold srvRec
  iintro ⟨⟨%hc, ⟨%jx, Hrec, %hjx⟩, #Hino, #Hsy, Hcl⟩, Hs, #Hsyn⟩
  have hc' : c.n0 ≤ max δ k ∧ c.γ.ns = dbN := ⟨by have := hc.1; omega, hc.2⟩
  by_cases hkn : k = nCommits evs
  · have hνe : ν = c.ν0 + (nCommits evs - c.n0) := by have := hc.1; omega
    subst hνe
    icases bbolt.boltCrashRec_synced c.γ c.i (stOf evs jx) (stEnd evs) (1 : Qp).half _
      $$ [Hrec Hs Hsyn] with ⟨Hrec, Hs⟩
    · iframe Hrec Hs Hsyn
    iframe Hs Hino Hsy Hcl
    isplitr
    · ipureintro; exact hc'
    iexists nCommits evs
    rw [stOf_nCommits]
    iframe Hrec
    ipureintro; omega
  · iframe Hs Hino Hsy Hcl
    isplitr
    · ipureintro; exact hc'
    iexists jx
    iframe Hrec
    ipureintro; omega

theorem srvRaise_law_holds : srvRaise.law (GF := GF) := by
  intro g sn c q es ν hν
  unfold srvCtx srvInv
  iintro ⟨#Hsrv, #Hlog, Hcell, #Hlb, #Hsyn⟩ Hnc
  ihave Hacc := inv_nc_acc (P := srvLive g sn) (Q := srvDead sn) srvN_sub_top $$ Hsrv
  imod Hacc $$ Hnc with ⟨Hnc, Hl, Hclose⟩
  unfold srvLive srvCell
  imod later_exists_except0 $$ Hl with ⟨%evs, Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%δ, Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%cc, Hl⟩
  icases Hl with ⟨>Hg, >Hc, Hp⟩
  icombine Hcell Hc gives %hcc
  obtain ⟨-, hcc⟩ := hcc
  subst hcc
  unfold logCtx
  imod inv_acc logN_sub_srv $$ Hlog with ⟨>Hli, Hlclose⟩
  unfold logInv
  icases Hli with ⟨%g', %gs, %γE, %evs', %δ', Hgs, %hgs, Hev, Hdur, Hg', %hwf, Hoks, Hsp⟩
  icombine Hg Hg' gives %hgg
  obtain ⟨-, hgg⟩ := hgg
  simp only [Prod.mk.injEq] at hgg
  obtain ⟨rfl, rfl, rfl⟩ := hgg
  icases evLbG_prefix g gs γE evs es hgs.2 $$ [Hgs Hev Hlb] with ⟨Hgs, Hev, %hpre⟩
  · iframe Hgs Hev Hlb
  have hk : nCommits es ≤ nCommits evs := nCommits_le_of_prefix hpre
  -- the new durable count
  have hδ : δ ≤ max δ (nCommits es) := Nat.le_max_left _ _
  have hδn : max δ (nCommits es) ≤ nCommits evs := Nat.max_le.2 ⟨hwf.dur_le, hk⟩
  imod ghostVar_update_halves ((g, evs, max δ (nCommits es)) : Nat × List Ev × Nat) eg.gen _ _
    $$ Hg Hg' with ⟨Hg, Hg'⟩
  imod monoListAuthOwn_update (durPre evs (max δ (nCommits es))) (durPre_mono evs hδ) $$ Hdur
    with ⟨Hdur, #Hdlb⟩
  ihave #Hes : evDur (GF := GF) es $$ [Hdlb]
  · unfold evDur
    iapply monoListLbOwn_le es (prefix_durPre hpre (Nat.le_max_right _ _)) $$ Hdlb
  imod Hlclose $$ [Hgs Hev Hdur Hg' Hoks Hsp] with -
  · inext
    iexists g, gs, γE, evs, max δ (nCommits es)
    iframe Hgs Hev Hdur Hg' Hoks Hsp
    ipureintro; exact ⟨hgs, hwf.raise _ hδn⟩
  imod Hclose $$ [Hg Hc Hp] with -
  · inext
    iexists evs, max δ (nCommits es), SrvCell.live c
    iframe Hg Hc
    unfold srvPhase
    icases Hp with ⟨Hrec, Hs⟩
    iapply srvRec_raise sn.dir c evs δ (nCommits es) ν hk hν $$ [Hrec Hs Hsyn]
    iframe Hrec Hs Hsyn
  imodintro
  iframe Hnc Hcell Hes


/-- A fact read off resources, keeping them. -/
theorem keep_pure {P : IProp GF} {φ : Prop} (h : P ⊢ ⌜φ⌝) : P ⊢ P ∗ ⌜φ⌝ :=
  (and_intro .rfl h).trans persistent_and_sep_mp

/-- All of the committed data is its two halves. -/
theorem boltStateV_halves (γ : bbolt.BoltName) (X : Data) (μ : Nat) :
    bbolt.boltStateV (GF := GF) γ 1 X μ ⊣⊢
      bbolt.boltStateV γ (1 : Qp).half X μ ∗ bbolt.boltStateV γ (1 : Qp).half X μ := by
  conv => lhs; rw [← Qp.half_add_half 1]
  exact (bbolt.boltStateV_fractional γ X μ).fractional _ _

theorem srvN_sub_db : (↑srvN : CoPset) ⊆ ⊤ \ ↑dbN := by
  unfold srvN dbN etcdapiN; solve_ndisj
theorem logN_sub_db : (↑logN : CoPset) ⊆ (⊤ \ ↑dbN) \ ↑srvN := by
  unfold logN srvN dbN etcdapiN; solve_ndisj
theorem clkN_sub_db : (↑clkN : CoPset) ⊆ ((⊤ \ ↑dbN) \ ↑srvN) \ ↑logN := by
  unfold clkN logN srvN dbN etcdapiN; solve_ndisj

/-- **The commit LP** (`srvCommit.law`) given the database's namespace, `c.γ.ns = dbN` (what `Open` returns,
`γ.ns = N`): the update's outer mask `⊤ \ ↑c.γ.ns` must hold the server's, the log's and the clock's invariants,
and `c.γ.ns` is known only inside `srvCtx` otherwise. -/
theorem srvCommit_holds_ns (g : Nat) (sn : SrvNames) (c : DbCfg) (q : Qp) (tok : Tok) (t : TxnA)
    (Db S : Data) (hns : c.γ.ns = dbN) (hwc : t.writable = true ∧ t.commit = true)
    (hS : S = (runTxnA Db t).1) (hv : valsNE S) :
    srvCtx (GF := GF) g sn ∗ logCtx ∗ clkCtx ∗ srvCell sn q (.live c) ∗ lpC tok ∗ askedCommit tok t ⊢
      commitAUOf c.γ Db S (commitPost sn g c q tok t Db) := by
  unfold commitAUOf srvCtx srvInv
  dsimp only [bbolt.ncAUd]
  iintro ⟨#Hsrv, #Hlog, #Hclk, Hcell, Hlp, #Hask⟩ Hnc
  iauintro
  unfold atomic_acc
  rw [hns]
  ihave Hacc := inv_nc_acc (P := srvLive g sn) (Q := srvDead sn) srvN_sub_db $$ Hsrv
  imod Hacc $$ Hnc with ⟨Hnc, Hl, Hclose⟩
  unfold srvLive srvCell
  imod later_exists_except0 $$ Hl with ⟨%evs, Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%δ, Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%cc, Hl⟩
  icases Hl with ⟨>Hg, >Hc, Hp⟩
  icombine Hcell Hc gives %hcc
  obtain ⟨-, hcc⟩ := hcc
  subst hcc
  unfold srvPhase srvRec
  icases Hp with ⟨Hr, >Hs⟩
  icases Hr with ⟨>%hc, Hx, #Hino, #Hsy, Hcl⟩
  imod later_exists_except0 $$ Hx with ⟨%jx, Hx⟩
  icases Hx with ⟨Hrec, >%hjx⟩
  ihave Hrec := later_mono (bbolt.boltCrashRec_take c.γ c.i (stOf evs jx) (stEnd evs)) $$ Hrec
  icases Hrec with ⟨%ν, Hh, Hhole⟩
  icases Hh with >Hh
  ihave %hag := bbolt.boltStateV_agree c.γ _ _ _ _ _ ν $$ [Hs Hh]
  · iframe Hs Hh
  obtain ⟨-, hνe⟩ := hag
  subst hνe
  ihave Hw := (boltStateV_halves c.γ (stEnd evs) _).2 $$ [Hs Hh]
  · iframe Hs Hh
  -- the log and the clock
  unfold logCtx clkCtx
  imod inv_acc logN_sub_db $$ Hlog with ⟨>Hli, Hlclose⟩
  imod inv_acc clkN_sub_db $$ Hclk with ⟨>Hci, Hcclose⟩
  unfold logInv
  icases Hli with ⟨%g', %gs, %γE, %evs', %δ', Hgs, %hgs, Hev, Hdur, Hg', %hwf, Hoks, Hsp⟩
  icombine Hg Hg' gives %hgg
  obtain ⟨-, hgg⟩ := hgg
  simp only [Prod.mk.injEq] at hgg
  obtain ⟨rfl, rfl, rfl⟩ := hgg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists stEnd evs, c.ν0 + (nCommits evs - c.n0)
  iframe Hw
  isplit
  · -- abort: the halves back, the record whole again
    iintro Hw
    imod Hmc with -
    icases (boltStateV_halves c.γ (stEnd evs) _).1 $$ Hw with ⟨Hs, Hh⟩
    imod Hcclose $$ [Hci] with -
    · inext; iexact Hci
    imod Hlclose $$ [Hgs Hev Hdur Hg' Hoks Hsp] with -
    · inext
      iexists g, gs, γE, evs, δ
      iframe Hgs Hev Hdur Hg' Hoks Hsp
      ipureintro; exact ⟨hgs, hwf⟩
    imod Hclose $$ [Hg Hc Hs Hh Hhole Hcl] with -
    · inext
      iexists evs, δ, SrvCell.live c
      iframe Hg Hc
      dsimp only
      iframe Hs Hino Hsy Hcl
      isplitr
      · ipureintro; exact hc
      iexists jx
      isplitl
      · iapply bbolt.boltCrashRec_putSame c.γ c.i (stOf evs jx) (stEnd evs) _
        iframe Hhole Hh
      ipureintro; exact hjx
    imodintro
    iframe Hnc Hcell Hlp
  · -- commit: the record stepped to `(D_n, S)`, the commit appended
    iintro ⟨%hD, #Hsyn, Hw⟩
    imod Hmc with -
    icases (boltStateV_halves c.γ S _).1 $$ Hw with ⟨Hs, Hh⟩
    -- the clock's current reading
    unfold clkInv
    icases Hci with ⟨%L, %cur, HL, Hcur, %hL⟩
    ihave #HLlb := monoListLbOwn_get eg.clk 1 L $$ HL
    have hcurL : cur ∈ L := List.mem_of_getLast? hL.1
    icases evOks_clk L evs $$ [HL Hoks] with ⟨HL, Hoks, %hτ⟩
    · iframe HL Hoks
    unfold askedCommit
    icases Hask with ⟨#Hai, %τ0, #Hcall⟩
    ihave #Hcall' := Hcall
    iunfold tokCall at Hcall'
    icases Hcall' with ⟨-, #Hlb0, -⟩
    icases clkLb_mem L τ0 $$ [HL Hlb0] with ⟨HL, %hτ0⟩
    · iframe HL Hlb0
    icases lpC_fresh tok evs $$ [Hlp Hsp] with ⟨Hlp, Hsp, %hfr⟩
    · iframe Hlp Hsp
    have hDb : Db = stEnd evs := hD.symm
    subst hDb
    have hwf' := LogWf_snoc_commit hwf tok t cur hfr
      (fun e he => clk_le_last hL.1 hL.2 (hτ e he)) hwc (hS ▸ hv)
    -- the log's updates
    imod monoListAuthOwn_update_app [Ev.commit tok t cur] $$ Hev with ⟨Hev, #Hevlb⟩
    imod monoListAuthOwn_update (durPre (evs ++ [Ev.commit tok t cur]) δ)
      (durPre_prefix_mono (List.prefix_append _ _) δ) $$ Hdur with ⟨Hdur, -⟩
    imod ghostVar_update_halves ((g, evs ++ [Ev.commit tok t cur], δ) : Nat × List Ev × Nat) eg.gen _ _
      $$ Hg Hg' with ⟨Hg, Hg'⟩
    ihave #Hgslb := monoListLbOwn_get eg.gens 1 gs $$ Hgs
    ihave #Hgi := monoListIdxOwn_get (γ := eg.gens) g γE hgs.2 $$ Hgslb
    imod Hcclose $$ [HL Hcur] with -
    · inext
      iexists L, cur
      iframe HL Hcur
      ipureintro; exact hL
    imod Hlclose $$ [Hgs Hev Hdur Hg' Hoks Hsp Hlp] with -
    · inext
      iexists g, gs, γE, evs ++ [Ev.commit tok t cur], δ
      iframe Hgs Hev Hdur Hg'
      isplitr
      · ipureintro; exact hgs
      isplitr
      · ipureintro; exact hwf'
      isplitl [Hoks]
      · iapply BigSepL.bigSepL_snoc.2
        iframe Hoks
        unfold evOk clkLb askedCommit
        dsimp only [evClk, evTok]
        isplitr
        · iexists L; iframe HLlb; ipureintro; exact hcurL
        isplitr
        · iexists τ0; iframe Hcall
          ipureintro; exact clk_le_last hL.1 hL.2 hτ0
        iframe Hai
        iexists τ0; iframe Hcall
      · iapply BigSepL.bigSepL_snoc.2
        iframe Hsp
        unfold evSpent; iexact Hlp
    have hn0 : c.n0 ≤ nCommits evs := Nat.le_trans hc.1 hwf.dur_le
    imod Hclose $$ [Hg Hc Hs Hh Hhole Hcl] with -
    · inext
      iexists evs ++ [Ev.commit tok t cur], δ, SrvCell.live c
      iframe Hg Hc
      dsimp only
      iframe Hino Hsy Hcl
      rw [stEnd_snoc_commit, ← hS, nCommits_snoc_commit,
        show c.ν0 + (nCommits evs + 1 - c.n0) = c.ν0 + (nCommits evs - c.n0) + 1 by omega]
      iframe Hs
      isplitr
      · ipureintro; exact hc
      iexists nCommits evs
      isplitl
      · rw [stOf_snoc_commit_le _ _ _ _ _ (Nat.le_refl _), stOf_nCommits]
        icases bbolt.boltCrashHole_synced c.γ c.i (stOf evs jx) (stEnd evs) _ $$ [Hhole Hsyn]
          with Hhole
        · iframe Hhole Hsyn
        ihave Hr := bbolt.boltCrashRec_putStep c.γ c.i (stEnd evs) (stEnd evs) S _ $$ [Hhole Hh]
        · iframe Hhole Hh
        rw [ite_self]
        iexact Hr
      ipureintro; omega
    imodintro
    iframe Hnc
    unfold commitPost srvCell
    iframe Hcell
    iexists evs, cur
    isplitr
    · unfold evLbG
      iexists γE
      iframe Hgi Hevlb
    isplitr
    · unfold clkLb; iexists L; iframe HLlb; ipureintro; exact hcurL
    ipureintro; exact ⟨rfl, by omega⟩


/-- **The read LP** (`srvRead.law`) given the database's namespace, `c.γ.ns = dbN` (as `srvCommit_holds_ns`:
the read update's outer mask `⊤ \ ↑c.γ.ns` must hold the server's, the log's and the clock's invariants). -/
theorem srvRead_holds_ns (g : Nat) (sn : SrvNames) (c : DbCfg) (q : Qp) (tok : Tok) (τc : Clk)
    (hns : c.γ.ns = dbN) :
    srvCtx (GF := GF) g sn ∗ logCtx ∗ clkCtx ∗ srvCell sn q (.live c) ∗ lpR tok ∗ tokCall tok τc ⊢
      readAUOf c.γ (readPost sn g c q tok) := by
  unfold readAUOf srvCtx srvInv
  dsimp only [bbolt.ncAUd]
  iintro ⟨#Hsrv, #Hlog, #Hclk, Hcell, Hlp, #Hcall⟩ Hnc
  iauintro
  unfold atomic_acc
  rw [hns]
  ihave Hacc := inv_nc_acc (P := srvLive g sn) (Q := srvDead sn) srvN_sub_db $$ Hsrv
  imod Hacc $$ Hnc with ⟨Hnc, Hl, Hclose⟩
  unfold srvLive srvCell
  imod later_exists_except0 $$ Hl with ⟨%evs, Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%δ, Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%cc, Hl⟩
  icases Hl with ⟨>Hg, >Hc, Hp⟩
  icombine Hcell Hc gives %hcc
  obtain ⟨-, hcc⟩ := hcc
  subst hcc
  unfold srvPhase srvRec
  icases Hp with ⟨Hr, >Hs⟩
  icases Hr with ⟨>%hc, Hx, #Hino, #Hsy, Hcl⟩
  imod later_exists_except0 $$ Hx with ⟨%jx, Hx⟩
  icases Hx with ⟨Hrec, >%hjx⟩
  unfold logCtx clkCtx
  imod inv_acc logN_sub_db $$ Hlog with ⟨>Hli, Hlclose⟩
  imod inv_acc clkN_sub_db $$ Hclk with ⟨>Hci, Hcclose⟩
  unfold logInv
  icases Hli with ⟨%g', %gs, %γE, %evs', %δ', Hgs, %hgs, Hev, Hdur, Hg', %hwf, Hoks, Hsp⟩
  icombine Hg Hg' gives %hgg
  obtain ⟨-, hgg⟩ := hgg
  simp only [Prod.mk.injEq] at hgg
  obtain ⟨rfl, rfl, rfl⟩ := hgg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists (1 : Qp).half, stEnd evs, c.ν0 + (nCommits evs - c.n0)
  iframe Hs
  isplit
  · -- abort: the half back
    iintro Hs
    imod Hmc with -
    imod Hcclose $$ [Hci] with -
    · inext; iexact Hci
    imod Hlclose $$ [Hgs Hev Hdur Hg' Hoks Hsp] with -
    · inext
      iexists g, gs, γE, evs, δ
      iframe Hgs Hev Hdur Hg' Hoks Hsp
      ipureintro; exact ⟨hgs, hwf⟩
    imod Hclose $$ [Hg Hc Hs Hrec Hcl] with -
    · inext
      iexists evs, δ, SrvCell.live c
      iframe Hg Hc
      dsimp only
      iframe Hs Hino Hsy Hcl
      isplitr
      · ipureintro; exact hc
      iexists jx
      iframe Hrec
      ipureintro; exact hjx
    imodintro
    iframe Hnc Hcell Hlp
  · -- commit: the half back, the read appended
    iintro Hs
    imod Hmc with -
    unfold clkInv
    icases Hci with ⟨%L, %cur, HL, Hcur, %hL⟩
    ihave #HLlb := monoListLbOwn_get eg.clk 1 L $$ HL
    have hcurL : cur ∈ L := List.mem_of_getLast? hL.1
    icases evOks_clk L evs $$ [HL Hoks] with ⟨HL, Hoks, %hτ⟩
    · iframe HL Hoks
    ihave #Hcall' := Hcall
    iunfold tokCall at Hcall'
    icases Hcall' with ⟨-, #Hlb0, -⟩
    icases clkLb_mem L τc $$ [HL Hlb0] with ⟨HL, %hτc⟩
    · iframe HL Hlb0
    icases lpR_fresh tok evs $$ [Hlp Hsp] with ⟨Hlp, Hsp, %hfr⟩
    · iframe Hlp Hsp
    have hwf' := LogWf_snoc_read hwf tok cur hfr (fun e he => clk_le_last hL.1 hL.2 (hτ e he))
    imod monoListAuthOwn_update_app [Ev.read tok cur] $$ Hev with ⟨Hev, #Hevlb⟩
    imod monoListAuthOwn_update (durPre (evs ++ [Ev.read tok cur]) δ)
      (durPre_prefix_mono (List.prefix_append _ _) δ) $$ Hdur with ⟨Hdur, -⟩
    imod ghostVar_update_halves ((g, evs ++ [Ev.read tok cur], δ) : Nat × List Ev × Nat) eg.gen _ _
      $$ Hg Hg' with ⟨Hg, Hg'⟩
    ihave #Hgslb := monoListLbOwn_get eg.gens 1 gs $$ Hgs
    ihave #Hgi := monoListIdxOwn_get (γ := eg.gens) g γE hgs.2 $$ Hgslb
    imod Hcclose $$ [HL Hcur] with -
    · inext
      iexists L, cur
      iframe HL Hcur
      ipureintro; exact hL
    imod Hlclose $$ [Hgs Hev Hdur Hg' Hoks Hsp Hlp] with -
    · inext
      iexists g, gs, γE, evs ++ [Ev.read tok cur], δ
      iframe Hgs Hev Hdur Hg'
      isplitr
      · ipureintro; exact hgs
      isplitr
      · ipureintro; exact hwf'
      isplitl [Hoks]
      · iapply BigSepL.bigSepL_snoc.2
        iframe Hoks
        unfold evOk clkLb
        dsimp only [evClk, evTok]
        isplitr
        · iexists L; iframe HLlb; ipureintro; exact hcurL
        isplitr
        · iexists τc; iframe Hcall
          ipureintro; exact clk_le_last hL.1 hL.2 hτc
        itrivial
      · iapply BigSepL.bigSepL_snoc.2
        iframe Hsp
        unfold evSpent; iexact Hlp
    have hn0 : c.n0 ≤ nCommits evs := Nat.le_trans hc.1 hwf.dur_le
    imod Hclose $$ [Hg Hc Hs Hrec Hcl] with -
    · inext
      iexists evs ++ [Ev.read tok cur], δ, SrvCell.live c
      iframe Hg Hc
      dsimp only
      rw [stEnd_snoc_read, nCommits_snoc_read]
      iframe Hs Hino Hsy Hcl
      isplitr
      · ipureintro; exact hc
      iexists jx
      rw [stOf_snoc_read]
      iframe Hrec
      ipureintro; exact hjx
    imodintro
    iframe Hnc
    unfold readPost srvCell
    iframe Hcell
    iexists evs, cur
    isplitr
    · unfold evLbG
      iexists γE
      iframe Hgi Hevlb
    isplitr
    · unfold clkLb; iexists L; iframe HLlb; ipureintro; exact hcurL
    ipureintro
    dsimp only
    exact ⟨rfl, by omega⟩


/-- **The writer's reset** (`srvReset.law`) given the database's `boltSyncs c.γ` and `boltIno c.γ c.i` from the
caller (the server's thread has both from `Open`'s post, `openGot` and `boltIno γ i`): `srvRec` holds them too, but
inside `srvCtx`, under a later, and bbolt exports no `Timeless` instance for them, while `boltCrashRec_new` must run
outside the later (it takes and gives back the caller's `boltTx`). -/
theorem srvReset_holds_ext (g : Nat) (sn : SrvNames) (c : DbCfg) (q : Qp) (tok : Tok) (τc : Clk) (tx : Loc)
    (D : Data) (hfs : Fs.FsNoErr) :
    srvCtx (GF := GF) g sn ∗ logCtx ∗ clkCtx ∗ srvCell sn q (.live c) ∗
      bbolt.boltTx tx c.γ 1 (bbolt.TxView.wr D) ∗ lpR tok ∗ tokCall tok τc ∗
      bbolt.boltSyncs c.γ ∗ bbolt.boltIno c.γ c.i ⊢
      |NC={⊤}=> srvCell sn q (.live c) ∗ bbolt.boltTx tx c.γ 1 (bbolt.TxView.wr D) ∗
        ∃ (es0 : List Ev) (τ : Clk), evDur (es0 ++ [Ev.read tok τ]) ∗ clkLb τ ∗ ⌜D = stEnd es0⌝ := by
  unfold srvCtx srvInv
  iintro ⟨#Hsrv, #Hlog, #Hclk, Hcell, Htx, Hlp, #Hcall, #HsyT, #HinoT⟩ Hnc
  ihave Hacc := inv_nc_acc (P := srvLive g sn) (Q := srvDead sn) srvN_sub_top $$ Hsrv
  imod Hacc $$ Hnc with ⟨Hnc, Hl, Hclose⟩
  unfold srvLive srvCell
  imod later_exists_except0 $$ Hl with ⟨%evs, Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%δ, Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%cc, Hl⟩
  icases Hl with ⟨>Hg, >Hc, Hp⟩
  icombine Hcell Hc gives %hcc
  obtain ⟨-, hcc⟩ := hcc
  subst hcc
  unfold srvPhase srvRec
  icases Hp with ⟨Hr, >Hs⟩
  icases Hr with ⟨>%hc, Hx, -, -, Hcl⟩
  imod later_exists_except0 $$ Hx with ⟨%jx, Hx⟩
  icases Hx with ⟨Hrec, >%hjx⟩
  -- the old record's half (at the live half's version) becomes the live half
  ihave Hrec := later_mono (bbolt.boltCrashRec_take c.γ c.i (stOf evs jx) (stEnd evs)) $$ Hrec
  icases Hrec with ⟨%ν, Hh, -⟩
  icases Hh with >Hh
  ihave %hag := bbolt.boltStateV_agree c.γ _ _ _ _ _ ν $$ [Hs Hh]
  · iframe Hs Hh
  obtain ⟨-, hνe⟩ := hag
  subst hνe
  -- the transaction began at `D_n`; the new record at `(D_n, D_n)`
  ihave Hst : bbolt.boltState c.γ (1 : Qp).half (stEnd evs) $$ [Hs]
  · iapply (bbolt.boltState_eq_V c.γ _ _).2; iexists _; iexact Hs
  icases keep_pure (bbolt.boltTx_base tx c.γ 1 (1 : Qp).half (bbolt.TxView.wr D) (stEnd evs))
    $$ [Htx Hst] with ⟨⟨Htx, Hst⟩, %hb⟩
  · iframe Htx Hst
  have hD : D = stEnd evs := hb rfl
  subst hD
  icases bbolt.boltCrashRec_new hfs c.γ c.i (stEnd evs) tx $$ [Hst Htx] with ⟨HrecN, Htx⟩
  · iframe Hst Htx HsyT HinoT
  -- the log: `δ := n`, the read appended
  unfold logCtx clkCtx
  imod inv_acc logN_sub_srv $$ Hlog with ⟨>Hli, Hlclose⟩
  imod inv_acc clkN_sub_srv_log $$ Hclk with ⟨>Hci, Hcclose⟩
  unfold logInv
  icases Hli with ⟨%g', %gs, %γE, %evs', %δ', Hgs, %hgs, Hev, Hdur, Hg', %hwf, Hoks, Hsp⟩
  icombine Hg Hg' gives %hgg
  obtain ⟨-, hgg⟩ := hgg
  simp only [Prod.mk.injEq] at hgg
  obtain ⟨rfl, rfl, rfl⟩ := hgg
  unfold clkInv
  icases Hci with ⟨%L, %cur, HL, Hcur, %hL⟩
  ihave #HLlb := monoListLbOwn_get eg.clk 1 L $$ HL
  have hcurL : cur ∈ L := List.mem_of_getLast? hL.1
  icases evOks_clk L evs $$ [HL Hoks] with ⟨HL, Hoks, %hτ⟩
  · iframe HL Hoks
  ihave #Hcall' := Hcall
  iunfold tokCall at Hcall'
  icases Hcall' with ⟨-, #Hlb0, -⟩
  icases clkLb_mem L τc $$ [HL Hlb0] with ⟨HL, %hτc⟩
  · iframe HL Hlb0
  icases lpR_fresh tok evs $$ [Hlp Hsp] with ⟨Hlp, Hsp, %hfr⟩
  · iframe Hlp Hsp
  have hwf' := LogWf_snoc_read (hwf.raise (nCommits evs) (Nat.le_refl _)) tok cur hfr
    (fun e he => clk_le_last hL.1 hL.2 (hτ e he))
  have hdur : durPre (evs ++ [Ev.read tok cur]) (nCommits evs) = evs ++ [Ev.read tok cur] :=
    durPre_of_le (by rw [nCommits_snoc_read]; exact Nat.le_refl _)
  have hdpre : durPre evs δ <+: durPre (evs ++ [Ev.read tok cur]) (nCommits evs) := by
    rw [hdur]
    exact (durPre_prefix evs δ).trans (List.prefix_append _ _)
  imod monoListAuthOwn_update_app [Ev.read tok cur] $$ Hev with ⟨Hev, -⟩
  imod monoListAuthOwn_update _ hdpre $$ Hdur with ⟨Hdur, #Hdlb⟩
  imod ghostVar_update_halves ((g, evs ++ [Ev.read tok cur], nCommits evs) : Nat × List Ev × Nat) eg.gen _ _
    $$ Hg Hg' with ⟨Hg, Hg'⟩
  imod Hcclose $$ [HL Hcur] with -
  · inext
    iexists L, cur
    iframe HL Hcur
    ipureintro; exact hL
  imod Hlclose $$ [Hgs Hev Hdur Hg' Hoks Hsp Hlp] with -
  · inext
    iexists g, gs, γE, evs ++ [Ev.read tok cur], nCommits evs
    iframe Hgs Hev Hdur Hg'
    isplitr
    · ipureintro; exact hgs
    isplitr
    · ipureintro; exact hwf'
    isplitl [Hoks]
    · iapply BigSepL.bigSepL_snoc.2
      iframe Hoks
      unfold evOk clkLb
      dsimp only [evClk, evTok]
      isplitr
      · iexists L; iframe HLlb; ipureintro; exact hcurL
      isplitr
      · iexists τc; iframe Hcall
        ipureintro; exact clk_le_last hL.1 hL.2 hτc
      itrivial
    · iapply BigSepL.bigSepL_snoc.2
      iframe Hsp
      unfold evSpent; iexact Hlp
  have hn0 : c.n0 ≤ nCommits evs := Nat.le_trans hc.1 hwf.dur_le
  imod Hclose $$ [Hg Hc Hh HrecN Hcl] with -
  · inext
    iexists evs ++ [Ev.read tok cur], nCommits evs, SrvCell.live c
    iframe Hg Hc
    dsimp only
    rw [stEnd_snoc_read, nCommits_snoc_read]
    iframe Hh HsyT HinoT Hcl
    isplitr
    · ipureintro; exact ⟨hn0, hc.2⟩
    iexists nCommits evs
    rw [stOf_snoc_read, stOf_nCommits]
    iframe HrecN
    ipureintro; omega
  imodintro
  iframe Hnc Hcell Htx
  iexists evs, cur
  isplitr
  · unfold evDur
    iapply monoListLbOwn_le (l := durPre (evs ++ [Ev.read tok cur]) (nCommits evs))
      (evs ++ [Ev.read tok cur]) (by rw [hdur]; exact List.prefix_refl _)
    iexact Hdlb
  isplitr
  · unfold clkLb; iexists L; iframe HLlb; ipureintro; exact hcurL
  ipureintro; rfl


/-- An entry not kept leaves what a crash leaves of a name as it was. -/
theorem srv_valAfter_skip (h : Fs.NamesH) (j : Fs.Ino) (K : Nat → Prop) (b : GoString) (x : Nat)
    (e : Fs.LogEntry) (c' : Fs.Ents) (hn : ¬ K x) :
    (h.log x e c').valAfter j K b = h.valAfter j K b := by
  classical
  unfold Fs.NamesH.valAfter Fs.NamesH.log
  simp [List.filter_append, hn]

/-- A kept last entry writing a name leaves the name as right after it. -/
theorem srv_valAfter_last (h : Fs.NamesH) (j : Fs.Ino) (K : Nat → Prop) (b : GoString) (x : Nat)
    (e : Fs.LogEntry) (c' : Fs.Ents) (hK : K x) (hw : e.op.Writes j b) :
    (h.log x e c').valAfter j K b = c' !! b := by
  classical
  unfold Fs.NamesH.valAfter Fs.NamesH.log
  simp [List.filter_append, hK, hw]

/-- A weaker crash promise. -/
theorem dbNameCrash_mono (j : Fs.Ino) (h : Fs.NamesH) (P P' : Option Fs.Node → Prop)
    (hP : ∀ v, P v → P' v) : dbNameCrash (GF := GF) j h P ⊢ dbNameCrash j h P' := by
  unfold dbNameCrash
  iintro ⟨%n, #Hlb, %hp⟩
  iexists n; iframe Hlb
  ipureintro; exact fun K hK => hP _ (hp K hK)

/-- **The crash promise after the create** of the file `i` at an absent `db`: every crash leaves `db` naming
the file, or nothing (and then the data was empty). -/
theorem dbNameCrash_create (j : Fs.Ino) (h : Fs.NamesH) (x s : Nat) (i : Fs.Ino) (D : Data)
    (hn : h.cur !! dbName = none) (hD : D = ∅) :
    dbNameCrash (GF := GF) j h (· = h.cur !! dbName) ⊢
      dbNameCrash j (h.log x (crEnt j dbName i s) (<[dbName := Fs.Node.file i]> h.cur))
        (fun v => v = some (Fs.Node.file i) ∨ (v = none ∧ D = ∅)) := by
  unfold dbNameCrash
  iintro ⟨%n, #Hlb, %hp⟩
  iexists n; iframe Hlb
  ipureintro
  intro K hK
  by_cases hKx : K x
  · left
    rw [srv_valAfter_last _ _ _ _ _ _ _ hKx (.inl (by simp [crEnt, Fs.MetaOp.slots]))]
    exact GMap.lookup_insert _ _ _
  · right
    rw [srv_valAfter_skip _ _ _ _ _ _ _ hKx]
    refine ⟨?_, hD⟩
    rw [hp K (fun xe hxe hlt => hK xe (by simp [Fs.NamesH.log, hxe]) hlt), hn]

/-- What `openFileC` knows at an absent name. -/
theorem openFileC_none (h : Fs.NamesH) (b : GoString) (D : Data) :
    bbolt.openFileC (GF := GF) h b D ⊢ ⌜h.cur !! b = none → D = ∅⌝ := by
  unfold bbolt.openFileC
  split
  · rename_i i hi; iintro -; ipureintro; intro hn; rw [hi] at hn; cases hn
  · iintro %hD; ipureintro; intro _; exact hD

theorem srvN_sub_open : (↑srvN : CoPset) ⊆ bbolt.boltAuMaskC dbN := by
  unfold bbolt.boltAuMaskC srvN dbN etcdapiN Fs.osN Fs.osShN; solve_ndisj

/-- **`Open`'s update at the boot** (`srvOpenAU.law`) given that a crash-left database file is timeless
(`fileHoldsMDurCI`: an `OsMeta`, bytes and receipts, all timeless, but `fileInitC` and `boltImageRcpt` are
`@[no_expose]` in bbolt and no instance is exported): the update's precondition, `openFileC h db D_n`, is in
`srvCtx`'s boot phase, under a later, and an atomic update must hand it over at once. -/
theorem srvOpenAU_holds_tl (hT : ∀ i D, Timeless (bbolt.fileHoldsMDurCI (GF := GF) i D)) :
    srvOpenAU.law (GF := GF) := by
  intro g sn evs h
  unfold srvCtx srvInv
  iintro ⟨#Hsrv, Hcell⟩ Hnc
  iauintro
  unfold atomic_acc
  ihave Hacc := inv_nc_acc (P := srvLive g sn) (Q := srvDead sn) srvN_sub_open $$ Hsrv
  imod Hacc $$ Hnc with ⟨Hnc, Hl, Hclose⟩
  unfold srvLive srvCell
  imod later_exists_except0 $$ Hl with ⟨%evs', Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%δ, Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%cc, Hl⟩
  icases Hl with ⟨>Hg, >Hc, Hp⟩
  icombine Hcell Hc gives %hcc
  obtain ⟨-, hcc⟩ := hcc
  subst hcc
  haveI : Timeless (bbolt.openFileC (GF := GF) h dbName (stEnd evs')) := by
    unfold bbolt.openFileC; split <;> infer_instance
  unfold srvPhase dbClaim
  icases Hp with ⟨>%hb, >Hcl, HnC, >Hf⟩
  obtain ⟨rfl, hδ⟩ := hb
  icases keep_pure (openFileC_none h dbName (stEnd evs')) $$ Hf with ⟨Hf, %hD0⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iframe Hcl Hf
  isplit
  · iintro ⟨Hcl, Hf⟩
    imod Hmc with -
    imod Hclose $$ [Hg Hc Hcl HnC Hf] with -
    · inext
      iexists evs', δ, SrvCell.boot evs' h
      iframe Hg Hc
      dsimp only
      iframe Hcl HnC Hf
      ipureintro; exact ⟨rfl, hδ⟩
    imodintro
    iframe Hcell Hnc
  · iintro %γ %oc %i ⟨%hγ, Hrec, Hout⟩
    imod Hmc with -
    imod ghostVar_update_halves (SrvCell.opening γ i) sn.cell _ _ $$ Hcell Hc with ⟨Hcell, Hc⟩
    obtain ⟨hns, hci⟩ := hγ
    rcases oc with _ | ⟨x, s, i'⟩
    · dsimp only [crOut, crIno] at hci ⊢
      imod Hclose $$ [Hg Hc Hrec Hout HnC] with -
      · inext
        iexists evs', δ, SrvCell.opening γ i
        iframe Hg Hc
        dsimp only
        iframe Hrec
        isplitr
        · ipureintro; exact ⟨hδ, hns⟩
        iexists h
        iframe Hout
        isplitr
        · ipureintro; exact hci
        iapply dbNameCrash_mono sn.dir h _ _ (fun v hv => .inl (hv.trans hci)) $$ HnC
      imodintro
      iframe Hcell Hnc
    · dsimp only [crOut, crIno] at hci ⊢
      subst hci
      icases Hout with ⟨%hcr, -, Hout⟩
      imod Hclose $$ [Hg Hc Hrec Hout HnC] with -
      · inext
        iexists evs', δ, SrvCell.opening γ i
        iframe Hg Hc
        dsimp only
        iframe Hrec
        isplitr
        · ipureintro; exact ⟨hδ, hns⟩
        iexists h.log x (crEnt sn.dir dbName i s) (<[dbName := Fs.Node.file i]> h.cur)
        iframe Hout
        isplitr
        · ipureintro; exact GMap.lookup_insert _ _ _
        iapply dbNameCrash_create sn.dir h x s i (stEnd evs') hcr.1 (hD0 hcr.1) $$ HnC
      imodintro
      iframe Hcell Hnc


theorem srvCommit_law_holds : srvCommit.law (GF := GF) :=
  fun g sn c q tok t Db S hns hwc hS hv => srvCommit_holds_ns g sn c q tok t Db S hns hwc hS hv

theorem srvRead_law_holds : srvRead.law (GF := GF) :=
  fun g sn c q tok τc hns => srvRead_holds_ns g sn c q tok τc hns

theorem srvReset_law_holds : srvReset.law (GF := GF) :=
  fun g sn c q tok τc tx D hfs => srvReset_holds_ext g sn c q tok τc tx D hfs

end laws

end bbolt_etcdapi
end EtcdGrove
end Perennial
