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
      monoListAuthOwn eg.clk 1 L ∗ ⌜∀ e ∈ evs, evClk e ∈ L⌝
  | [] => by
    iintro ⟨Ha, -⟩; iframe Ha; ipureintro; intro e he; cases he
  | e :: evs => by
    iintro ⟨Ha, Hl⟩
    icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨He, Hl⟩
    icases evOks_clk L evs $$ [Ha Hl] with ⟨Ha, %hl⟩
    · iframe Ha Hl
    unfold evOk clkLb
    icases He with ⟨⟨%L', Hlb, %hm⟩, -⟩
    icases mono_list_auth_lb_valid eg.clk 1 L L' $$ Ha Hlb with %hv
    iframe Ha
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

end laws

end bbolt_etcdapi
end EtcdGrove
end Perennial
