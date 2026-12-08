/-
Lean-first (no Rocq counterpart).

# etcdapi: the server's laws, proved (2026-12-06, W3a of `notes/bbolt-etcdapi-proof.md`, §B)

A defs module (no linked result is needed): the proofs `<law>_law_holds` of the laws stated in
`SrvInv.lean` (`srvRaise`, `srvVals`, `srvReset`, `srvCommit`, `srvRead`, `srvOpenAU`, `srvCrash`), which the server's proofs
take as `=<law>_law_holds` callees (CLAUDE.md, "Import tiers"), and the log's lemmas they rest on: an
event appended at the clock's current reading (`LogWf_snoc_read`, `LogWf_snoc_commit`), the clock's
readings bounding every recorded time (`evOks_clk`), a spent token's freshness (`lpR_fresh`,
`lpC_fresh`).

The crash (`srvCrash_law_holds`, 2026-12-06, H12; H24: over bbolt's exported crash law for a crash-left
database file, `bbolt.fileHoldsMDurCI_crash`, and with `srvOpenAU_law_holds` over its exported
`fileHoldsMDurCI_timeless`, and `srvReset.law` without its interim premise, over `boltSyncs_timeless` and
`boltIno_timeless`). Its pieces: the log's truncation (`logCtx_crash`), the name `db`
across a crash (`dbName_crash`), each phase's crash (`srvPhase_crash`), the new tree's claims
(`srv_osNames_split_only`).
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

/-- Every reading is at most the last one (`clk_le_last`, `Ghost.lean`, as `clkLe`). -/
theorem clkLe_last {L : List Clk} {cur τ : Clk} (hl : L.getLast? = some cur)
    (hs : L.Pairwise clkLt) (hm : τ ∈ L) : clkLe τ cur := by
  rcases clk_le_last hl hs hm with h | h
  · rw [h]; exact clkLe_refl _
  · exact clkLt_le h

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
  fits := fun k hk => by
    rw [stOf_snoc_read]; rw [nCommits_snoc_read] at hk; exact h.fits k hk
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
    (hwc : t.writable = true ∧ t.commit = true) (hv : valsNE (runTxnA (stEnd evs) t).1)
    (hf : dataFits (runTxnA (stEnd evs) t).1) :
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
  fits := fun k hk => by
    rw [nCommits_snoc_commit] at hk
    by_cases hk' : k ≤ nCommits evs
    · rw [stOf_snoc_commit_le _ _ _ _ _ hk']; exact h.fits k hk'
    · have : k = nCommits (evs ++ [Ev.commit tok t τ]) := by rw [nCommits_snoc_commit]; omega
      rw [this, stOf_nCommits, stEnd_snoc_commit]; exact hf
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
  have hc' : c.n0 ≤ max δ k ∧ c.γ.ns = dbN ∧ c.γ.lvl = 1 := ⟨by have := hc.1; omega, hc.2⟩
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
    icases Hp with ⟨Hrec, Hs, Hxc⟩
    dsimp only
    iframe Hxc
    iapply srvRec_raise sn.dir c evs δ (nCommits es) ν hk hν $$ [Hrec Hs Hsyn]
    iframe Hrec Hs Hsyn
  imodintro
  iframe Hnc Hcell Hes


/-- A prefix's end state is the whole log's state after the prefix's commits. -/
theorem stEnd_prefix {es evs : List Ev} (h : es <+: evs) : stEnd es = stOf evs (nCommits es) := by
  obtain ⟨t, rfl⟩ := h
  unfold stEnd stOf nCommits
  rw [commitsOf_append, List.take_left]

/-- **A writing session's share of the writer right** (R4-A): the `live c` phase keeps a share of bbolt's writer right
of `c.γ` (`srvPhase`); a holder of a fraction of the cell at `live c` takes half of it, for its `Begin(true)`. -/
theorem srvWrShare (g : Nat) (sn : SrvNames) (c : DbCfg) (q : Qp) :
    srvCtx (GF := GF) g sn ∗ srvCell sn q (.live c) ⊢
      |NC={⊤}=> srvCell sn q (.live c) ∗ ∃ q' : Qp, bbolt.boltWr c.γ q' false := by
  unfold srvCtx srvInv
  iintro ⟨#Hsrv, Hcell⟩ Hnc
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
  unfold srvPhase
  icases Hp with ⟨Hrec, Hs, Hxc, Hw⟩
  imod later_exists_except0 $$ Hw with ⟨%qw, >Hw⟩
  rw [← Qp.half_add_half qw]
  icases bbolt.boltWr_split c.γ qw.half qw.half false $$ Hw with ⟨Hw, Hw'⟩
  imod Hclose $$ [Hg Hc Hrec Hs Hxc Hw] with -
  · inext
    iexists evs, δ, SrvCell.live c
    iframe Hg Hc
    dsimp only
    iframe Hrec Hs Hxc
    iexists qw.half
    iexact Hw
  imodintro
  iframe Hnc Hcell
  iexists qw.half
  iexact Hw'

theorem srvVals_law_holds : srvVals.law (GF := GF) := by
  intro g sn c q es
  unfold srvCtx srvInv
  iintro ⟨#Hsrv, #Hlog, Hcell, #Hlb⟩ Hnc
  ihave Hacc := inv_nc_acc (P := srvLive g sn) (Q := srvDead sn) srvN_sub_top $$ Hsrv
  imod Hacc $$ Hnc with ⟨Hnc, Hl, Hclose⟩
  unfold srvLive
  imod later_exists_except0 $$ Hl with ⟨%evs, Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%δ, Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%cc, Hl⟩
  icases Hl with ⟨>Hg, Hc, Hp⟩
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
  have hv : valsNE (stEnd es) := by
    rw [stEnd_prefix hpre]; exact hwf.vals _ (nCommits_le_of_prefix hpre)
  imod Hlclose $$ [Hgs Hev Hdur Hg' Hoks Hsp] with -
  · inext
    iexists g, gs, γE, evs, δ
    iframe Hgs Hev Hdur Hg' Hoks Hsp
    ipureintro; exact ⟨hgs, hwf⟩
  imod Hclose $$ [Hg Hc Hp] with -
  · inext
    iexists evs, δ, cc
    iframe Hg Hc Hp
  imodintro
  iframe Hnc Hcell
  ipureintro; exact hv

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
  icases Hp with ⟨Hr, >Hs, Hxc⟩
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
    imod Hclose $$ [Hg Hc Hs Hh Hhole Hcl Hxc] with -
    · inext
      iexists evs, δ, SrvCell.live c
      iframe Hg Hc
      dsimp only
      iframe Hs Hino Hsy Hcl Hxc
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
    icases Hask with ⟨#Hai, %hkf, %τ0, #Hcall⟩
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
      (fun e he => clkLe_last hL.1 hL.2 (hτ e he)) hwc (hS ▸ hv)
      (hkf _ (by rw [← stOf_nCommits]; exact hwf.fits _ (Nat.le_refl _)))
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
          ipureintro; exact clkLe_last hL.1 hL.2 hτ0
        iframe Hai
        isplitr
        · ipureintro; exact hkf
        iexists τ0; iframe Hcall
      · iapply BigSepL.bigSepL_snoc.2
        iframe Hsp
        unfold evSpent; iexact Hlp
    have hn0 : c.n0 ≤ nCommits evs := Nat.le_trans hc.1 hwf.dur_le
    imod Hclose $$ [Hg Hc Hs Hh Hhole Hcl Hxc] with -
    · inext
      iexists evs ++ [Ev.commit tok t cur], δ, SrvCell.live c
      iframe Hg Hc
      dsimp only
      iframe Hino Hsy Hcl Hxc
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
  icases Hp with ⟨Hr, >Hs, Hxc⟩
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
    imod Hclose $$ [Hg Hc Hs Hrec Hcl Hxc] with -
    · inext
      iexists evs, δ, SrvCell.live c
      iframe Hg Hc
      dsimp only
      iframe Hs Hino Hsy Hcl Hxc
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
    have hwf' := LogWf_snoc_read hwf tok cur hfr (fun e he => clkLe_last hL.1 hL.2 (hτ e he))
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
          ipureintro; exact clkLe_last hL.1 hL.2 hτc
        itrivial
      · iapply BigSepL.bigSepL_snoc.2
        iframe Hsp
        unfold evSpent; iexact Hlp
    have hn0 : c.n0 ≤ nCommits evs := Nat.le_trans hc.1 hwf.dur_le
    imod Hclose $$ [Hg Hc Hs Hrec Hcl Hxc] with -
    · inext
      iexists evs ++ [Ev.read tok cur], δ, SrvCell.live c
      iframe Hg Hc
      dsimp only
      rw [stEnd_snoc_read, nCommits_snoc_read]
      iframe Hs Hino Hsy Hcl Hxc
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


/-- **The writer's reset** (`srvReset.law`): `srvRec`'s `boltSyncs c.γ` and `boltIno c.γ c.i`, under `srvCtx`'s
later, are taken at once (bbolt's `Timeless` instances), as `boltCrashRec_new` must run outside the later (it takes
and gives back the caller's `boltTx`). -/
theorem srvReset_holds (g : Nat) (sn : SrvNames) (c : DbCfg) (q : Qp) (tok : Tok) (τc : Clk) (tx : Loc)
    (D : Data) (hfs : Fs.FsNoErr) :
    srvCtx (GF := GF) g sn ∗ logCtx ∗ clkCtx ∗ srvCell sn q (.live c) ∗
      bbolt.boltTx tx c.γ 1 (bbolt.TxView.wr D) ∗ lpR tok ∗ tokCall tok τc ⊢
      |NC={⊤}=> srvCell sn q (.live c) ∗ bbolt.boltTx tx c.γ 1 (bbolt.TxView.wr D) ∗
        ∃ (es0 : List Ev) (τ : Clk), evDur (es0 ++ [Ev.read tok τ]) ∗ clkLb τ ∗ ⌜D = stEnd es0⌝ := by
  unfold srvCtx srvInv
  iintro ⟨#Hsrv, #Hlog, #Hclk, Hcell, Htx, Hlp, #Hcall⟩ Hnc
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
  icases Hp with ⟨Hr, >Hs, Hxc⟩
  icases Hr with ⟨>%hc, Hx, >#HinoT, >#HsyT, Hcl⟩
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
    (fun e he => clkLe_last hL.1 hL.2 (hτ e he))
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
        ipureintro; exact clkLe_last hL.1 hL.2 hτc
      itrivial
    · iapply BigSepL.bigSepL_snoc.2
      iframe Hsp
      unfold evSpent; iexact Hlp
  have hn0 : c.n0 ≤ nCommits evs := Nat.le_trans hc.1 hwf.dur_le
  imod Hclose $$ [Hg Hc Hh HrecN Hcl Hxc] with -
  · inext
    iexists evs ++ [Ev.read tok cur], nCommits evs, SrvCell.live c
    iframe Hg Hc
    dsimp only
    rw [stEnd_snoc_read, nCommits_snoc_read]
    iframe Hh HsyT HinoT Hcl Hxc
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
  iintro ⟨%n, %X, #Hlb, #HX, %hp⟩
  iexists n, X; iframe Hlb HX
  ipureintro; exact fun K hK => hP _ (hp K hK)

/-- **The crash promise after the create** of the file `i` at an absent `db`: every crash leaves `db` naming
the file, or nothing (and then the data was empty). -/
theorem dbNameCrash_create (j : Fs.Ino) (h : Fs.NamesH) (x s : Nat) (i : Fs.Ino) (D : Data)
    (hn : h.cur !! dbName = none) (hD : D = ∅) :
    dbNameCrash (GF := GF) j h (· = h.cur !! dbName) ⊢
      dbNameCrash j (h.log x (crEnt j dbName i s) (<[dbName := Fs.Node.file i]> h.cur))
        (fun v => v = some (Fs.Node.file i) ∨ (v = none ∧ D = ∅)) := by
  unfold dbNameCrash
  iintro ⟨%n, %X, #Hlb, #HX, %hp⟩
  iexists n, X; iframe Hlb HX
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

/-- **The crash promise after the create, the create committed** (#88 ask 2, `Open`'s sync): with the
create's entry `x` committed (`osCommitted`, kept by every crash), every crash leaves `db` naming the file. -/
theorem dbNameCrash_created (j : Fs.Ino) (h : Fs.NamesH) (x s : Nat) (i : Fs.Ino) :
    dbNameCrash (GF := GF) j h (· = h.cur !! dbName) ∗ Fs.osCommitted x ⊢
      dbNameCrash j (h.log x (crEnt j dbName i s) (<[dbName := Fs.Node.file i]> h.cur))
        (· = some (Fs.Node.file i)) := by
  unfold dbNameCrash
  iintro ⟨⟨%n, %X, #Hlb, #HX, -⟩, #Hx⟩
  iexists n, x :: X
  iframe Hlb
  isplitr
  · iapply BigSepL.bigSepL_cons.2; iframe Hx HX
  ipureintro
  intro K hK
  have hKx : K x := hK (x, crEnt j dbName i s, <[dbName := Fs.Node.file i]> h.cur)
    (by simp [Fs.NamesH.log]) (.inr List.mem_cons_self)
  rw [srv_valAfter_last _ _ _ _ _ _ _ hKx (.inl (by simp [crEnt, Fs.MetaOp.slots]))]
  exact GMap.lookup_insert _ _ _

/-- What `openFileC` knows at an absent name. -/
theorem openFileC_none (h : Fs.NamesH) (b : GoString) (D : Data) :
    bbolt.openFileC (GF := GF) h b D ⊢ ⌜h.cur !! b = none → D = ∅⌝ := by
  unfold bbolt.openFileC
  split
  · rename_i i hi; iintro -; ipureintro; intro hn; rw [hi] at hn; cases hn
  · iintro %hD; ipureintro; intro _; exact hD

theorem srvN_sub_open : (↑srvN : CoPset) ⊆ bbolt.boltAuMaskC dbN := by
  unfold bbolt.boltAuMaskC srvN dbN etcdapiN Fs.osN Fs.osShN; solve_ndisj

/-- **The law's update is `Open`'s holder** `.inv (some ½) ½ Q`, `Q γ i := srvCell sn ½ (.opening γ i)`, with the
caller's half of the claim (`osCrOwn`): `openHold`'s `.inv` case, by `unfold`. -/
theorem srvOpenAU_hold (sn : SrvNames) (evs : List Ev) (h : Fs.NamesH) (d : GoString) :
    osCrOwn sn.dir (.only [dbName]) dbName h (some (1 : Qp).half) ∗
      Fs.osAUnc iprop(Fs.osNames sn.dir (.only [dbName]) (DFrac.own (1 : Qp).half) h ∗
          bbolt.openFileC h dbName (stEnd evs))
        (fun x : bbolt.BoltName × Option (Nat × Nat × Fs.Ino) × Fs.Ino =>
          iprop(⌜x.1.ns = dbN ∧ crIno dbName h x.2.1 x.2.2⌝ ∗
            bbolt.boltCrashRec x.1 x.2.2 (stEnd evs) (stEnd evs) ∗
            crOut sn.dir (.only [dbName]) dbName h (DFrac.own (1 : Qp).half) x.2.1))
        (fun x => srvCell sn (1 : Qp).half (.opening x.1 x.2.2)) (bbolt.boltAuMaskC dbN) ⊢
    bbolt.openHold (GF := GF) (.inv (.only [dbName]) (some (1 : Qp).half) (1 : Qp).half
        (fun γ i => srvCell sn (1 : Qp).half (.opening γ i))) dbN d sn.dir dbName h (stEnd evs) := by
  unfold bbolt.openHold
  iintro H
  iexact H

/-- **`Open`'s update at the boot** (`srvOpenAU.law`): the update's precondition, `openFileC h db D_n`, is in
`srvCtx`'s boot phase, under a later, taken at once (bbolt's `fileHoldsMDurCI_timeless`), and each opening must hand
it over at once (`osAUnc_coiter`, the boot cell kept across the aborts). -/
theorem srvOpenAU_law_holds : srvOpenAU.law (GF := GF) := by
  intro g sn evs h
  unfold srvCtx srvInv
  iintro ⟨#Hsrv, Hcell⟩
  iapply Fs.osAUnc_coiter _ _ _ (srvCell sn (1 : Qp).half (.boot evs h)) (bbolt.boltAuMaskC dbN) $$ [] Hcell
  iintro !> Hcell
  unfold Fs.osAUncPre
  iintro Hnc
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
  obtain ⟨rfl, hδ, hdir⟩ := hb
  icases keep_pure (openFileC_none h dbName (stEnd evs')) $$ Hf with ⟨Hf, %hD0⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmc
  iframe Hcl Hf Hnc
  isplit
  · iintro ⟨Hcl, Hf⟩
    imod Hmc with -
    imod Hclose $$ [Hg Hc Hcl HnC Hf] with -
    · inext
      iexists evs', δ, SrvCell.boot evs' h
      iframe Hg Hc
      dsimp only
      iframe Hcl HnC Hf
      ipureintro; exact ⟨rfl, hδ, hdir⟩
    imodintro
    iframe Hcell
  · iintro %x ⟨%hγ, Hrec, Hout⟩
    obtain ⟨γ, oc, i⟩ := x
    dsimp only at hγ ⊢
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
      iframe Hcell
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
      iframe Hcell


/-- **The boot phase's crash promise, copied out** (#88 ask 2; persistent and timeless): what `Server`
keeps before `Open`, for `srvOpened.law`'s promise when `Open` finds the file. -/
theorem srvBoot_nameCrash (g : Nat) (sn : SrvNames) (evs : List Ev) (h : Fs.NamesH) :
    srvCtx (GF := GF) g sn ∗ srvCell sn (1 : Qp).half (.boot evs h) ⊢
      |NC={⊤}=> srvCell sn (1 : Qp).half (.boot evs h) ∗ dbNameCrash sn.dir h (· = h.cur !! dbName) := by
  unfold srvCtx srvInv
  iintro ⟨#Hsrv, Hcell⟩ Hnc
  ihave Hacc := inv_nc_acc (P := srvLive g sn) (Q := srvDead sn) srvN_sub_top $$ Hsrv
  imod Hacc $$ Hnc with ⟨Hnc, Hl, Hclose⟩
  unfold srvLive srvCell
  imod later_exists_except0 $$ Hl with ⟨%evs', Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%δ, Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%cc, Hl⟩
  icases Hl with ⟨>Hg, >Hc, Hp⟩
  icombine Hcell Hc gives %hcc
  obtain ⟨-, hcc⟩ := hcc
  subst hcc
  unfold srvPhase
  icases Hp with ⟨Hb, Hcl, >#HnC, Hf⟩
  imod Hclose $$ [Hg Hc Hb Hcl Hf] with -
  · inext
    iexists evs', δ, SrvCell.boot evs h
    iframe Hg Hc
    dsimp only
    iframe Hb Hcl HnC Hf
  imodintro
  iframe Hnc Hcell HnC

/-- **`Open`'s return** (`srvOpened.law`): the opening phase's record stays as it is (`jx := n`, the later
`stOf evs n = stEnd evs`); its half of the data agrees with the caller's (`boltCrashRec_take`,
`boltStateV_agree`, `boltCrashRec_putSame`), so `D = D_n` and `c.ν0` is the caller's version; the claim
the invariant holds agrees with the caller's (`osNames_agree`); the caller's promise replaces the
opening's; the caller's half of the data, the closer and the claims go to `live`. -/
theorem srvOpened_law_holds : srvOpened.law (GF := GF) := by
  intro g sn γ i D h ht hlvl hcur
  unfold srvCtx srvInv
  iintro ⟨#Hsrv, Hcell, Hdb, #HnC, Htmp, Htd, #Hino, Hst, Hcl, #Hsy, Hwr⟩ Hnc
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
  unfold srvPhase
  icases Hp with ⟨>%hp, Hrec, Hx⟩
  obtain ⟨hδ, hns⟩ := hp
  imod later_exists_except0 $$ Hx with ⟨%h', Hx⟩
  unfold dbClaim
  icases Hx with ⟨>Hcl', -, -⟩
  ihave %hh := Fs.osNames_agree _ _ _ _ _ _ $$ Hcl' Hdb
  subst hh
  -- the record's half of the data agrees with the caller's
  ihave Hrec := later_mono (bbolt.boltCrashRec_take γ i (stEnd evs) (stEnd evs)) $$ Hrec
  icases Hrec with ⟨%ν, Hh, Hhole⟩
  icases Hh with >Hh
  icases (bbolt.boltState_eq_V γ _ D).1 $$ Hst with ⟨%ν', Hst⟩
  ihave %hag := bbolt.boltStateV_agree γ _ _ _ _ _ _ $$ [Hst Hh]
  · iframe Hst Hh
  obtain ⟨hD, hν⟩ := hag
  subst hD hν
  imod ghostVar_update_halves (SrvCell.live ⟨γ, i, ν', nCommits evs⟩) sn.cell _ _ $$ Hcell Hc
    with ⟨Hcell, Hc⟩
  imod Hclose $$ [Hg Hc Hhole Hh Hcl' Hst Hcl Hdb Htmp Htd Hwr] with -
  · inext
    iexists evs, δ, SrvCell.live ⟨γ, i, ν', nCommits evs⟩
    iframe Hg Hc
    dsimp only
    unfold srvRec srvXcl dbClaim
    dsimp only
    rw [Nat.sub_self, Nat.add_zero]
    isplitl [Hhole Hh Hcl']
    · isplitr
      · ipureintro; exact ⟨Nat.le_of_eq hδ.symm, hns, hlvl⟩
      isplitl [Hhole Hh]
      · iexists nCommits evs
        rw [stOf_nCommits]
        isplitl [Hhole Hh]
        · iapply bbolt.boltCrashRec_putSame; iframe
        ipureintro; omega
      iframe Hino Hsy
      iexists h'
      iframe Hcl' HnC
      ipureintro; exact hcur
    iframe Hst Hcl
    isplitl [Hdb Htmp Htd]
    · iexists h', ht
      iframe
    iexists 1
    iexact Hwr
  imodintro
  iframe Hnc
  iexists ⟨γ, i, ν', nCommits evs⟩
  iframe Hcell
  ipureintro; exact ⟨rfl, rfl⟩

theorem srvCommit_law_holds : srvCommit.law (GF := GF) :=
  fun g sn c q tok t Db S hns hwc hS hv => srvCommit_holds_ns g sn c q tok t Db S hns hwc hS hv

theorem srvRead_law_holds : srvRead.law (GF := GF) :=
  fun g sn c q tok τc hns => srvRead_holds_ns g sn c q tok τc hns

theorem srvReset_law_holds : srvReset.law (GF := GF) :=
  fun g sn c q tok τc tx D hfs => srvReset_holds g sn c q tok τc tx D hfs

/-! ## Defragmentation's laws (W5: `srvLend`, `srvUnlend`, `srvClose`, `srvRename`, `srvReopenAU`) -/

instance srvXcl_timeless (j : Fs.Ino) (c : DbCfg) : Timeless (srvXcl (GF := GF) j c) := by
  unfold srvXcl tmpDirClaim dirClaimAt; infer_instance

instance dbClaim_timeless (j : Fs.Ino) (h : Fs.NamesH) : Timeless (dbClaim (GF := GF) j h) := by
  unfold dbClaim; infer_instance

theorem srvN_sub_osAu : (↑srvN : CoPset) ⊆ Fs.osAuMask := by
  unfold Fs.osAuMask srvN etcdapiN Fs.osN Fs.osShN; solve_ndisj
theorem logN_sub_open : (↑logN : CoPset) ⊆ bbolt.boltAuMaskC dbN \ ↑srvN := by
  unfold bbolt.boltAuMaskC logN srvN dbN etcdapiN Fs.osN Fs.osShN; solve_ndisj

/-- **The crash promise after the rename** of `db.tmp`'s file `i'` over `db` (`srvRename`): a crash keeps the
rename's entry (`db` names `i'`) or not (`db` as before, one of `I`). -/
theorem dbNameCrash_rename (j : Fs.Ino) (h : Fs.NamesH) (x s : Nat) (i' : Fs.Ino) (I : List Fs.Ino) :
    dbNameCrash (GF := GF) j h (fun v => ∃ i ∈ I, v = some (.file i)) ⊢
      dbNameCrash j (h.log x (renFileEnt j tmpName j dbName i' h s) (<[dbName := Fs.Node.file i']> h.cur))
        (fun v => ∃ i ∈ I ++ [i'], v = some (.file i)) := by
  unfold dbNameCrash
  iintro ⟨%n, %X, #Hlb, #HX, %hp⟩
  iexists n, X; iframe Hlb HX
  ipureintro
  intro K hK
  by_cases hKx : K x
  · rw [srv_valAfter_last _ _ _ _ _ _ _ hKx (.inl (by simp [renFileEnt, Fs.MetaOp.slots]))]
    exact ⟨i', by simp, GMap.lookup_insert _ _ _⟩
  · rw [srv_valAfter_skip _ _ _ _ _ _ _ hKx]
    obtain ⟨i, hi, hv⟩ := hp K (fun xe hxe hlt => hK xe (by simp [Fs.NamesH.log, hxe]) hlt)
    exact ⟨i, List.mem_append_left _ hi, hv⟩

/-- **A logged entry committed fixes the name** (`server.defrag` after `syncDir`): every crash keeps the
entry `x` (below the committed bound `n`), so `db` is as right after it. -/
theorem dbNameCrash_logged (j : Fs.Ino) (h : Fs.NamesH) (x : Nat) (e : Fs.LogEntry) (c : Fs.Ents) (n : Nat)
    (hx : x < n) (hw : e.op.Writes j dbName) :
    Fs.osCommitLb n ⊢ dbNameCrash (GF := GF) j (h.log x e c) (· = c !! dbName) := by
  unfold dbNameCrash
  iintro #Hlb
  iexists n, []
  iframe Hlb
  isplitr
  · iapply BigSepL.bigSepL_nil.2; iempintro
  ipureintro
  intro K hK
  have hKx : K x := hK (x, e, c) (by simp [Fs.NamesH.log]) (.inl hx)
  exact srv_valAfter_last _ _ _ _ _ _ _ hKx hw

/-- `claimOut` at `db` after the rename is the claim at `renDbH`. -/
theorem claimOut_renDbH (j i' : Fs.Ino) (h : Fs.NamesH) (dq : DFrac) (o : Option (Nat × Nat)) :
    Fs.claimOut (GF := GF) j (.only [dbName]) dq h (renFileEnt j tmpName j dbName i' h)
        (<[dbName := Fs.Node.file i']> h.cur) o ⊣⊢
      Fs.osNames j (.only [dbName]) dq (renDbH j i' h o) := by
  rcases o with _ | ⟨x, s⟩ <;> exact .rfl

/-- `openFileC` at a name holding the file `i` is the file's crash-left contents. -/
theorem openFileC_file (h : Fs.NamesH) (b : GoString) (i : Fs.Ino) (D : Data)
    (hb : h.cur !! b = some (.file i)) :
    bbolt.openFileC (GF := GF) h b D ⊣⊢ bbolt.fileHoldsMDurCI i D := by
  unfold bbolt.openFileC; rw [hb]; exact .rfl

/-- **The lend** (`srvLend.law`): the live phase's half of the data and `srvXcl` taken, the cell at
`lent c evs`; `dataFits` of the log's end state from `LogWf.fits`. -/
theorem srvLend_law_holds : srvLend.law (GF := GF) := by
  intro g sn c
  unfold srvCtx srvInv
  iintro ⟨#Hsrv, #Hlog, Hcell⟩ Hnc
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
  have hfit : dataFits (stEnd evs) := by rw [← stOf_nCommits]; exact hwf.fits _ (Nat.le_refl _)
  imod Hlclose $$ [Hgs Hev Hdur Hg' Hoks Hsp] with -
  · inext
    iexists g, gs, γE, evs, δ
    iframe Hgs Hev Hdur Hg' Hoks Hsp
    ipureintro; exact ⟨hgs, hwf⟩
  unfold srvPhase
  icases Hp with ⟨Hrec, >Hs, >Hxc, Hwr⟩
  imod ghostVar_update_halves (SrvCell.lent c evs) sn.cell _ _ $$ Hcell Hc with ⟨Hcell, Hc⟩
  imod Hclose $$ [Hg Hc Hrec Hwr] with -
  · inext
    iexists evs, δ, SrvCell.lent c evs
    iframe Hg Hc
    dsimp only
    iframe Hrec Hwr
    ipureintro; rfl
  imodintro
  iframe Hnc
  iexists evs
  iframe Hcell Hxc Hs
  ipureintro; exact hfit

/-- **The unlend** (`srvUnlend.law`): the lent phase's log is the one recorded; what the lend took comes back. -/
theorem srvUnlend_law_holds : srvUnlend.law (GF := GF) := by
  intro g sn c evs
  unfold srvCtx srvInv
  iintro ⟨#Hsrv, Hcell, Hxc, Hs⟩ Hnc
  ihave Hacc := inv_nc_acc (P := srvLive g sn) (Q := srvDead sn) srvN_sub_top $$ Hsrv
  imod Hacc $$ Hnc with ⟨Hnc, Hl, Hclose⟩
  unfold srvLive srvCell
  imod later_exists_except0 $$ Hl with ⟨%evs', Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%δ, Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%cc, Hl⟩
  icases Hl with ⟨>Hg, >Hc, Hp⟩
  icombine Hcell Hc gives %hcc
  obtain ⟨-, hcc⟩ := hcc
  subst hcc
  unfold srvPhase
  icases Hp with ⟨>%he, Hrec, Hwr⟩
  subst he
  imod ghostVar_update_halves (SrvCell.live c) sn.cell _ _ $$ Hcell Hc with ⟨Hcell, Hc⟩
  imod Hclose $$ [Hg Hc Hrec Hs Hxc Hwr] with -
  · inext
    iexists evs', δ, SrvCell.live c
    iframe Hg Hc
    dsimp only
    iframe Hrec Hs Hxc Hwr
  imodintro
  iframe Hnc Hcell

/-- **The close** (`srvClose.law`): the lent phase's record handed over at `Close`'s commit point; on the commit
the claim on `db` agrees with the writer's half, and the phase becomes `closed evs hd` with `I = [c.i]`. -/
theorem srvClose_law_holds : srvClose.law (GF := GF) := by
  intro g sn c evs hd hns
  unfold srvCtx srvInv
  dsimp only [bbolt.ncAU]
  iintro ⟨#Hsrv, Hcell, Hd⟩ Hnc
  iauintro
  unfold atomic_acc
  rw [hns]
  ihave Hacc := inv_nc_acc (P := srvLive g sn) (Q := srvDead sn) srvN_sub_db $$ Hsrv
  imod Hacc $$ Hnc with ⟨Hnc, Hl, Hclose⟩
  unfold srvLive srvCell
  imod later_exists_except0 $$ Hl with ⟨%evs', Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%δ, Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%cc, Hl⟩
  icases Hl with ⟨>Hg, >Hc, Hp⟩
  icombine Hcell Hc gives %hcc
  obtain ⟨-, hcc⟩ := hcc
  subst hcc
  unfold srvPhase srvRec
  icases Hp with ⟨>%he, Hr, Hwr⟩
  subst he
  icases Hr with ⟨>%hc, Hx, #Hino, #Hsy, Hcl⟩
  imod later_exists_except0 $$ Hx with ⟨%jx, Hx⟩
  icases Hx with ⟨Hrec, >%hjx⟩
  imod later_exists_except0 $$ Hcl with ⟨%h', Hcl⟩
  icases Hcl with ⟨>Hcl, >%hcur, >#HnC⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists stOf evs' jx, stEnd evs'
  iframe Hrec
  isplit
  · -- abort: the record back
    iintro Hrec
    imod Hmc with -
    imod Hclose $$ [Hg Hc Hrec Hcl Hwr] with -
    · inext
      iexists evs', δ, SrvCell.lent c evs'
      iframe Hg Hc
      dsimp only
      iframe Hwr
      isplitr
      · ipureintro; rfl
      iframe Hino Hsy
      isplitr
      · ipureintro; exact hc
      isplitl [Hrec]
      · iexists jx; iframe Hrec; ipureintro; exact hjx
      iexists h'
      iframe Hcl HnC
      ipureintro; exact hcur
    imodintro
    iframe Hnc Hcell Hd
  · -- commit: the file durable, the phase closed at the writer's history
    iintro ⟨-, Hf⟩
    imod Hmc with -
    unfold dbClaim
    ihave %hh := Fs.osNames_agree _ _ _ _ _ _ $$ Hcl Hd
    subst hh
    imod ghostVar_update_halves (SrvCell.closed evs' h') sn.cell _ _ $$ Hcell Hc with ⟨Hcell, Hc⟩
    imod Hclose $$ [Hg Hc Hcl Hf] with -
    · inext
      iexists evs', δ, SrvCell.closed evs' h'
      iframe Hg Hc
      dsimp only
      isplitr
      · ipureintro; rfl
      iexists [c.i]
      iframe Hcl
      isplitr
      · ipureintro; exact ⟨c.i, List.mem_singleton_self _, hcur⟩
      isplitr
      · iapply dbNameCrash_mono sn.dir h' _ _ (fun v hv => ⟨c.i, List.mem_singleton_self _, hv⟩) $$ HnC
      iapply BigSepL.bigSepL_singleton.2
      unfold bbolt.fileHoldsMDurCI
      ileft
      iexact Hf
    imodintro
    iframe Hnc Hcell Hd
    ipureintro; exact hcur

/-- **The rename** (`srvRename.law`): each opening hands over the writer's half of `db.tmp`'s claim and the
invariant's of `db`'s; at the commit, the renamed file `i'` joins the closed phase's files. -/
theorem srvRename_law_holds : srvRename.law (GF := GF) := by
  intro g sn evs h ht i'
  unfold srvCtx srvInv
  iintro ⟨#Hsrv, Hcell, Ht, Hf⟩
  iapply Fs.osAUnc_coiter _ _ _ iprop(srvCell sn (1 : Qp).half (.closed evs h) ∗
      Fs.osNames sn.dir (.only [tmpName]) (DFrac.own (1 : Qp).half) ht ∗ bbolt.fileHoldsMDurC i' (stEnd evs))
    $$ [] [Hcell Ht Hf]
  · iintro !> ⟨Hcell, Ht, Hf⟩
    unfold Fs.osAUncPre
    iintro Hnc
    ihave Hacc := inv_nc_acc (P := srvLive g sn) (Q := srvDead sn) srvN_sub_osAu $$ Hsrv
    imod Hacc $$ Hnc with ⟨Hnc, Hl, Hclose⟩
    unfold srvLive srvCell
    imod later_exists_except0 $$ Hl with ⟨%evs', Hl⟩
    imod later_exists_except0 $$ Hl with ⟨%δ, Hl⟩
    imod later_exists_except0 $$ Hl with ⟨%cc, Hl⟩
    icases Hl with ⟨>Hg, >Hc, Hp⟩
    icombine Hcell Hc gives %hcc
    obtain ⟨-, hcc⟩ := hcc
    subst hcc
    unfold srvPhase
    icases Hp with ⟨>%he, Hx⟩
    subst he
    imod later_exists_except0 $$ Hx with ⟨%I, Hx⟩
    icases Hx with ⟨>Hcl, >%hI, >#HnC, >Hfs⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmc
    iframe Ht Hcl Hnc
    isplit
    · iintro ⟨Ht, Hcl⟩
      imod Hmc with -
      imod Hclose $$ [Hg Hc Hcl Hfs] with -
      · inext
        iexists evs', δ, SrvCell.closed evs' h
        iframe Hg Hc
        dsimp only
        isplitr
        · ipureintro; rfl
        iexists I
        iframe Hcl HnC Hfs
        ipureintro; exact hI
      imodintro
      dsimp only
      iframe Hcell Ht Hf
    · iintro %o Hb
      unfold renFileOut
      icases Hb with ⟨-, Hto, Hdo⟩
      imod Hmc with -
      rcases o with _ | ⟨x, s⟩ <;> dsimp only [Fs.claimOut]
      · imod Hclose $$ [Hg Hc Hdo Hfs] with -
        · inext
          iexists evs', δ, SrvCell.closed evs' h
          iframe Hg Hc
          dsimp only
          isplitr
          · ipureintro; rfl
          iexists I
          unfold dbClaim
          iframe Hdo HnC Hfs
          ipureintro; exact hI
        imodintro
        dsimp only [renDbH]
        iframe Hcell Hto
      · imod ghostVar_update_halves (SrvCell.closed evs' (renDbH sn.dir i' h (some (x, s)))) sn.cell _ _
          $$ Hcell Hc with ⟨Hcell, Hc⟩
        imod Hclose $$ [Hg Hc Hdo Hfs Hf] with -
        · inext
          iexists evs', δ, SrvCell.closed evs' (renDbH sn.dir i' h (some (x, s)))
          iframe Hg Hc
          dsimp only [renDbH]
          isplitr
          · ipureintro; rfl
          iexists I ++ [i']
          unfold dbClaim
          iframe Hdo
          isplitr
          · ipureintro; exact ⟨i', by simp, GMap.lookup_insert _ _ _⟩
          isplitr
          · iapply dbNameCrash_rename sn.dir h x s i' I $$ HnC
          iapply BigSepL.bigSepL_snoc.2
          iframe Hfs
          unfold bbolt.fileHoldsMDurCI
          ileft
          iexact Hf
        imodintro
        dsimp only [renDbH]
        iframe Hcell Hto
  · iframe Hcell Ht Hf

/-- **`Open`'s update at the reopen** (`srvReopenAU.law`): the closed phase's file at `db` (the premise's `i`)
handed over as `openFileC`; at the commit, the log's commits all made durable (`δ := n`) and the phase opening
at `i`, with the caller's narrowed crash promise; the other files dropped. -/
theorem srvReopenAU_law_holds : srvReopenAU.law (GF := GF) := by
  intro g sn evs h i hcur
  unfold srvCtx srvInv
  iintro ⟨#Hsrv, #Hlog, Hcell, #HnCi⟩
  iapply Fs.osAUnc_coiter _ _ _ (srvCell sn (1 : Qp).half (.closed evs h)) (bbolt.boltAuMaskC dbN) $$ [] Hcell
  iintro !> Hcell
  unfold Fs.osAUncPre
  iintro Hnc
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
  unfold srvPhase
  icases Hp with ⟨>%he, Hx⟩
  subst he
  imod later_exists_except0 $$ Hx with ⟨%I, Hx⟩
  icases Hx with ⟨>Hcl, >%hI, >#HnC, >Hfs⟩
  have hi : i ∈ I := by
    obtain ⟨i0, hi0, h0⟩ := hI
    rw [hcur] at h0
    cases h0
    exact hi0
  icases (BigSepL.bigSepL_perm (List.perm_cons_erase hi)).1 $$ Hfs with Hfs
  icases BigSepL.bigSepL_cons.1 $$ Hfs with ⟨Hf, Hfs⟩
  ihave Hf := (openFileC_file h dbName i (stEnd evs') hcur).2 $$ Hf
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmc
  unfold dbClaim
  iframe Hcl Hf Hnc
  isplit
  · iintro ⟨Hcl, Hf⟩
    imod Hmc with -
    ihave Hf := (openFileC_file h dbName i (stEnd evs') hcur).1 $$ Hf
    imod Hclose $$ [Hg Hc Hcl Hf Hfs] with -
    · inext
      iexists evs', δ, SrvCell.closed evs' h
      iframe Hg Hc
      dsimp only
      isplitr
      · ipureintro; rfl
      iexists I
      iframe Hcl HnC
      isplitr
      · ipureintro; exact hI
      iapply (BigSepL.bigSepL_perm (List.perm_cons_erase hi)).2
      iapply BigSepL.bigSepL_cons.2
      iframe Hf Hfs
    imodintro
    iframe Hcell
  · iintro %x ⟨%hγ, Hrec, Hout⟩
    obtain ⟨γ, oc, i2⟩ := x
    dsimp only at hγ ⊢
    obtain ⟨hns, hci⟩ := hγ
    rcases oc with _ | ⟨x, s, i''⟩
    · dsimp only [crOut, crIno] at hci ⊢
      rw [hcur] at hci
      cases hci
      imod Hmc with -
      -- the raise: every commit of the log durable
      unfold logCtx
      imod inv_acc logN_sub_open $$ Hlog with ⟨>Hli, Hlclose⟩
      unfold logInv
      icases Hli with ⟨%g', %gs, %γE, %evs'', %δ', Hgs, %hgs, Hev, Hdur, Hg', %hwf, Hoks, Hsp⟩
      icombine Hg Hg' gives %hgg
      obtain ⟨-, hgg⟩ := hgg
      simp only [Prod.mk.injEq] at hgg
      obtain ⟨rfl, rfl, rfl⟩ := hgg
      imod ghostVar_update_halves ((g, evs', nCommits evs') : Nat × List Ev × Nat) eg.gen _ _
        $$ Hg Hg' with ⟨Hg, Hg'⟩
      imod monoListAuthOwn_update (durPre evs' (nCommits evs')) (durPre_mono evs' hwf.dur_le) $$ Hdur
        with ⟨Hdur, -⟩
      imod Hlclose $$ [Hgs Hev Hdur Hg' Hoks Hsp] with -
      · inext
        iexists g, gs, γE, evs', nCommits evs'
        iframe Hgs Hev Hdur Hg' Hoks Hsp
        ipureintro; exact ⟨hgs, hwf.raise _ (Nat.le_refl _)⟩
      imod ghostVar_update_halves (SrvCell.opening γ i) sn.cell _ _ $$ Hcell Hc with ⟨Hcell, Hc⟩
      imod Hclose $$ [Hg Hc Hrec Hout] with -
      · inext
        iexists evs', nCommits evs', SrvCell.opening γ i
        iframe Hg Hc
        dsimp only
        iframe Hrec
        isplitr
        · ipureintro; exact ⟨rfl, hns⟩
        iexists h
        iframe Hout
        isplitr
        · ipureintro; exact hcur
        iapply dbNameCrash_mono sn.dir h _ _ (fun v hv => .inl hv) $$ HnCi
      imodintro
      iframe Hcell
    · dsimp only [crOut, crIno] at hci ⊢
      icases Hout with ⟨%hcr, -, -⟩
      rw [hcur] at hcr
      cases hcr.1

end laws

/-! ## The log at a crash (`srvCrash`) -/

section logcrash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [eg : EtcdapiGS]

/-- A prefix's facts, out of the whole list's. -/
theorem bigSepL_of_prefix {P : Ev → IProp GF} {a b : List Ev} (h : a <+: b) :
    ([∗list] e ∈ b, P e) ⊢ [∗list] e ∈ a, P e := by
  obtain ⟨t, rfl⟩ := h
  exact BigSepL.bigSepL_append.1.trans sep_elim_left

/-- The log's durable count is at most its commits (`LogWf.dur_le`), read through `logInv`. -/
theorem logCtx_dur_le (E : CoPset) (hE : ↑logN ⊆ E) (g : Nat) (evs : List Ev) (δ : Nat) :
    ⊢ logCtx (GF := GF) -∗ ghostVar eg.gen (1 : Qp).half ((g, evs, δ) : Nat × List Ev × Nat) ={E}=∗
      ghostVar eg.gen (1 : Qp).half ((g, evs, δ) : Nat × List Ev × Nat) ∗ ⌜δ ≤ nCommits evs⌝ := by
  unfold logCtx
  iintro #Hlog Hg
  imod inv_acc hE $$ Hlog with ⟨>Hli, Hlclose⟩
  unfold logInv
  icases Hli with ⟨%g', %gs, %γE, %evs', %δ', Hgs, %hgs, Hev, Hdur, Hg', %hwf, Hoks, Hsp⟩
  icombine Hg Hg' gives %hgg
  obtain ⟨-, hgg⟩ := hgg
  simp only [Prod.mk.injEq] at hgg
  obtain ⟨rfl, rfl, rfl⟩ := hgg
  imod Hlclose $$ [Hgs Hev Hdur Hg' Hoks Hsp] with -
  · inext
    iexists g, gs, γE, evs, δ
    iframe Hgs Hev Hdur Hg' Hoks Hsp
    ipureintro; exact ⟨hgs, hwf⟩
  imodintro
  iframe Hg
  ipureintro; exact hwf.dur_le

/-- **The log's truncation at a crash** (§B): generation `g`'s log `evs` becomes its durable prefix
up to `j' ≥ δ` commits, all durable, of generation `g + 1`, under a fresh log name (`LogWf.truncate`);
the durable log only grows (`durPre_mono`, `durPre_idem`). -/
theorem logCtx_crash (E : CoPset) (hE : ↑logN ⊆ E) (g : Nat) (evs : List Ev) (δ j' : Nat)
    (hj : δ ≤ j') (hjn : j' ≤ nCommits evs) :
    ⊢ logCtx (GF := GF) -∗ ghostVar eg.gen (1 : Qp).half ((g, evs, δ) : Nat × List Ev × Nat) ={E}=∗
      ghostVar eg.gen (1 : Qp).half ((g + 1, durPre evs j', j') : Nat × List Ev × Nat) := by
  unfold logCtx
  iintro #Hlog Hg
  imod inv_acc hE $$ Hlog with ⟨>Hli, Hlclose⟩
  unfold logInv
  icases Hli with ⟨%g', %gs, %γE, %evs', %δ', Hgs, %hgs, Hev, Hdur, Hg', %hwf, Hoks, Hsp⟩
  icombine Hg Hg' gives %hgg
  obtain ⟨-, hgg⟩ := hgg
  simp only [Prod.mk.injEq] at hgg
  obtain ⟨rfl, rfl, rfl⟩ := hgg
  imod (mono_list_own_alloc (GF := GF) (durPre evs j')) with ⟨%γE', Hev', -⟩
  imod (monoListAuthOwn_update_app (GF := GF) [γE']) $$ Hgs with ⟨Hgs, -⟩
  imod (monoListAuthOwn_update (GF := GF) (durPre evs j') (durPre_mono evs hj)) $$ Hdur with ⟨Hdur, -⟩
  imod ghostVar_update_halves ((g + 1, durPre evs j', j') : Nat × List Ev × Nat) eg.gen _ _
    $$ Hg Hg' with ⟨Hg, Hg'⟩
  ihave Hoks := bigSepL_of_prefix (P := evOk) (durPre_prefix evs j') $$ Hoks
  ihave Hsp := bigSepL_of_prefix (P := evSpent) (durPre_prefix evs j') $$ Hsp
  imod Hlclose $$ [Hgs Hev' Hdur Hg' Hoks Hsp] with -
  · inext
    iexists g + 1, gs ++ [γE'], γE', durPre evs j', j'
    rw [durPre_idem]
    iframe Hgs Hev' Hdur Hg' Hoks Hsp
    ipureintro
    refine ⟨⟨by simp [hgs.1], ?_⟩, hwf.truncate j' hjn⟩
    rw [List.getElem?_append_right (by omega)]
    simp [hgs.1]
  imodintro
  iexact Hg

end logcrash

/-! ## The crash (`srvCrash`) -/

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [eg : EtcdapiGS]

/-- What the name `db` of the directory `j` holds in the new tree `V'`, as the crash-mode `Open`
takes it at the new generation `L'` (`openFileC` of a fresh claim, `newDb_open`). -/
def newDb (L' : GooseLocalGS GF) (V' : Fs.Hist) (j : Fs.Ino) (D : Data) : IProp GF :=
  match V'.now.entry j dbName with
  | some (.file i) => bbolt.fileHoldsMDurCI (hG := ⟨G, L'⟩) i D
  | _ => iprop(⌜D = ∅⌝)

/-- A fresh claim on one name knows the tree's entry. -/
theorem srv_namesOf_cur (V : Fs.Hist) (j : Fs.Ino) (b : GoString) :
    (Fs.namesOf V j (.only [b])).cur !! b = V.now.entry j b := by
  unfold Fs.namesOf
  simp only
  rw [Fs.restrictN_lookup _ _ _ (by simp [Fs.NameSet.Mem]), Fs.entsOf_lookup]

/-- A generation's claim on one name, nothing logged: every crash leaves it as the tree has it. -/
theorem srv_namesOf_nil_valAfter (V : Fs.Hist) (hV : V.2 = []) (j : Fs.Ino) (b : GoString)
    (K : Nat → Prop) : (Fs.namesOf V j (.only [b])).valAfter j K b = V.now.entry j b := by
  obtain ⟨m, l⟩ := V
  simp only at hV
  subst hV
  unfold Fs.NamesH.valAfter Fs.namesOf
  simp only [List.length_nil, List.range_zero, List.filterMap_nil, List.filter_nil,
    List.getLast?_nil]
  rw [Fs.restrictN_lookup _ _ _ (by simp [Fs.NameSet.Mem]), Fs.entsOf_lookup]
  rfl

theorem newDb_open (L' : GooseLocalGS GF) (V' : Fs.Hist) (j : Fs.Ino) (D : Data) :
    newDb L' V' j D ⊢ bbolt.openFileC (hG := ⟨G, L'⟩) (Fs.namesOf V' j (.only [dbName])) dbName D := by
  unfold newDb bbolt.openFileC
  rw [srv_namesOf_cur]
  exact .rfl

/-- **The name `db` across a crash**: the invariant's half of the claim and its crash promise, read
through the old generation's shared invariant (`crashRest_region'`), give the new tree's entry. -/
theorem dbName_crash (Q : Fs.OsState → Fs.OsState → Prop) (L L' : GooseLocalGS GF) (D : List Fs.Ino)
    (tt : Bool) (V' : Fs.Hist) (R : Fs.Roots) (j : Fs.Ino) (h : Fs.NamesH) (P : Option Fs.Node → Prop) :
    ⊢ Fs.osSharedInv (L := L) R -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) D tt V' -∗
      dbClaim (hG := ⟨G, L⟩) j h -∗ dbNameCrash (hG := ⟨G, L⟩) j h P ={⊤}=∗
      ⌜P (V'.now.entry j dbName)⌝ ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) D tt V' := by
  iintro #Hsh Hr Hcl Hnc
  unfold dbNameCrash
  icases Hnc with ⟨%n, %X, #Hlb, HX, %hP⟩
  ihave Hcls : Fs.osClaims L [((j, Fs.NameSet.only [dbName], h), DFrac.own (1 : Qp).half)] $$ [Hcl]
  · unfold Fs.osClaims dbClaim; iapply BigSepL.bigSepL_singleton.2; iexact Hcl
  imod Fs.crashRest_regionX' Q L L' D tt V' R _ n X ⊤ CoPset.subseteq_top $$ Hsh Hr Hcls Hlb HX
    with ⟨%hreg, Hr, -⟩
  imodintro
  iframe Hr
  ipureintro
  obtain ⟨K, -, hK, hent⟩ := hreg
  simp only [List.map_cons, List.map_nil, List.mem_singleton, forall_eq] at hK hent
  rw [hent dbName (by simp [Fs.NameSet.Mem])]
  exact hP K (fun xe hxe hlt => hK xe.1 xe.2.1 xe.2.2 hxe hlt)

/-- **The file the boot phase holds, across a crash**: by the name's entry (unchanged by the crash),
the crash-left file at the new generation (`fileHoldsMDurCI_crash`), or the empty data. -/
theorem openFileC_crash (Q : Fs.OsState → Fs.OsState → Prop)
    (L L' : GooseLocalGS GF) (V' : Fs.Hist) (j : Fs.Ino) (h : Fs.NamesH) (D : Data)
    (hent : V'.now.entry j dbName = h.cur !! dbName) :
    ⊢ Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      bbolt.openFileC (hG := ⟨G, L⟩) h dbName D -∗
      ∃ Dx : List Fs.Ino, newDb L' V' j D ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) Dx false V' := by
  unfold bbolt.openFileC newDb
  rw [hent]
  cases hc : h.cur !! dbName with
  | none =>
    iintro Hr %hD
    iexists []
    iframe Hr
    ipureintro; exact hD
  | some n =>
    cases n with
    | dir J =>
      iintro Hr %hD
      iexists []
      iframe Hr
      ipureintro; exact hD
    | file i =>
      iintro Hr Hf
      icases bbolt.fileHoldsMDurCI_crash Q L L' [] false V' i (by simp) ⟨j, dbName, hent.trans hc⟩ D $$ Hr Hf with ⟨Hf, Hr⟩
      iexists [i]
      iframe Hf Hr

/-- **The open database's record across a crash** (`live`, `lent`): bbolt's crash (`boltCrashRec_crash`,
the name `db` naming `c.i` in the new tree) leaves `D_jx` or `D_n`. -/
theorem srvRec_crash (Q : Fs.OsState → Fs.OsState → Prop) (L L' : GooseLocalGS GF)
    [_semL : @go.Semantics _ L.goose_go_local_context _]
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (V' : Fs.Hist) (R : Fs.Roots) (j : Fs.Ino)
    (c : DbCfg) (evs : List Ev) (δ : Nat) :
    ⊢ Fs.osSharedInv (L := L) R -∗ srvRec (hG := ⟨G, L⟩) j c evs δ -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' ={⊤}=∗
      ∃ (j' : Nat) (Dx : List Fs.Ino), ⌜δ ≤ j' ∧ j' ≤ nCommits evs ∧ ∀ J, V'.now.entry j dbName ≠ some (.dir J)⌝ ∗
        newDb L' V' j (stOf evs j') ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) Dx false V' := by
  iintro #Hsh Hrec Hr
  unfold srvRec
  icases Hrec with ⟨%hc, ⟨%jx, Hcr, %hjx⟩, -, -, %h, Hcl, %hcur, #Hnc⟩
  imod dbName_crash Q L L' [] false V' R j h (· = some (.file c.i)) $$ Hsh Hr Hcl Hnc with ⟨%hent, Hr⟩
  try simp only at hent
  imod bbolt.boltCrashRec_crash Q L L' c.γ c.i (stOf evs jx) (stEnd evs) hQ [] (by simp) V' ⟨j, hent⟩ ⊤
    CoPset.subseteq_top $$ Hcr Hr with ⟨%D', %hD', Hf, Hr⟩
  imodintro
  rcases hD' with rfl | rfl
  · iexists jx, [c.i]
    iframe Hr
    isplitr
    · ipureintro; exact ⟨hjx.1, hjx.2.1, fun J h' => by rw [hent] at h'; cases h'⟩
    unfold newDb; rw [hent]; iexact Hf
  · iexists nCommits evs, [c.i]
    rw [stOf_nCommits]
    iframe Hr
    isplitr
    · ipureintro; exact ⟨by omega, Nat.le_refl _, fun J h' => by rw [hent] at h'; cases h'⟩
    unfold newDb; rw [hent]; iexact Hf

/-- **The phase across a crash** (§B): the data the new generation's `db` holds is the state after
`j'` commits, `δ ≤ j' ≤ n`: the boot phase's file (`openFileC_crash`), the opening phase's record at
`(D_n, D_n)` (or, `db` gone, the empty data), the open database's record (`srvRec_crash`), the closed
database's durable files (`fileHoldsMDurCI_crash`). -/
theorem srvPhase_crash (Q : Fs.OsState → Fs.OsState → Prop)
    (L L' : GooseLocalGS GF) [_semL : @go.Semantics _ L.goose_go_local_context _]
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (V' : Fs.Hist) (R : Fs.Roots) (j : Fs.Ino)
    (evs : List Ev) (δ : Nat) (c : SrvCell) (hδ : δ ≤ nCommits evs) :
    ⊢ Fs.osSharedInv (L := L) R -∗ srvPhase (hG := ⟨G, L⟩) j evs δ c -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' ={⊤}=∗
      ∃ (j' : Nat) (Dx : List Fs.Ino), ⌜δ ≤ j' ∧ j' ≤ nCommits evs ∧ ∀ J, V'.now.entry j dbName ≠ some (.dir J)⌝ ∗
        newDb L' V' j (stOf evs j') ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) Dx false V' := by
  cases c with
  | boot evs0 h =>
    iintro #Hsh Hp Hr
    unfold srvPhase
    icases Hp with ⟨%hb, Hcl, #Hnc, Hf⟩
    obtain ⟨rfl, hδn, hdir⟩ := hb
    imod dbName_crash Q L L' [] false V' R j h (· = h.cur !! dbName) $$ Hsh Hr Hcl Hnc with ⟨%hent, Hr⟩
    try simp only at hent
    icases openFileC_crash Q L L' V' j h (stEnd evs) hent $$ Hr Hf with ⟨%Dx, Hf, Hr⟩
    imodintro
    iexists nCommits evs, Dx
    rw [stOf_nCommits]
    iframe Hf Hr
    ipureintro; exact ⟨by omega, Nat.le_refl _, fun J h' => by rw [hent] at h'; exact hdir J h'⟩
  | opening γ i =>
    iintro #Hsh Hp Hr
    unfold srvPhase
    icases Hp with ⟨%hb, Hcr, %h, Hcl, %hcur, #Hnc⟩
    imod dbName_crash Q L L' [] false V' R j h
      (fun v => v = some (.file i) ∨ (v = none ∧ stEnd evs = ∅)) $$ Hsh Hr Hcl Hnc with ⟨%hent, Hr⟩
    rcases hent with hent | ⟨hent, h0⟩
    · imod bbolt.boltCrashRec_crash Q L L' γ i (stEnd evs) (stEnd evs) hQ [] (by simp) V' ⟨j, hent⟩ ⊤
        CoPset.subseteq_top $$ Hcr Hr with ⟨%D', %hD', Hf, Hr⟩
      have hD : D' = stEnd evs := by rcases hD' with h' | h' <;> exact h'
      subst hD
      imodintro
      iexists nCommits evs, [i]
      rw [stOf_nCommits]
      iframe Hr
      isplitr
      · ipureintro; exact ⟨by omega, Nat.le_refl _, fun J h' => by rw [hent] at h'; cases h'⟩
      unfold newDb; rw [hent]; iexact Hf
    · iclear Hcr
      imodintro
      iexists nCommits evs, []
      rw [stOf_nCommits]
      iframe Hr
      isplitr
      · ipureintro; exact ⟨by omega, Nat.le_refl _, fun J h' => by rw [hent] at h'; cases h'⟩
      unfold newDb; rw [hent]; ipureintro; exact h0
  | live c =>
    iintro #Hsh Hp Hr
    unfold srvPhase
    icases Hp with ⟨Hrec, -⟩
    iapply srvRec_crash Q L L' hQ V' R j c evs δ $$ Hsh Hrec Hr
  | lent c evs0 =>
    iintro #Hsh Hp Hr
    unfold srvPhase
    icases Hp with ⟨-, Hp, -⟩
    iapply srvRec_crash Q L L' hQ V' R j c evs δ $$ Hsh Hp Hr
  | closed evs0 h =>
    iintro #Hsh Hp Hr
    unfold srvPhase
    icases Hp with ⟨%he, %I, Hcl, %hcur, #Hnc, Hfs⟩
    subst he
    imod dbName_crash Q L L' [] false V' R j h (fun v => ∃ i ∈ I, v = some (.file i))
      $$ Hsh Hr Hcl Hnc with ⟨%hent, Hr⟩
    obtain ⟨i, hi, hent⟩ := hent
    icases (BigSepL.bigSepL_perm (List.perm_cons_erase hi)).1 $$ Hfs with Hfs
    icases BigSepL.bigSepL_cons.1 $$ Hfs with ⟨Hf, -⟩
    icases bbolt.fileHoldsMDurCI_crash Q L L' [] false V' i (by simp) ⟨j, dbName, hent⟩ (stEnd evs) $$ Hr Hf with ⟨Hf, Hr⟩
    imodintro
    iexists nCommits evs, [i]
    rw [stOf_nCommits]
    iframe Hr
    isplitr
    · ipureintro; exact ⟨hδ, Nat.le_refl _, fun J h' => by rw [hent] at h'; cases h'⟩
    unfold newDb; rw [hent]; iexact Hf

/-- A claim `.except X` split into `.except (X ++ l)` and one `.only [b]` per name of `l`, the
histories as `V` has them (a copy of the WAL's `osNames_split_only`, which the workload does not
import). -/
theorem srv_osNames_split_only (L : GooseLocalGS GF) (R : Fs.Roots) (V : Fs.Hist) (j : Fs.Ino) (E : CoPset)
    (hE : ↑Fs.osShN ⊆ E) : ∀ (l X : List GoString), l.Nodup → (∀ b ∈ l, b ∉ X) →
    ⊢ Fs.osSharedInv (L := L) R -∗
      Fs.osNames (L := L) j (.except X) (DFrac.own 1) (Fs.namesOf V j (.except X)) ={E}=∗
      Fs.osNames (L := L) j (.except (X ++ l)) (DFrac.own 1) (Fs.namesOf V j (.except (X ++ l))) ∗
      [∗list] b ∈ l, Fs.osNames (L := L) j (.only [b]) (DFrac.own 1) (Fs.namesOf V j (.only [b]))
  | [], X, _, _ => by
    iintro #Hsh H
    rw [List.append_nil]
    imodintro
    iframe H
    iapply BigSepL.bigSepL_nil.2; iempintro
  | b :: l, X, hl, hX => by
    iintro #Hsh H
    imod Fs.osNames_split R j (.except X) [b] _ hE $$ Hsh H with ⟨Hb, Hr⟩
    have hb : (Fs.NameSet.except X).inter [b] = .only [b] := by
      simp only [Fs.NameSet.inter, List.filter_cons, List.filter_nil]
      simp [hX b (List.mem_cons_self ..)]
    have hd : (Fs.NameSet.except X).diff [b] = .except (X ++ [b]) := rfl
    rw [Fs.namesOf_restrict V j (.except X) ((Fs.NameSet.except X).inter [b]) (fun c hc => by
        rw [hb] at hc
        simp only [Fs.NameSet.Mem, List.mem_singleton] at hc ⊢
        subst hc; exact hX _ (List.mem_cons_self ..)),
      Fs.namesOf_restrict V j (.except X) ((Fs.NameSet.except X).diff [b]) (fun c hc => by
        simp only [Fs.NameSet.diff, Fs.NameSet.Mem, List.mem_append, not_or] at hc ⊢
        exact hc.1), hb, hd]
    have hl' := List.nodup_cons.1 hl
    imod srv_osNames_split_only L R V j E hE l (X ++ [b]) hl'.2 (fun c hc hm => by
        rcases List.mem_append.1 hm with h | h
        · exact hX c (List.mem_cons_of_mem _ hc) h
        · rw [List.mem_singleton] at h; subst h; exact hl'.1 hc) $$ Hsh Hr with ⟨Hr, Hl⟩
    rw [show X ++ [b] ++ l = X ++ b :: l by simp]
    imodintro
    iframe Hr
    iapply BigSepL.bigSepL_cons.2
    iframe Hb Hl

theorem srvNames_nodup : [dbName, snapName, tmpName].Nodup := by
  unfold dbName snapName tmpName; decide

/-- **Directory claims from a fresh tree's claims**: the whole claims on the inodes `Ks` give `dirClaimAt` of the
fresh claims on `j/b`, `b ∈ bs` (distinct), when every directory at those names is in `Ks`: names of `j` hold
distinct inodes (`TreeWf`), so each is taken once. -/
theorem srv_dirClaims_gen (L : GooseLocalGS GF) (V : Fs.Hist) (j : Fs.Ino) :
    ∀ (bs : List GoString) (Ks : List Fs.Ino), bs.Nodup →
    (∀ j1 b1 j2 b2 n, V.now.entry j1 b1 = some n → V.now.entry j2 b2 = some n → j1 = j2 ∧ b1 = b2) →
    (∀ b ∈ bs, ∀ J, V.now.entry j b = some (.dir J) → J ∈ Ks) →
    ([∗list] k ∈ Ks, Fs.osNames (L := L) k (.except []) (DFrac.own 1) (Fs.namesOf V k (.except []))) ⊢
      [∗list] b ∈ bs, dirClaimAt (hG := ⟨G, L⟩) b (Fs.namesOf V j (.only [b]))
  | [], _, _, _, _ => by
    iintro -
    iapply BigSepL.bigSepL_nil.2; iempintro
  | b :: bs, Ks, hbs, huniq, hK => by
    have hbs' := List.nodup_cons.1 hbs
    have hrest : ∀ (Ks' : List Fs.Ino), (∀ b' ∈ bs, ∀ J, V.now.entry j b' = some (.dir J) → J ∈ Ks') →
        (∀ J, V.now.entry j b ≠ some (.dir J)) →
        ([∗list] k ∈ Ks', Fs.osNames (L := L) k (.except []) (DFrac.own 1) (Fs.namesOf V k (.except []))) ⊢
          [∗list] b ∈ b :: bs, dirClaimAt (hG := ⟨G, L⟩) b (Fs.namesOf V j (.only [b])) := by
      intro Ks' hK' hnd
      iintro Hall
      iapply BigSepL.bigSepL_cons.2
      isplitr
      · unfold dirClaimAt; iright; ipureintro; intro J hJ; rw [srv_namesOf_cur] at hJ; exact hnd J hJ
      iapply srv_dirClaims_gen L V j bs Ks' hbs'.2 huniq hK' $$ Hall
    have hK0 : ∀ b' ∈ bs, ∀ J, V.now.entry j b' = some (.dir J) → J ∈ Ks :=
      fun b' hb' => hK b' (List.mem_cons_of_mem _ hb')
    cases he : V.now.entry j b with
    | none => exact hrest Ks hK0 (fun J hJ => by rw [he] at hJ; cases hJ)
    | some n =>
      cases n with
      | file i => exact hrest Ks hK0 (fun J hJ => by rw [he] at hJ; cases hJ)
      | dir J =>
        have hJ : J ∈ Ks := hK b (List.mem_cons_self ..) J he
        have hK' : ∀ b' ∈ bs, ∀ J', V.now.entry j b' = some (.dir J') → J' ∈ Ks.erase J := by
          intro b' hb' J' hJ'
          have hne : J' ≠ J := by
            rintro rfl
            have := (huniq j b' j b _ hJ' he).2
            subst this
            exact hbs'.1 hb'
          exact (List.mem_erase_of_ne hne).2 (hK0 b' hb' J' hJ')
        iintro Hall
        icases (BigSepL.bigSepL_perm (List.perm_cons_erase hJ)).1 $$ Hall with Hall
        icases BigSepL.bigSepL_cons.1 $$ Hall with ⟨HJ, Hall⟩
        iapply BigSepL.bigSepL_cons.2
        isplitl [HJ]
        · unfold dirClaimAt
          ileft
          iexists J, Fs.namesOf V J (.except [])
          iframe HJ
          ipureintro; rw [srv_namesOf_cur]; exact he
        iapply srv_dirClaims_gen L V j bs (Ks.erase J) hbs'.2 huniq hK' $$ Hall

/-- `srv_dirClaims_gen` at the root `j`'s other directories (`srvCrash`, `Start`): a directory `J` at a name
of `j` is in the tree and is not the root `j` (no entry names a root). -/
theorem srv_dirClaims (L : GooseLocalGS GF) (R : Fs.Roots) (V : Fs.Hist) (dir : GoString) (j : Fs.Ino)
    (bs : List GoString) (hbs : bs.Nodup) (hwf : Fs.TreeWf R V.now) (hroot : (dir, j) ∈ R) :
    ([∗list] k ∈ (Fs.dirsOf V).erase j,
        Fs.osNames (L := L) k (.except []) (DFrac.own 1) (Fs.namesOf V k (.except []))) ⊢
      [∗list] b ∈ bs, dirClaimAt (hG := ⟨G, L⟩) b (Fs.namesOf V j (.only [b])) := by
  refine srv_dirClaims_gen L V j bs _ hbs hwf.2.2.2.2 (fun b _ J he => ?_)
  have hJm : J ∈ V.now := (hwf.2.2.1 j b _ he).2 J (by simp [Fs.Node.dirIno])
  have hne : J ≠ j := by
    intro e; rw [e] at he; exact hwf.2.2.2.1 j b j he dir hroot
  have hmem : J ∈ Fs.dirsOf V := by
    show J ∈ (GMap.toList V.now).map (·.1)
    cases hl : V.now !! J with
    | none => have := (GMap.mem_iff _ _).1 hJm; rw [hl] at this; cases this
    | some d => exact List.mem_map.2 ⟨(J, d), (GMap.mem_toList _ _ _).2 hl, rfl⟩
  exact (List.mem_erase_of_ne hne).2 hmem

/-- The root `dir`'s path at the new generation: the root itself, no component. -/
theorem osPathS_root (L : GooseLocalGS GF) (R : Fs.Roots) (dir : GoString) (dq : DFrac) (j : Fs.Ino)
    (hR : Fs.RootsOk R) (hr : (dir, j) ∈ R) : ⊢ Fs.osPathS (L := L) R dir dq j := by
  unfold Fs.osPathS
  iexists dir, j, []
  isplitr
  · ipureintro
    refine ⟨hR, hr, ?_, ?_⟩
    · intro c hc; simp at hc
    · simp [joinPath]
  unfold Fs.osSpine; ipureintro; rfl

/-- **The crash** (`srvCrash.law`), with bbolt's crash law for a crash-left database file
(`bbolt.fileHoldsMDurCI_crash`, exported by `ApiCrash`). The kept
credit strips the later off the live server; its phase crashes (`srvPhase_crash`) to the data of
`j'` commits; the log is truncated there (`logCtx_crash`); the new tree's invariants
(`crashRest_treeS'`) give the directory's claims on `db` (halved), `snap` and `db.tmp`
(`srv_osNames_split_only`), with `J`'s whole claim if `snap` or `db.tmp` holds a directory `J` (`srv_dirClaims`,
from the new tree's claims: nothing of the old generation), and the root's whole call permission (`osCallPerms_root`); a
fresh cell, token and key token, and the new generation's `srvCtx` in its boot phase. -/
theorem srvCrash_law_holds : srvCrash.law (GF := GF) := by
  intro Q L L' _semL _semL' V' g sn dir R dq hQ
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  iintro #Hlog #Hsrv Hdead Hlc #Hcr #Hsh Hpath %hroot #Hosi' Hr
  iunfold Fs.osPathS at Hpath
  icases Hpath with ⟨%r0, %j0, %cs, %hp, -⟩
  have hR : Fs.RootsOk R := hp.1
  -- the live server, out of `srvCtx`, closed on its crashed side
  iunfold srvCtx at Hsrv
  imod inv_acc srvN_sub_top $$ Hsrv with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  iunfold srvInv at Hi
  icases Hi with (Hl | ⟨-, Hd⟩)
  rotate_left
  · iexfalso; iunfold srvDead at Hdead Hd; iapply token_exclusive $$ Hdead Hd
  imod Hclose $$ [Hdead] with -
  · inext; unfold srvInv; iright; iframe Hcr Hdead
  iunfold srvLive at Hl
  icases Hl with ⟨%evs, %δ, %c, Hg, -, Hp⟩
  imod logCtx_dur_le ⊤ CoPset.subseteq_top g evs δ $$ Hlog Hg with ⟨Hg, %hδ⟩
  -- the phase's crash, then the log's
  imod srvPhase_crash Q L L' hQ V' R sn.dir evs δ c hδ $$ Hsh Hp Hr with ⟨%j', %Dx, %hj, Hnew, Hr⟩
  imod logCtx_crash ⊤ CoPset.subseteq_top g evs δ j' hj.1 hj.2.1 $$ Hlog Hg with Hg
  -- the new tree
  imod Fs.crashRest_treeWf' Q L L' Dx false V' R ⊤ CoPset.subseteq_top $$ Hsh Hr with ⟨%htwf, Hr⟩
  imod Fs.crashRest_treeS' Q L L' Dx V' R ⊤ CoPset.subseteq_top $$ Hsh Hr with ⟨%hV2, Hosh, Hr⟩
  iunfold Fs.osShared at Hosh
  icases Hosh with ⟨#Hsh', -, Hperms, -, Hall⟩
  have hmem : sn.dir ∈ Fs.dirsOf V' := by
    have hj := htwf.1 sn.dir (.root dir sn.dir hroot)
    show sn.dir ∈ (GMap.toList V'.now).map (·.1)
    cases he : V'.now !! sn.dir with
    | none => have := (GMap.mem_iff _ _).1 hj; rw [he] at this; cases this
    | some d => exact List.mem_map.2 ⟨(sn.dir, d), (GMap.mem_toList _ _ _).2 he, rfl⟩
  icases (BigSepL.bigSepL_perm (List.perm_cons_erase hmem)).1 $$ Hall with Hall
  icases BigSepL.bigSepL_cons.1 $$ Hall with ⟨Hj, Hall⟩
  ihave Hds := srv_dirClaims L' R V' dir sn.dir [snapName, tmpName] (by unfold snapName tmpName; decide) htwf hroot
    $$ Hall
  icases BigSepL.bigSepL_cons.1 $$ Hds with ⟨Hsd, Hds⟩
  icases BigSepL.bigSepL_cons.1 $$ Hds with ⟨Htd, -⟩
  imod srv_osNames_split_only L' R V' sn.dir ⊤ CoPset.subseteq_top [dbName, snapName, tmpName] []
    srvNames_nodup (by simp) $$ Hsh' Hj with ⟨-, Hl⟩
  icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨Hdb, Hl⟩
  icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨Hsn, Hl⟩
  icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨Htm, -⟩
  have hfr := Fs.osNames_frac (L := L') sn.dir (.only [dbName]) (1 : Qp).half (1 : Qp).half
    (Fs.namesOf V' sn.dir (.only [dbName]))
  rw [Qp.half_add_half] at hfr
  icases hfr.1 $$ Hdb with ⟨Hdb1, Hdb2⟩
  icases Fs.osCallPerms_root (L := L') R dir sn.dir hR hroot $$ Hperms with ⟨Hcp, -⟩
  ihave Hlb0 := Fs.osCommitLb_zero (L := L')
  imod Hlb0 with #Hlb0
  -- the new generation's cell, token and invariant
  imod (ghostVar_alloc (GF := GF)
    (SrvCell.boot (durPre evs j') (Fs.namesOf V' sn.dir (.only [dbName])))) with ⟨%γc, Hcell⟩
  icases (ghostVar_split_half γc 1 _).1 $$ Hcell with ⟨Hc1, Hc2⟩
  imod (token_alloc (GF := GF)) with ⟨%γd, Hd⟩
  imod (ghostVar_alloc (GF := GF) false) with ⟨%γk, Hkey⟩
  imod inv_alloc srvN ⊤ (srvInv (hG := ⟨G, L'⟩) (g + 1) ⟨γc, γd, sn.dir, γk⟩) $$ [Hg Hc1 Hdb1 Hnew] with #Hinv
  · inext
    unfold srvInv
    ileft
    unfold srvLive
    iexists durPre evs j', j', SrvCell.boot (durPre evs j') (Fs.namesOf V' sn.dir (.only [dbName]))
    iframe Hg
    isplitl [Hc1]
    · unfold srvCell; iexact Hc1
    unfold srvPhase
    isplitr
    · ipureintro
      refine ⟨rfl, (nCommits_durPre evs j' hj.2.1).symm, fun J => ?_⟩
      rw [srv_namesOf_cur]; exact hj.2.2 J
    isplitl [Hdb1]
    · unfold dbClaim; iexact Hdb1
    isplitr
    · unfold dbNameCrash
      iexists 0, []
      iframe Hlb0
      isplitr
      · iapply BigSepL.bigSepL_nil.2; iempintro
      ipureintro
      intro K _
      rw [srv_namesOf_nil_valAfter V' hV2, srv_namesOf_cur]
    rw [stEnd_durPre]
    iapply newDb_open L' V' sn.dir (stOf evs j') $$ Hnew
  imodintro
  iexists ⟨γc, γd, sn.dir, γk⟩, Dx
  isplitr
  · ipureintro; rfl
  isplitr
  · unfold srvCtx; iexact Hinv
  isplitl [Hc2 Hdb2 Hsn Htm Hcp Hsd Htd Hkey]
  · unfold srvBoot
    iexists durPre evs j', Fs.namesOf V' sn.dir (.only [dbName]), R, dq,
      Fs.namesOf V' sn.dir (.only [snapName]), Fs.namesOf V' sn.dir (.only [tmpName])
    isplitl [Hc2]
    · unfold srvCell; iexact Hc2
    iframe Hosi' Hsh' Hcp Hsn Htm Hsd Htd Hkey
    isplitr
    · iapply osPathS_root L' R dir dq sn.dir hR hroot
    isplitr
    · ipureintro; exact hroot
    unfold dbClaim; iexact Hdb2
  isplitl [Hd]
  · unfold srvDead; iexact Hd
  iframe Hsh' Hr
  iapply osPathS_root L' R dir dq sn.dir hR hroot

end crash

end bbolt_etcdapi
end EtcdGrove
end Perennial
