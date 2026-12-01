/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ae).
-/
/-
`gprot` — **a valid AppendEntries, read against the protocol state** (`notes/hraft-antithesis-h2-refinement.md`
§8, "Helper ae"): from `aeValid`, a lower bound `σ` of the protocol state (`psLb`, with `GInv`) of which the
request is valid (`AEok`), and the request's numbers below `2^62` (its term a leader's, at most `maxT`; its
indexes within the leader log, at most `maxI`; its terms at most its term): what a report of the request (whose
fields are Go `int`s) needs to equal the checker's values. With a durable lower bound of the sender, the same
`σ` has it.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.gprot.Lc
public import Dsverify.Proof.github_com.hashicorp.raft.gprot.Lb

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace github_com.hashicorp.raft
namespace gprot

open proto

/-! ## Pure facts -/

/-- **An entry of a leader log has a term at most the leader's** (`ILeaders`: the election part's terms are
below `T`, the rest are `T`). -/
theorem llog_term_le (σ : PState) (hP : PInv σ) (T : Nat) (hl : σ.leader T ≠ none) (k : Nat) (e : Entry)
    (he : ent (σ.llog T) k = some e) : e.term ≤ T := by
  obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.mp hl
  obtain ⟨_, _, _, _, _, hlt, heq, _⟩ := hP.2.1.1 T ℓ hℓ
  by_cases hk : σ.len0 T < k
  · exact Nat.le_of_eq (heq k e hk he)
  · have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp [ent] at he
      · exact h0
    have := hlt k hk1 (by omega)
    simp only [termAt, he] at this
    omega

theorem llog_termAt_le (σ : PState) (hP : PInv σ) (T : Nat) (hl : σ.leader T ≠ none) (k : Nat) :
    termAt (σ.llog T) k ≤ T := by
  unfold termAt
  split
  · rename_i e he; exact llog_term_le σ hP T hl k e he
  · exact Nat.zero_le _

/-- **A valid request's numbers** (`AEok`): its term at most `maxT`, its indexes at most `maxI`, its terms at
most its term. -/
theorem AEok_bounds (σ : PState) (hP : PInv σ) (T prev pt : Nat) (ents : RLog) (lci : Nat)
    (h : AEok σ T prev pt ents lci) :
    T ≤ σ.maxT ∧ prev + ents.length ≤ σ.maxI ∧ pt ≤ T ∧ lci ≤ σ.maxI ∧ ∀ e ∈ ents, e.term ≤ T := by
  obtain ⟨hl, hlen, hp0, hp1, hents, hc⟩ := h
  have hmax := hP.2.2.2.2.2.2.2.2.2.2.1.2.1 T
  refine ⟨leader_le_maxT σ T hP hl, by omega, ?_, ?_, ?_⟩
  · by_cases h0 : prev = 0
    · rw [hp0 h0]; exact Nat.zero_le _
    · rw [← hp1 (by omega)]; exact llog_termAt_le σ hP T hl prev
  · rcases hc with h0 | ⟨⟨T', k', p', -, -, -, hag⟩, -⟩
    · omega
    · exact Nat.le_trans hag.1 hmax
  · intro e he
    rw [hents] at he
    have he' : e ∈ σ.llog T := List.mem_of_mem_drop (List.mem_of_mem_take he)
    obtain ⟨n, hn, hne⟩ := List.getElem_of_mem he'
    apply llog_term_le σ hP T hl (n + 1) e
    simp only [ent, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem hn, hne]

/-- The numbers of a valid request, below `2^62` (given `maxT + maxI` below it, the receipts). -/
def AeBnd (T prev pt : Nat) (ents : RLog) (lci : Nat) : Prop :=
  T < 2 ^ 62 ∧ prev < 2 ^ 62 ∧ pt < 2 ^ 62 ∧ lci < 2 ^ 62 ∧ ∀ e ∈ ents, e.term < 2 ^ 62

section ae
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]
variable (γ : GNames)

/-- **A valid request, against the protocol state**: a lower bound `σ` (with `GInv`) of which the request is
valid, and its numbers below `2^62`. -/
theorem aeValid_get (E : CoPset) (hE : ↑gprotN ⊆ E) (T prev pt : Nat) (ents : RLog) (lci : Nat) :
    Inv (GF := GF) γ ∗ aeValid γ T prev pt ents lci ⊢
      |={E}=> ∃ σ : PState, ⌜GInv γ σ ∧ AEok σ T prev pt ents lci ∧ AeBnd T prev pt ents lci⌝ ∗ psLb γ σ := by
  apply Inv_read γ E hE
  intro σ
  iintro ⟨Hb, #Hv⟩
  ihave ⟨Hb, #Hlb⟩ := InvBody_psLb γ σ $$ Hb
  unfold InvBody
  icases Hb with ⟨%hg, Hh, Hs, Hr, Hcc⟩
  ihave ⟨Hh, %hae⟩ := H_AEok γ σ T prev pt ents lci $$ [Hh Hv]
  · iframe Hh Hv
  ihave ⟨Hr, %hb⟩ := receipt_bound _ $$ Hr
  isplitl [Hh Hs Hr Hcc]
  · iframe; ipureintro; exact hg
  iexists σ
  iframe Hlb
  ipureintro
  obtain ⟨h1, h2, h3, h4, h5⟩ := AEok_bounds σ hg.1 T prev pt ents lci hae
  refine ⟨hg, hae, by omega, by omega, by omega, by omega, fun e he => ?_⟩
  have := h5 e he
  omega

/-- **The same, at the request's sender's send** (`i` the leader of `T`, sending to the server `j`, with a
durable lower bound `d` of `i`, or `d = 0`): the lower bound `σ` has `i` as the leader of `T` (a server), `j` among
its servers and `d` within `i`'s durable prefix. -/
theorem aeValid_get_send (E : CoPset) (hE : ↑gprotN ⊆ E) (T prev pt : Nat) (ents : RLog) (lci : Nat)
    (i j : SID) (d : Nat) :
    Inv (GF := GF) γ ∗ aeValid γ T prev pt ents lci ∗ leaderIs γ T i ∗ isSrv γ j ∗ (⌜d = 0⌝ ∨ durLb γ i d) ⊢
      |={E}=> ∃ σ : PState, ⌜GInv γ σ ∧ AEok σ T prev pt ents lci ∧ AeBnd T prev pt ents lci ∧
        σ.leader T = some i ∧ i ∈ σ.srvs ∧ j ∈ σ.srvs ∧ d ≤ (σ.srv i).dur.1⌝ ∗ psLb γ σ := by
  apply Inv_read γ E hE
  intro σ
  iintro ⟨Hb, #Hv, #Hl, #Hj, #Hd⟩
  ihave ⟨Hb, #Hlb⟩ := InvBody_psLb γ σ $$ Hb
  unfold InvBody
  icases Hb with ⟨%hg, Hh, Hs, Hr, Hcc⟩
  ihave ⟨Hh, %hae⟩ := H_AEok γ σ T prev pt ents lci $$ [Hh Hv]
  · iframe Hh Hv
  ihave ⟨Hh, %hl⟩ := H_leader_lookup γ σ T i $$ [Hh]
  · isplitl [Hh]; iexact Hh; iexact Hl
  unfold isSrv
  ihave ⟨Hh, %hvj⟩ := H_voter_lookup γ σ j $$ [Hh]
  · isplitl [Hh]; iexact Hh; iexact Hj
  have hv : i ∈ σ.srvs := (hg.1.2.1.1 T i hl).1
  have hi : i ∈ γ.srvs := by rw [← hg.2.1]; exact hv
  ihave ⟨Hs, %hx⟩ : iprop(([∗list] i ∈ γ.srvs, srvG γ i (σ.srv i)) ∗ ⌜d ≤ (σ.srv i).dur.1⌝) $$ [Hs]
  · icases Hd with (%h0 | #Hd)
    · iframe Hs; ipureintro; omega
    ihave ⟨Hi, Hcl⟩ := srvs_peek γ σ i hi $$ Hs
    ihave ⟨Hi, %hx⟩ := srvG_dur_lb γ i (σ.srv i) d $$ [Hi]
    · isplitl [Hi]; iexact Hi; iexact Hd
    ihave Hs := Hcl $$ Hi
    iframe Hs; ipureintro; exact hx
  ihave ⟨Hr, %hb⟩ := receipt_bound _ $$ Hr
  isplitl [Hh Hs Hr Hcc]
  · iframe; ipureintro; exact hg
  iexists σ
  iframe Hlb
  ipureintro
  obtain ⟨h1, h2, h3, h4, h5⟩ := AEok_bounds σ hg.1 T prev pt ents lci hae
  refine ⟨hg, hae, ⟨by omega, by omega, by omega, by omega, fun e he => ?_⟩, hl, hv, hvj, hx⟩
  have := h5 e he
  omega

end ae

section lead
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable (γ : GNames)

/-- (#68 H2b, helper mx) **A leader's term reaches the term it leads** (`leader_le_term`), as a lower bound of its
term. -/
theorem leaderIs_termLb (E : CoPset) (hE : ↑gprotN ⊆ E) (T : Nat) (ℓ : SID) :
    Inv (GF := GF) γ ∗ leaderIs γ T ℓ ⊢ |={E}=> termLb γ ℓ T := by
  apply Inv_read γ E hE
  intro σ
  iintro ⟨Hb, #Hl⟩
  unfold InvBody
  icases Hb with ⟨%hg, Hh, Hs, Hr, Hcc⟩
  ihave ⟨Hh, %hl⟩ := H_leader_lookup γ σ T ℓ $$ [Hh]
  · isplitl [Hh]; iexact Hh; iexact Hl
  have hv : ℓ ∈ σ.srvs := (hg.1.2.1.1 T ℓ hl).1
  have hi : ℓ ∈ γ.srvs := by rw [← hg.2.1]; exact hv
  ihave ⟨Hi, Hcl⟩ := srvs_peek γ σ ℓ hi $$ Hs
  ihave ⟨Hi, #Ht⟩ := srvG_term_get_lb γ ℓ (σ.srv ℓ) $$ Hi
  ihave Hs := Hcl $$ Hi
  isplitl [Hh Hs Hr Hcc]
  · iframe; ipureintro; exact hg
  have hle : termLb (GF := GF) γ ℓ (σ.srv ℓ).term ⊢ termLb γ ℓ T := by
    unfold termLb
    iintro #H
    iapply monoNatLbOwn_le T (show T ≤ (σ.srv ℓ).term from leader_le_term hg.1 hl) $$ H
  iapply hle $$ Ht

/-- (#68 H2b, helper mx) **A leader commit's facts, against the protocol state** (with the configuration fixed): a
state `σ` later than `σ0` in which `i` leads `T`, past the election-time log `n0 < c`, the commit recorded, and the
quorum `Q` of the configuration entry at `p` servers, a majority of them (the configuration is the bootstrap one,
which has every server). -/
theorem ledCommit_get (E : CoPset) (hE : ↑gprotN ⊆ E) (σ0 : PState) (i : SID) (T c n0 k pc p : Nat) (e : Entry)
    (Q : List SID) (hn0 : n0 < c) (he : e.kind = kConfig) (hQ : isQuorumOf (γ.cv e.data) Q)
    (hfx : γ.cfgFixed = true) :
    Inv (GF := GF) γ ∗ psLb γ σ0 ∗ leaderIs γ T i ∗ len0Is γ T n0 ∗ commitIs γ T k pc ∗ llogIdx γ T p e ⊢
      |={E}=> ∃ σ : PState, ⌜GInv γ σ ∧ GrowsH σ0 σ ∧ σ.leader T = some i ∧ σ.len0 T < c ∧ σ.commits T k pc ∧
        (∀ j ∈ Q, j ∈ σ.srvs) ∧ σ.srvs.length < 2 * Q.length⌝ ∗ psLb γ σ := by
  apply Inv_read γ E hE
  intro σ
  iintro ⟨Hb, #H0, #Hl, #Hn, #Hc, #He⟩
  ihave ⟨Hb, %hgr⟩ := InvBody_psLb_le γ σ0 σ $$ [Hb H0]
  · iframe Hb H0
  ihave ⟨Hb, #Hlb⟩ := InvBody_psLb γ σ $$ Hb
  unfold InvBody
  icases Hb with ⟨%hg, Hh, Hs, Hr, Hcc⟩
  ihave ⟨Hh, %hl⟩ := H_leader_lookup γ σ T i $$ [Hh]
  · isplitl [Hh]; iexact Hh; iexact Hl
  ihave ⟨Hh, %hn⟩ := H_len0_lookup γ σ T n0 $$ [Hh]
  · isplitl [Hh]; iexact Hh; iexact Hn
  ihave ⟨Hh, %hc⟩ := H_commit_lookup γ σ T k pc $$ [Hh]
  · isplitl [Hh]; iexact Hh; iexact Hc
  ihave ⟨Hh, %hent⟩ := H_llog_lookup γ σ T p e $$ [Hh]
  · isplitl [Hh]; iexact Hh; iexact He
  isplitl [Hh Hs Hr Hcc]
  · iframe; ipureintro; exact hg
  iexists σ
  iframe Hlb
  ipureintro
  have hcv : σ.cv = γ.cv := hg.2.2.2.1
  have hlen0 : σ.len0 T = n0 := by
    unfold len0F at hn
    rw [if_pos (Or.inl (by rw [hl]; simp))] at hn
    exact Option.some.inj hn
  have hval : cfgValid σ.srvs (σ.cv e.data) := hg.1.2.2.1.2.2.2.2 T p e hent he
  have hfix : FixedCfg σ := hg.2.2.2.2.2.2.1 hfx
  have hp1 : p = 1 := hfix.2 T p e hent he
  subst hp1
  have heg : e = σ.g := by
    have h1 := (hg.1.2.1.1 T i hl).2.2.2.2.1
    rw [hent] at h1
    exact Option.some.inj h1
  obtain ⟨hQnd, hQsub, hQlen⟩ := hQ
  rw [← hcv] at hQsub hQlen
  obtain ⟨-, hVnd, hVsub⟩ := hval
  have hsub : σ.srvs ⊆ σ.cv e.data := by
    intro j hj; rw [heg]; exact hfix.1 j hj
  have hle : σ.srvs.length ≤ (σ.cv e.data).length :=
    (List.subperm_of_subset hg.1.1.2.2.1 hsub).length_le
  exact ⟨hg, hgr, hl, by omega, hc, fun j hj => hVsub j (hQsub j hj), by omega⟩

/-- (#68 H2b, helper ev) **A quorum of the configuration of a leader log's prefix, under a fixed configuration**
(`FixedCfg`): the configuration is the genesis', so the quorum is among the servers and a majority of them. -/
theorem fixed_quorum_pre (σ : PState) (hP : PInv σ) (hF : FixedCfg σ) (T : Nat) (L : RLog) (G : List SID)
    (hL : ∀ (k : Nat) (e : Entry), L[k]? = some e → ent (σ.llog T) (k + 1) = some e)
    (hQ : isQuorumOf (cfgOfC σ.cv L) G) : (∀ j ∈ G, j ∈ σ.srvs) ∧ σ.srvs.length < 2 * G.length := by
  obtain ⟨hGnd, hGsub, hGlen⟩ := hQ
  obtain ⟨-, hor, -⟩ := lastCfgIdx_spec L
  have hne : cfgOfC σ.cv L ≠ [] := by
    intro h0; rw [h0] at hGsub hGlen
    cases G with
    | nil => simp at hGlen
    | cons x _ => exact absurd (hGsub x List.mem_cons_self) (by simp)
  rcases hor with h0 | ⟨e, he, hk⟩
  · exfalso; apply hne; unfold cfgOfC cfgAtC; rw [h0]; simp [ent]
  have hp1 : 1 ≤ lastCfgIdx L := by
    rcases Nat.eq_zero_or_pos (lastCfgIdx L) with h | h
    · rw [h] at he; simp [ent] at he
    · exact h
  have hLe : L[lastCfgIdx L - 1]? = some e := by
    have := he; simp only [ent, Nat.ne_of_gt hp1, ↓reduceIte] at this; exact this
  have hent := hL _ e hLe
  rw [Nat.sub_add_cancel hp1] at hent
  have hp : lastCfgIdx L = 1 := hF.2 T _ e hent hk
  rw [hp] at hent
  have hlen : 1 ≤ (σ.llog T).length := by
    have h1 := hent; simp only [ent, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self] at h1
    obtain ⟨h2, -⟩ := List.getElem?_eq_some_iff.1 h1
    omega
  have hg : ent (σ.llog T) 1 = some σ.g := proto.ent_one_g hP.1 hP.2.1 (hP.2.2.1.2.1 T) hlen
  have heg : e = σ.g := by rw [hent] at hg; exact Option.some.inj hg
  have hcfg : cfgOfC σ.cv L = σ.cv σ.g.data := by
    unfold cfgOfC cfgAtC; rw [he, heg]
  rw [hcfg] at hGsub hGlen
  obtain ⟨-, -, hVsub⟩ := hP.1.2.2.2.1
  have hle : σ.srvs.length ≤ (σ.cv σ.g.data).length :=
    (List.subperm_of_subset hP.1.2.2.1 (fun j hj => hF.1 j hj)).length_le
  exact ⟨fun j hj => hVsub j (hGsub j hj), by omega⟩

/-- (#68 H2b, helper ev) **A quorum of the configuration of a log the leader logs know** (`llogPre`), under a fixed
configuration: among the servers, and a majority of them (a pre-election's tally, `core.pvQuorum`). -/
theorem llogPre_fixed_quorum (E : CoPset) (hE : ↑gprotN ⊆ E) (T : Nat) (L : RLog) (G : List SID)
    (hQ : isQuorumOf (cfgOfC γ.cv L) G) (hfx : γ.cfgFixed = true) :
    Inv (GF := GF) γ ∗ llogPre γ T L ⊢ |={E}=> ⌜(∀ j ∈ G, j ∈ γ.srvs) ∧ γ.srvs.length < 2 * G.length⌝ := by
  unfold llogPre
  apply Inv_read γ E hE
  intro σ
  iintro ⟨Hb, Hp⟩
  unfold InvBody
  icases Hb with ⟨%hg, Hh, Hs, Hr, Hcc⟩
  ihave ⟨Hh, %hL⟩ := H_llog_lookup_list γ σ T L (fun j => j + 1) $$ [Hh Hp]
  · iframe
  isplitl [Hh Hs Hr Hcc]
  · iframe; ipureintro; exact hg
  ipureintro
  have hcv : σ.cv = γ.cv := hg.2.2.2.1
  have hsr : σ.srvs = γ.srvs := hg.2.1
  rw [← hcv] at hQ
  have h := fixed_quorum_pre σ hg.1 (hg.2.2.2.2.2.2.1 hfx) T L G hL hQ
  rw [hsr] at h
  exact h

end lead

end gprot
end github_com.hashicorp.raft

end Perennial
