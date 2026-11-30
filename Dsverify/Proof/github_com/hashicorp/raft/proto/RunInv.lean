/-
`proto` — two facts of a run that `PInv` does not give (#68 H2b, helper fx, 2026-11-30): the fixed
configuration of a deployment that never changes membership (`FixedCfg`), and the leader's own
acknowledgement of its whole log once it has left its term (`LeaderSelfAck`). `gprot`'s invariant keeps
both (`gprot.GX`: the first only when its run fixes the configuration, `GNames.cfgFixed`); here, their
preservation by the steps that can break them.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.proto.Kinds

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace github_com.hashicorp.raft
namespace proto

/-- **A fixed configuration**: every server is a voter of the bootstrap configuration, and no leader log
holds a configuration entry past index 1 (no `leaderAppendCfg` step was taken). With it, the
configuration a commitment of any term counts is the bootstrap one at index 1. -/
def FixedCfg (σ : PState) : Prop :=
  (∀ j ∈ σ.srvs, j ∈ σ.cv σ.g.data) ∧ ∀ T k e, ent (σ.llog T) k = some e → e.kind = kConfig → k = 1

/-- **A leader that left its term acknowledged its whole leader log** (past its election part). -/
def LeaderSelfAck (σ : PState) : Prop :=
  ∀ T ℓ, σ.leader T = some ℓ → T < σ.term ℓ → σ.len0 T < (σ.llog T).length →
    σ.acked ℓ T (σ.llog T).length

/-- Server `i`, if it leads its current term, acknowledged its whole leader log (what a term step of `i`
needs to keep `LeaderSelfAck`; `gprot.setTerm_upd` and `electTerm_upd` take the ack first). -/
def SelfAcked (σ : PState) (i : SID) : Prop :=
  σ.leader (σ.term i) = some i → σ.acked i (σ.term i) (σ.llog (σ.term i)).length

/-- A leader's term reaches every term it leads. -/
theorem leader_le_term {σ : PState} (hP : PInv σ) {T : Nat} {ℓ : SID} (hl : σ.leader T = some ℓ) :
    T ≤ σ.term ℓ := by
  obtain ⟨-, hLead, -, -, hVotes, -⟩ := hP
  obtain ⟨_, _, _, _, _, _, _, hcand, _⟩ := hLead.1 T ℓ hl
  exact (hVotes.2.2 ℓ T _ hcand).2.2.1

/-! ## `LeaderSelfAck` -/

/-- A step that moves no leader, leader log, election length or term, and only adds acks. -/
theorem lsa_frame {σ σ' : PState} (h : LeaderSelfAck σ) (hl : σ'.leader = σ.leader) (hll : σ'.llog = σ.llog)
    (hl0 : σ'.len0 = σ.len0) (ht : ∀ j, σ'.term j = σ.term j)
    (hack : ∀ j T m, σ.acked j T m → σ'.acked j T m) : LeaderSelfAck σ' := by
  intro T ℓ h1 h2 h3
  rw [hl] at h1; rw [ht] at h2; rw [hll, hl0] at h3; rw [hll]
  exact hack _ _ _ (h T ℓ h1 h2 h3)

/-- A term step of `i` (its term raised, nothing else of the history moved), `i` self-acked. -/
theorem lsa_term {σ σ' : PState} (hP : PInv σ) (h : LeaderSelfAck σ) (i : SID) (hsa : SelfAcked σ i)
    (hl : σ'.leader = σ.leader) (hll : σ'.llog = σ.llog) (hl0 : σ'.len0 = σ.len0)
    (ht : ∀ j, j ≠ i → σ'.term j = σ.term j)
    (hack : ∀ j T m, σ.acked j T m → σ'.acked j T m) : LeaderSelfAck σ' := by
  intro T ℓ h1 h2 h3
  rw [hl] at h1; rw [hll, hl0] at h3; rw [hll]
  apply hack
  by_cases hℓ : ℓ = i
  · subst hℓ
    have hle := leader_le_term hP h1
    rcases Nat.lt_or_ge T (σ.term ℓ) with hlt | hge
    · exact h T ℓ h1 hlt h3
    · have hT : T = σ.term ℓ := by omega
      subst hT
      exact hsa h1
  · rw [ht ℓ hℓ] at h2
    exact h T ℓ h1 h2 h3

theorem lsa_becomeLeader {σ : PState} (h : LeaderSelfAck σ) (c : SID) : LeaderSelfAck (becomeLeader σ c) := by
  unfold becomeLeader
  dsimp only
  split
  · intro T ℓ h1 h2 h3
    simp only [updT] at h1 h3 ⊢
    by_cases hT : T = σ.term c
    · subst hT
      simp only [ite_true] at h1
      cases h1
      exact absurd h2 (Nat.lt_irrefl _)
    · simp only [hT, ite_false] at h1 h3 ⊢
      exact h T ℓ h1 h2 h3
  · exact h

/-- A leader's append to its own current term's log (`leaderAppend`, `leaderAppendCfg`). -/
theorem lsa_leaderAppend {σ : PState} (h : LeaderSelfAck σ) (i : SID) (es : RLog)
    (hl : σ.leader (σ.term i) = some i) : LeaderSelfAck (leaderAppend σ i es) := by
  intro T ℓ h1 h2 h3
  change σ.leader T = some ℓ at h1
  have ht : (leaderAppend σ i es).term ℓ = σ.term ℓ := by
    show (upd σ.srv i _ ℓ).term = (σ.srv ℓ).term
    unfold upd; split
    · rename_i he; subst he; rfl
    · rfl
  rw [ht] at h2
  by_cases hT : T = σ.term i
  · subst hT
    rw [hl] at h1
    cases h1
    exact absurd h2 (Nat.lt_irrefl _)
  · have hll : (leaderAppend σ i es).llog T = σ.llog T := by
      show updT σ.llog (σ.term i) _ T = σ.llog T
      simp [updT, hT]
    change σ.len0 T < ((leaderAppend σ i es).llog T).length at h3
    rw [hll] at h3 ⊢
    exact h T ℓ h1 h2 h3

/-! ## `FixedCfg` -/

/-- A step that moves no leader log (and no parameter). -/
theorem fixed_frame {σ σ' : PState} (h : FixedCfg σ) (hs : σ'.srvs = σ.srvs) (hg : σ'.g = σ.g)
    (hcv : σ'.cv = σ.cv) (hll : σ'.llog = σ.llog) : FixedCfg σ' := by
  refine ⟨fun j hj => ?_, fun T k e he hk => ?_⟩
  · rw [hcv, hg]; rw [hs] at hj; exact h.1 j hj
  · rw [hll] at he; exact h.2 T k e he hk

theorem fixed_becomeLeader {σ : PState} (hP : PInv σ) (h : FixedCfg σ) (c : SID) (hc : c ∈ σ.srvs) :
    FixedCfg (becomeLeader σ c) := by
  unfold becomeLeader
  dsimp only
  split
  · refine ⟨h.1, fun T k e he hk => ?_⟩
    simp only [updT] at he
    split at he
    · have hkl := ent_le_length he
      have hlm := (hP.2.2.1.1 c hc).1 k hkl.1 hkl.2
      rw [agree_ent hlm (Nat.le_refl k)] at he
      exact h.2 _ k e he hk
    · exact h.2 T k e he hk
  · exact h

theorem fixed_leaderAppend {σ : PState} (hP : PInv σ) (h : FixedCfg σ) (i : SID) (es : RLog)
    (hi : i ∈ σ.srvs) (hl : σ.leader (σ.term i) = some i) (hes : ∀ e ∈ es, e.kind ≠ kConfig) :
    FixedCfg (leaderAppend σ i es) := by
  refine ⟨h.1, fun T k e he hk => ?_⟩
  change ent (updT σ.llog (σ.term i) (σ.log i ++ es) T) k = some e at he
  simp only [updT] at he
  split at he
  · rename_i hT
    have hLL := leader_log σ i hP hi hl
    by_cases hkl : k ≤ (σ.log i).length
    · rw [ent_append_left _ _ _ hkl, hLL] at he
      exact h.2 _ k e he hk
    · rw [ent_append_right _ _ _ (by omega)] at he
      unfold ent at he
      split at he
      · cases he
      · exact absurd hk (hes e (List.mem_of_getElem? he))
  · exact h.2 T k e he hk

/-! ## The bootstrapped protocol -/

theorem lsa_init (srvs : List SID) (g : Entry) (cv : List w8 → List SID) : LeaderSelfAck (init srvs g cv) := by
  intro T ℓ h; cases h

theorem fixed_init (srvs : List SID) (g : Entry) (cv : List w8 → List SID) (h : ∀ j ∈ srvs, j ∈ cv g.data) :
    FixedCfg (init srvs g cv) := by
  refine ⟨h, fun T k e he hk => ?_⟩
  change ent (if T = 1 then [g] else []) k = some e at he
  split at he
  · unfold ent at he
    split at he
    · cases he
    · match k with
      | 0 => contradiction
      | 1 => rfl
      | k + 2 => simp at he
  · unfold ent at he; split at he <;> simp at he

end proto
end github_com.hashicorp.raft
end Perennial
