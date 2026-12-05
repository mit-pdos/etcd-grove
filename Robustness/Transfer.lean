/-
Lean-first (no Rocq counterpart).

# Statements under environment assumptions, from proofs over a restricted semantics

`RobustWithAssumption A …` (`Robustness/Statement.lean`) is stated over the real semantics `Real`, for
the executions every step of which satisfies the environment assumption `A`. The proofs are made over a
semantics `Filt` whose steps are the real steps the assumption allows (for the Linux file extension,
`fsSemWithS SQ Q`: its steps that satisfy `SQ`, its crashes that satisfy `Q`). `RobustWithAssumption.of_filtered`
transfers `Robust` over `Filt` to `RobustWithAssumption A` over `Real`:

* **a covered execution is one of `Filt`'s, its steps that change nothing left out**: each of its steps
  is a real step that satisfies `A`, which leaves the configuration unchanged or is a step of `Filt`
  (`hstep`; for an `EnvAssumption`, `distCrashStep_of_env` reduces it to the extension steps and the
  crashes), so the execution without its unchanging steps is one of `Filt`'s, of at most as many steps,
  to the same last configuration;
* **a step of `Filt` is a real step**: `Filt`'s extension steps are real ones (`hsub`), so a thread that
  is not stuck in `Filt` is not stuck in `Real` (`noPanics_mono`), and the conclusion `NoPanics`
  carries over;
* the initial states: `Filt`'s are at least `Real`'s (`hig`, `hil`; for the file extension the same
  initial states).

`RobustWithAssumption.of_filtered_ex` is the same for a `Filt` with steps of its own, a proof-only stall
where the assumption leaves a call no step (the file extension's `fsSemStall`, #50 7436803699): it needs only that
each of `Filt`'s extension steps from a state gives a real one from it (`noPanics_ex`); a covered step is
still one of `Filt`'s real steps, never the stall. `RobustWithAssumption.mono`: a statement under an
assumption gives it under a narrower one.

Untrusted: a proof device. Nothing here is part of a statement.
-/
module

public import Robustness.Statement

@[expose] public section

noncomputable section

namespace Perennial
namespace Robustness

open Iris.ProgramLogic

/-- The extension a name resolves to has that name. -/
theorem extNamed_name {l : List GooseExt} {n : String} {E : GooseExt} (h : extNamed l n = some E) :
    E.name = n := by
  induction l with
  | nil => simp [extNamed] at h
  | cons E' l ih =>
    simp only [extNamed] at h
    split at h
    · cases h; assumption
    · exact ih h

section transfer
variable [GooseExts] [GoGlobalContext]

/-- A head step of one semantics is one of another if its extension step, when it is one, is. -/
theorem headStep_mono_at {Sa Sb : GooseSemantics} {e : Expr} {σ : CfgState} {κ : List Observation}
    {e' : Expr} {σ' : CfgState} {efs : List Expr}
    (hext : ∀ ext op v, e = ExternalOp ext op (Val v) → efs = [] →
      @extStep _ Sa _ ext op v σ e' σ' → @extStep _ Sb _ ext op v σ e' σ')
    (h : @HeadStep _ Sa _ e σ κ e' σ' efs) : @HeadStep _ Sb _ e σ κ e' σ' efs := by
  cases h with
  | unwind hu => exact .unwind hu
  | base hu hb =>
    refine .base hu ?_
    cases hb
    case ExternalOpS hx => exact .ExternalOpS _ _ _ _ _ _ (hext _ _ _ rfl rfl hx)
    all_goals (constructor <;> assumption)

/-- A real thread step of one semantics is one of another whose extension steps include its own. -/
theorem realPrimStep_mono {Sa Sb : GooseSemantics}
    (hsub : ∀ ext op v σg e' σg', @extStep _ Sa _ ext op v σg e' σg' → @extStep _ Sb _ ext op v σg e' σg')
    {e : Expr} {σ : CfgState} {κ : List Observation} {e' : Expr} {σ' : CfgState} {efs : List Expr}
    (h : @RealPrimStep _ Sa _ e σ κ e' σ' efs) : @RealPrimStep _ Sb _ e σ κ e' σ' efs := by
  obtain ⟨hb⟩ := h
  rename_i e₁ e₂ K
  exact letI := @gooseRealEctxiLang _ Sb _
    BaseStep.ContextStep.intro (K := K) (headStep_mono_at (fun _ _ _ _ _ => hsub _ _ _ _ _ _) hb)

/-- **A thread not stuck in `Sa` is not stuck in `Sb`**, if `Sb`'s extension steps include `Sa`'s;
so `NoPanics` carries over. -/
theorem noPanics_mono {Sa Sb : GooseSemantics}
    (hsub : ∀ ext op v σg e' σg', @extStep _ Sa _ ext op v σg e' σg' → @extStep _ Sb _ ext op v σg e' σg')
    {c : DistCfg} (h : @NoPanics _ Sa _ c) : @NoPanics _ Sb _ c := by
  intro i tp σ hi e he
  obtain ⟨hns, hnp⟩ := h i tp σ hi e he
  refine ⟨?_, hnp⟩
  rcases hns with hv | ⟨κ, e', σ', efs, hp⟩
  · exact .inl hv
  · exact .inr ⟨κ, e', σ', efs, realPrimStep_mono hsub hp⟩

/-- **A covered execution reaches its last configuration in an execution of a semantics**, of at most
as many steps, if each real step satisfying the assumption leaves the configuration unchanged (it is
dropped) or is one of that semantics' steps. -/
theorem DistCrashNstepsBelowWith.to_filtered {Real Filt : GooseSemantics}
    {A : List Expr → DistCfg → DistCfg → Prop} {boots : List Expr} {T n : Nat} {c c' : DistCfg}
    {κs : List Observation}
    (hstep : ∀ (c c' : DistCfg) (κ : List Observation), @DistCrashStep _ Real _ boots c κ c' →
      A boots c c' → c' = c ∨ @DistCrashStep _ Filt _ boots c κ c')
    (h : @DistCrashNstepsBelowWith _ Real _ A boots T n c κs c') :
    ∃ (m : Nat) (κs' : List Observation), m ≤ n ∧ @DistCrashNstepsBelow _ Filt _ boots T m c κs' c' := by
  induction h with
  | refl c hc => exact ⟨0, [], Nat.le_refl _, .refl c hc⟩
  | cons hc hs ha _ ih =>
    obtain ⟨m, κs', hm, hrest⟩ := ih
    rcases hstep _ _ _ hs ha with heq | hf
    · subst heq
      exact ⟨m, κs', by omega, hrest⟩
    · exact ⟨m + 1, _, by omega, .cons hc hf hrest⟩

/-- **A statement under an environment assumption, from `Robust` over a restricted semantics** (see the
file header): every real step the assumption allows leaves the configuration unchanged or is a step of
`Filt` (`hstep`), every extension step of `Filt` is a real one (`hsub`), and `Filt`'s initial states
include the real ones. -/
theorem RobustWithAssumption.of_filtered [lctx : GoLocalContext] {Real Filt : GooseSemantics}
    {A : List Expr → DistCfg → DistCfg → Prop} {crashing stable : List (Expr × state)}
    {g : GlobalState} {threads bound : Nat}
    (hstep : ∀ (c c' : DistCfg) (κ : List Observation),
      @DistCrashStep _ Real _ (crashing.map Prod.fst) c κ c' → A (crashing.map Prod.fst) c c' →
      c' = c ∨ @DistCrashStep _ Filt _ (crashing.map Prod.fst) c κ c')
    (hsub : ∀ ext op v σg e' σg', @extStep _ Filt _ ext op v σg e' σg' →
      @extStep _ Real _ ext op v σg e' σg')
    (hig : @extsInitGlobal _ Real g → @extsInitGlobal _ Filt g)
    (hil : ∀ σ, @extsInitLocal _ Real σ g → @extsInitLocal _ Filt σ g)
    (h : @Robust _ Filt _ lctx crashing stable g threads bound) :
    @RobustWithAssumption _ Real _ lctx A crashing stable g threads bound := by
  intro hf hg hl n κs c hs hn
  obtain ⟨m, κs', hm, hf'⟩ := hs.to_filtered hstep
  exact noPanics_mono hsub (h hf (hig hg) (fun m hm => hil _ (hl m hm)) m κs' c hf' (by omega))

/-- **The real steps an `EnvAssumption` allows leave the configuration unchanged or are steps of
`Filt`**, if `Filt`'s extension steps
include the real ones that satisfy `extA` and its crashes the real ones that satisfy `crashA`. A thread
step is a head step in a context: an extension step there is read by `TakesExtStep` (so `extA` holds of
it), every other head step is the same in both semantics; a crash is read by `CrashesNode`. -/
theorem distCrashStep_of_env {Real Filt : GooseSemantics}
    {extA : String → String → val → state → Expr → state → Prop} {crashA : state → state → Prop}
    (hext : ∀ ext op v (σ : state) (g : GlobalState) e' (σ' : state) (g' : GlobalState),
      @extStep _ Real _ ext op v (σ, g) e' (σ', g') → extA ext op v σ e' σ' →
      @extStep _ Filt _ ext op v (σ, g) e' (σ', g'))
    (hcr : ∀ σ σ', @Crash _ Real σ σ' → crashA σ σ' → @Crash _ Filt σ σ')
    {boots : List Expr} {c c' : DistCfg} {κ : List Observation}
    (hs : @DistCrashStep _ Real _ boots c κ c') (ha : @EnvAssumption _ Real _ extA crashA boots c c') :
    c' = c ∨ @DistCrashStep _ Filt _ boots c κ c' := by
  rcases ha with heq | ha
  · exact .inl heq
  right
  cases hs with
  | crash hi hb hc => exact .crash hi hb (hcr _ _ hc (ha.2 _ _ ⟨_, _, _, hi, hb, hc, rfl⟩))
  | step hs =>
    cases hs with
    | @node nodes g i tp σ κ tp' σ' g' hi hstep =>
      refine .step (.node hi ?_)
      obtain ⟨H, t₁, t₂⟩ := hstep
      obtain ⟨hb⟩ := H
      rename_i e₁ e₂ K
      refine @Language.Step.atomic _ _ _ _ (@gooseRealLang _ Filt _) _ _ _ _ _ _
        (letI := @gooseRealEctxiLang _ Filt _; BaseStep.ContextStep.intro (K := K)
          (headStep_mono_at ?_ hb)) t₁ t₂
      rintro ext op v rfl rfl hx
      refine hext _ _ _ _ _ _ _ _ hx (ha.1 _ _ _ _ _ _
        ⟨i, t₁.length, t₁ ++ fillCtx K (ExternalOp ext op (Val v)) :: t₂, K, hi, ?_, hx, ?_⟩)
      · show (t₁ ++ fillCtx K (ExternalOp ext op (Val v)) :: t₂)[t₁.length]? = _
        simp
      · show nodes.set i (t₁ ++ fillCtx K e₂ :: t₂ ++ [], σ') =
          nodes.set i ((t₁ ++ fillCtx K (ExternalOp ext op (Val v)) :: t₂).set t₁.length
            (fillCtx K e₂), σ')
        simp

/-- **A head step of one semantics gives one of another**, from the same expression and state, if its
extension step, when it is one, gives one (to some result: `Filt`'s step may be its own, a proof-only
stall, the file extension's `fsSemStall`). -/
theorem headStep_ex_at {Sa Sb : GooseSemantics} {e : Expr} {σ : CfgState} {κ : List Observation}
    {e' : Expr} {σ' : CfgState} {efs : List Expr}
    (hext : ∀ ext op v, e = ExternalOp ext op (Val v) → efs = [] →
      @extStep _ Sa _ ext op v σ e' σ' → ∃ e'' σ'', @extStep _ Sb _ ext op v σ e'' σ'')
    (h : @HeadStep _ Sa _ e σ κ e' σ' efs) : ∃ e'' σ'', @HeadStep _ Sb _ e σ κ e'' σ'' efs := by
  have h0 := h
  cases h with
  | unwind hu => exact ⟨_, _, .unwind hu⟩
  | base hu hb =>
    cases hb
    case ExternalOpS hx =>
      obtain ⟨e'', σ'', hx'⟩ := hext _ _ _ rfl rfl hx
      exact ⟨e'', σ'', .base hu (.ExternalOpS _ _ _ _ _ _ hx')⟩
    all_goals exact ⟨_, _, headStep_mono_at (fun _ _ _ he _ _ => by cases he) h0⟩

/-- A real thread step of one semantics gives one of another, from the same thread and state, if its
extension steps give ones. -/
theorem realPrimStep_ex {Sa Sb : GooseSemantics}
    (hsub : ∀ ext op v σg e' σg', @extStep _ Sa _ ext op v σg e' σg' →
      ∃ e'' σg'', @extStep _ Sb _ ext op v σg e'' σg'')
    {e : Expr} {σ : CfgState} {κ : List Observation} {e' : Expr} {σ' : CfgState} {efs : List Expr}
    (h : @RealPrimStep _ Sa _ e σ κ e' σ' efs) :
    ∃ e'' σ'', @RealPrimStep _ Sb _ e σ κ e'' σ'' efs := by
  obtain ⟨hb⟩ := h
  rename_i e₁ e₂ K
  obtain ⟨e'', σ'', hb'⟩ := headStep_ex_at (fun _ _ _ _ _ => hsub _ _ _ _ _ _) hb
  exact ⟨_, _, letI := @gooseRealEctxiLang _ Sb _; BaseStep.ContextStep.intro (K := K) hb'⟩

/-- **A thread not stuck in `Sa` is not stuck in `Sb`**, if each extension step of `Sa` from a state
gives one of `Sb` from it; so `NoPanics` carries over (`noPanics_mono`, for a semantics with steps
`Sb` lacks: a proof-only stall where the real semantics has a step). -/
theorem noPanics_ex {Sa Sb : GooseSemantics}
    (hsub : ∀ ext op v σg e' σg', @extStep _ Sa _ ext op v σg e' σg' →
      ∃ e'' σg'', @extStep _ Sb _ ext op v σg e'' σg'')
    {c : DistCfg} (h : @NoPanics _ Sa _ c) : @NoPanics _ Sb _ c := by
  intro i tp σ hi e he
  obtain ⟨hns, hnp⟩ := h i tp σ hi e he
  refine ⟨?_, hnp⟩
  rcases hns with hv | ⟨κ, e', σ', efs, hp⟩
  · exact .inl hv
  · obtain ⟨e'', σ'', hp'⟩ := realPrimStep_ex hsub hp
    exact .inr ⟨κ, e'', σ'', efs, hp'⟩

/-- **`RobustWithAssumption.of_filtered`, for a restricted semantics with steps of its own** (a
proof-only stall, the file extension's `fsSemStall`): every extension step of `Filt` from a state gives a real
one from it (`hsub`), not necessarily the same. The covered executions are still `Filt`'s (`hstep`: a
covered step is one of `Filt`'s real steps, never one of its own). -/
theorem RobustWithAssumption.of_filtered_ex [lctx : GoLocalContext] {Real Filt : GooseSemantics}
    {A : List Expr → DistCfg → DistCfg → Prop} {crashing stable : List (Expr × state)}
    {g : GlobalState} {threads bound : Nat}
    (hstep : ∀ (c c' : DistCfg) (κ : List Observation),
      @DistCrashStep _ Real _ (crashing.map Prod.fst) c κ c' → A (crashing.map Prod.fst) c c' →
      c' = c ∨ @DistCrashStep _ Filt _ (crashing.map Prod.fst) c κ c')
    (hsub : ∀ ext op v σg e' σg', @extStep _ Filt _ ext op v σg e' σg' →
      ∃ e'' σg'', @extStep _ Real _ ext op v σg e'' σg'')
    (hig : @extsInitGlobal _ Real g → @extsInitGlobal _ Filt g)
    (hil : ∀ σ, @extsInitLocal _ Real σ g → @extsInitLocal _ Filt σ g)
    (h : @Robust _ Filt _ lctx crashing stable g threads bound) :
    @RobustWithAssumption _ Real _ lctx A crashing stable g threads bound := by
  intro hf hg hl n κs c hs hn
  obtain ⟨m, κs', hm, hf'⟩ := hs.to_filtered hstep
  exact noPanics_ex hsub (h hf (hig hg) (fun m hm => hil _ (hl m hm)) m κs' c hf' (by omega))

end transfer

/-! ## A narrower assumption covers fewer executions -/

section mono
variable [GooseExts] [GooseSemantics] [GoGlobalContext]

/-- `EnvAssumption` is monotone in its conditions. -/
theorem EnvAssumption.mono {extA extA' : String → String → val → state → Expr → state → Prop}
    {crashA crashA' : state → state → Prop}
    (hx : ∀ ext op v σ e' σ', extA ext op v σ e' σ' → extA' ext op v σ e' σ')
    (hc : ∀ σ σ', crashA σ σ' → crashA' σ σ') {boots : List Expr} {c c' : DistCfg}
    (h : EnvAssumption extA crashA boots c c') : EnvAssumption extA' crashA' boots c c' := by
  rcases h with h | ⟨h1, h2⟩
  · exact .inl h
  · exact .inr ⟨fun _ _ _ _ _ _ ht => hx _ _ _ _ _ _ (h1 _ _ _ _ _ _ ht),
      fun _ _ hc' => hc _ _ (h2 _ _ hc')⟩

/-- An execution covered by an assumption is covered by a weaker one. -/
theorem DistCrashNstepsBelowWith.mono {A A' : List Expr → DistCfg → DistCfg → Prop}
    (hA : ∀ boots c c', A boots c c' → A' boots c c') {boots : List Expr} {T n : Nat}
    {c c' : DistCfg} {κs : List Observation}
    (h : DistCrashNstepsBelowWith A boots T n c κs c') : DistCrashNstepsBelowWith A' boots T n c κs c' := by
  induction h with
  | refl c hc => exact .refl c hc
  | cons hc hs ha _ ih => exact .cons hc hs (hA _ _ _ ha) ih

/-- **A statement under a weaker assumption gives it under a stronger one** (it covers fewer
executions). -/
theorem RobustWithAssumption.mono [lctx : GoLocalContext] {A A' : List Expr → DistCfg → DistCfg → Prop}
    (hA : ∀ boots c c', A boots c c' → A' boots c c') {crashing stable : List (Expr × state)}
    {g : GlobalState} {threads bound : Nat}
    (h : RobustWithAssumption A' crashing stable g threads bound) :
    RobustWithAssumption A crashing stable g threads bound :=
  fun hf hg hl n κs c hs hn => h hf hg hl n κs c (hs.mono hA) hn

end mono

end Robustness
end Perennial

end
