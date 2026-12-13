/- Lean-first (no Rocq counterpart).

# The run's start bounds every reading's real time from below (etcd-grove#90, D1 (a) P1b)

In the dist statements `start` is the run's initial real time, `(extGlobal clockExt g.globalWorld).now`. Perennial's
clock gives the program no resource of it (`globalStart = True`), so `realTimeLb start` cannot be minted at init
(`notes/perennial-changes.md`, "The clock's initial real time"). This file proves the bound at the run level
instead, beside the run bound of `ClockTransfer.lean`:

* **real time never goes back** (the clock's step sets `now := real` with `now ≤ real`; every other step keeps the
  extensions' global states but the one stepping, a crash keeps them all): along every real execution the clock's
  `now` only grows (`distStep_globalWorld_of`, `etcdNetExtsReal_extStep_now`), so from `g` it stays at least
  `start`, and every reading's real time is at least the `now` it is taken at (`clockStep_real_ge`);
* **the transfer carries it**: `etcdNetExts_robust_clockR_lb` is `etcdNetExts_robust_clockR` over the clock
  restricted by `withStartR R start` (`R` and `start ≤ τ` at every reading), for `start` at most the initial
  `now`, through an invariant on the configurations' global state (`robustWithAssumption_of_filtered_ex_inv`);
  `etcdNetExts_robust_leaseClock_casesS` is `etcdNetExts_robust_leaseClock_cases` with the no-expiry class over
  `etcdLeaseRS start` (`etcdLeaseR start` and the lower bound);
* **in the logic**: `read_startLb` (at a read: `start ≤ τ'`), `bootReading_startLb` (at a kept reading).

Untrusted: a proof device and lemmas. `etcdLeaseR`, `RunAssumption`, `RunWithin`, `ReadingCond` and every axiom
unchanged; nothing here is named by a statement. Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.LeaseRunBound

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Robustness Iris.ProgramLogic Iris Iris.BI Iris.ProofMode

/-! ## The restriction -/

/-- **The start bound on a reading**: its real time is at least `start`. -/
def etcdStartR (start : Nat) (_prev : Option (w64 × Nat)) (x : ClockRead) : Prop :=
  start ≤ x.2.2.2

/-- A restriction with the start bound added. -/
abbrev withStartR (R : Option (w64 × Nat) → ClockRead → Prop) (start : Nat) (prev : Option (w64 × Nat))
    (x : ClockRead) : Prop :=
  R prev x ∧ etcdStartR start prev x

/-- **The no-expiry deployments' restriction with the start bound**: S3's condition, the run bound, and
`start ≤ τ`. -/
abbrev etcdLeaseRS (start : Nat) : Option (w64 × Nat) → ClockRead → Prop := withStartR (etcdLeaseR start) start

/-! ## Real time never goes back -/

section mono
variable [GooseExts] [GoGlobalContext]

/-- **A relation on the global states that every extension step satisfies, and that is reflexive, holds of every
head step** (no other head step changes the extensions' global states). -/
theorem headStep_globalWorld_of {S : GooseSemantics}
    (Q : ExtsGlobalState exts → ExtsGlobalState exts → Prop) (hrefl : ∀ w, Q w w)
    (hext : ∀ ext op v (σg : CfgState) e' (σg' : CfgState), @extStep _ S _ ext op v σg e' σg' →
      Q σg.2.globalWorld σg'.2.globalWorld)
    {e : Expr} {σ : CfgState} {κ : List Observation} {e' : Expr} {σ' : CfgState} {efs : List Expr}
    (h : @HeadStep _ S _ e σ κ e' σ' efs) : Q σ.2.globalWorld σ'.2.globalWorld := by
  cases h with
  | unwind hu => exact hrefl _
  | base hu hb =>
    cases hb
    case ExternalOpS hx => exact hext _ _ _ _ _ _ hx
    all_goals exact hrefl _

/-- **The same, for every step of a distributed system.** -/
theorem distStep_globalWorld_of {S : GooseSemantics}
    (Q : ExtsGlobalState exts → ExtsGlobalState exts → Prop) (hrefl : ∀ w, Q w w)
    (hext : ∀ ext op v (σg : CfgState) e' (σg' : CfgState), @extStep _ S _ ext op v σg e' σg' →
      Q σg.2.globalWorld σg'.2.globalWorld)
    {c c' : DistCfg} {κ : List Observation} (hs : @DistStep _ S _ c κ c') :
    Q c.global.globalWorld c'.global.globalWorld := by
  cases hs with
  | node hi hstep =>
    obtain ⟨H, t₁, t₂⟩ := hstep
    obtain ⟨hb⟩ := H
    exact headStep_globalWorld_of Q hrefl hext hb

end mono

/-! ## The transfer with an invariant on the global state -/

section transfer
variable [GooseExts] [GoGlobalContext]

/-- `distStep_of_ext` where the extension steps are converted only from global states satisfying `P`, which
`c`'s does. -/
theorem distStep_of_ext_inv {Real Filt : GooseSemantics} (P : GlobalState → Prop)
    {extA : String → String → val → state → Expr → state → Prop}
    (hext : ∀ ext op v (σ : state) (g : GlobalState) e' (σ' : state) (g' : GlobalState), P g →
      @extStep _ Real _ ext op v (σ, g) e' (σ', g') → extA ext op v σ e' σ' →
      @extStep _ Filt _ ext op v (σ, g) e' (σ', g'))
    {c c' : DistCfg} {κ : List Observation} (hP : P c.global)
    (hs : @DistStep _ Real _ c κ c') (ha : @ExtStepAssumption _ Real _ extA c c') :
    c' = c ∨ @DistStep _ Filt _ c κ c' := by
  rcases ha with heq | ha
  · exact .inl heq
  right
  cases hs with
  | @node nodes g i tp σ κ tp' σ' g' hi hstep =>
    have hP' : P g := hP
    refine .node hi ?_
    obtain ⟨H, t₁, t₂⟩ := hstep
    obtain ⟨hb⟩ := H
    rename_i e₁ e₂ K
    refine @Language.Step.atomic _ _ _ _ (@gooseRealLang _ Filt _) _ _ _ _ _ _
      (letI := @gooseRealEctxiLang _ Filt _; BaseStep.ContextStep.intro (K := K)
        (headStep_mono_at ?_ hb)) t₁ t₂
    rintro ext op v rfl rfl hx
    refine hext _ _ _ _ _ _ _ _ hP' hx (ha _ _ _ _ _ _
      ⟨i, t₁.length, t₁ ++ fillCtx K (ExternalOp ext op (Val v)) :: t₂, K, hi, ?_, hx, ?_⟩)
    · show (t₁ ++ fillCtx K (ExternalOp ext op (Val v)) :: t₂)[t₁.length]? = _
      simp
    · show nodes.set i (t₁ ++ fillCtx K e₂ :: t₂ ++ [], σ') =
        nodes.set i ((t₁ ++ fillCtx K (ExternalOp ext op (Val v)) :: t₂).set t₁.length
          (fillCtx K e₂), σ')
      simp

/-- `DistCrashNstepsBelowWith.to_filtered` with an invariant `P` of the global state: kept by every real step
(`hpres`; a crash keeps the global state), holding at the start, and given to `hstep`. -/
theorem distCrash_to_filtered_inv {Real Filt : GooseSemantics} (P : GlobalState → Prop)
    {A : Assumption} {boots : List Expr} {T n : Nat} {c c' : DistCfg} {κs : List Observation}
    (hpres : ∀ (c c' : DistCfg) (κ : List Observation), P c.global → @DistStep _ Real _ c κ c' → P c'.global)
    (hstep : ∀ (c c' : DistCfg) (κ : List Observation), P c.global → @DistStep _ Real _ c κ c' →
      A.step c c' → c' = c ∨ @DistStep _ Filt _ c κ c')
    (hcr : ∀ σ σ', @Crash _ Real σ σ' → A.crash σ σ' → @Crash _ Filt σ σ')
    (h : @DistCrashNstepsBelowWith _ Real _ A boots T n c κs c') (h0 : P c.global) :
    ∃ (m : Nat) (κs' : List Observation), m ≤ n ∧ @DistCrashNstepsBelow _ Filt _ boots T m c κs' c' := by
  revert h0
  induction h with
  | refl c hc => exact fun _ => ⟨0, [], Nat.le_refl _, .refl c hc⟩
  | step hc hs ha _ ih =>
    intro h0
    obtain ⟨m, κs', hm, hrest⟩ := ih (hpres _ _ _ h0 hs)
    rcases hstep _ _ _ h0 hs ha with heq | hf
    · subst heq
      exact ⟨m, κs', by omega, hrest⟩
    · exact ⟨m + 1, _, by omega, .cons hc (.step hf) hrest⟩
  | crash hc hi hb hC hA _ ih =>
    intro h0
    obtain ⟨m, κs', hm, hrest⟩ := ih h0
    exact ⟨m + 1, _, by omega, .cons hc (.crash hi hb (hcr _ _ hC hA)) hrest⟩

/-- **`RobustWithAssumption.of_filtered_ex` with an invariant `P` of the global state** (`hpres`, holding of `g`),
given to the conversion of the covered steps (`hstep`). -/
theorem robustWithAssumption_of_filtered_ex_inv [lctx : GoLocalContext] {Real Filt : GooseSemantics}
    (P : GlobalState → Prop) {A : Assumption} {crashing stable : List (Expr × state)}
    {g : GlobalState} {threads bound : Nat}
    (hpres : ∀ (c c' : DistCfg) (κ : List Observation), P c.global → @DistStep _ Real _ c κ c' → P c'.global)
    (hstep : ∀ (c c' : DistCfg) (κ : List Observation), P c.global → @DistStep _ Real _ c κ c' →
      A.step c c' → c' = c ∨ @DistStep _ Filt _ c κ c')
    (hcr : ∀ σ σ', @Crash _ Real σ σ' → A.crash σ σ' → @Crash _ Filt σ σ')
    (hsub : ∀ ext op v σg e' σg', @extStep _ Filt _ ext op v σg e' σg' →
      ∃ e'' σg'', @extStep _ Real _ ext op v σg e'' σg'')
    (hig : @extsInitGlobal _ Real g → @extsInitGlobal _ Filt g)
    (hil : ∀ σ, @extsInitLocal _ Real σ g → @extsInitLocal _ Filt σ g)
    (h0 : P g)
    (h : @Robust _ Filt _ lctx crashing stable g threads bound) :
    @RobustWithAssumption _ Real _ lctx A crashing stable g threads bound := by
  intro hf hg hl n κs c hs hn
  obtain ⟨m, κs', hm, hf'⟩ := distCrash_to_filtered_inv P hpres hstep hcr hs h0
  exact noPanics_ex hsub (h hf (hig hg) (fun m hm => hil _ (hl m hm)) m κs' c hf' (by omega))

end transfer

/-! ## The clock's real time -/

section clock
attribute [local instance] etcdNetExts
variable [GoGlobalContext]

/-- **A reading's real time is at least the real time it is taken at.** -/
theorem clockStep_real_ge {op : String} {v : val} {h : GMap Loc (NonAtomic val)} {s : ClockLocal}
    {g : ClockGlobal} {e' : Expr} {h' : GMap Loc (NonAtomic val)} {s' : ClockLocal} {g' : ClockGlobal}
    (hs : ClockStep op v h s g e' h' s' g') : ∀ mono real, s'.last = some (mono, real) → g.now ≤ real := by
  have hop := clockStep_now hs
  subst hop
  obtain ⟨-, -, sec, nsec, mono0, real0, -, -, hle, -, hs', -, -⟩ := hs
  intro mono real hl
  subst hs'
  injection hl with hl
  injection hl with _ hr
  omega

/-- **A reading does not set real time back.** -/
theorem clockStep_now_le {op : String} {v : val} {h : GMap Loc (NonAtomic val)} {s : ClockLocal}
    {g : ClockGlobal} {e' : Expr} {h' : GMap Loc (NonAtomic val)} {s' : ClockLocal} {g' : ClockGlobal}
    (hs : ClockStep op v h s g e' h' s' g') : g.now ≤ g'.now := by
  have hop := clockStep_now hs
  subst hop
  obtain ⟨-, -, sec, nsec, mono0, real0, -, -, hle, -, -, hg', -⟩ := hs
  subst hg'
  exact hle

end clock

section real
attribute [local instance] etcdNetExts
variable [GoGlobalContext]

/-- **No real extension step sets the clock's real time back** (the clock's sets it to the reading's, at least
the current one; the others keep the clock's global state). -/
theorem etcdNetExtsReal_extStep_now [ElemExt clockExt] {ext op : String} {v : val} {σg : CfgState} {e' : Expr}
    {σg' : CfgState} (h : @extStep _ etcdNetExtsReal _ ext op v σg e' σg') :
    (extGlobal clockExt σg.2.globalWorld).now ≤ (extGlobal clockExt σg'.2.globalWorld).now := by
  unfold extStep at h
  obtain ⟨E, hE, hst⟩ := h
  generalize ExtIn.ofNamed hE = m at hst
  change ExtIn E [idIssueExt, Fs.fsExt, Net.netExt, reflectExt, clockExt] at m
  cases m with
  | here =>
    unfold extStepAt at hst
    obtain ⟨h', s', g'', -, rfl⟩ := hst
    exact Nat.le_refl _
  | there m => cases m with
    | here =>
      unfold extStepAt at hst
      obtain ⟨h', s', g'', -, rfl⟩ := hst
      exact Nat.le_refl _
    | there m => cases m with
      | here =>
        unfold extStepAt at hst
        obtain ⟨h', s', g'', -, rfl⟩ := hst
        exact Nat.le_refl _
      | there m => cases m with
        | here =>
          unfold extStepAt at hst
          obtain ⟨h', s', g'', -, rfl⟩ := hst
          exact Nat.le_refl _
        | there m => cases m with
          | here =>
            unfold extStepAt at hst
            obtain ⟨h', s', g'', hs, rfl⟩ := hst
            have hs' : ClockStep op v _ _ _ e' h' s' g'' := hs
            exact clockStep_now_le hs'
          | there m => cases m

/-- **Along every real step, real time stays at least `start`.** -/
theorem etcdNetExtsReal_distStep_start [ElemExt clockExt] (start : Nat) {c c' : DistCfg} {κ : List Observation}
    (hP : start ≤ (extGlobal clockExt c.global.globalWorld).now) (hs : @DistStep _ etcdNetExtsReal _ c κ c') :
    start ≤ (extGlobal clockExt c'.global.globalWorld).now :=
  Nat.le_trans hP (distStep_globalWorld_of (S := etcdNetExtsReal)
    (fun w w' => (extGlobal clockExt w).now ≤ (extGlobal clockExt w').now) (fun _ => Nat.le_refl _)
    (fun _ _ _ _ _ _ hx => etcdNetExtsReal_extStep_now hx) hs)

/-- `etcdNetExtsR_extStep_env` from a global state whose real time is at least `start`: the real reading also
satisfies the start bound (`withStartR R start`). -/
theorem etcdNetExtsR_extStep_env_lb [ElemExt Fs.fsExt] [ElemExt clockExt]
    (R : Option (w64 × Nat) → ClockRead → Prop) (start : Nat) {ext op : String} {v : val} {σ : state}
    {g : GlobalState} {e' : Expr} {σ' : state} {g' : GlobalState}
    (hg : start ≤ (extGlobal clockExt g.globalWorld).now)
    (h : @extStep _ etcdNetExtsReal _ ext op v (σ, g) e' (σ', g'))
    (ha : ext = Fs.fsExt.name → Fs.StepAssumption.and etcdSQ (Fs.NoFileMax allIo) op v
      (extLocal Fs.fsExt σ.world) e' (extLocal Fs.fsExt σ'.world))
    (hc : clockExtA R ext op v σ e' σ') :
    @extStep _ (etcdNetExtsStallC (C := clockSemStall (withStartR R start))) _ ext op v (σ, g) e' (σ', g') := by
  unfold extStep at h ⊢
  obtain ⟨E, hE, hst⟩ := h
  refine ⟨E, hE, ?_⟩
  have hn : E.name = ext := extNamed_name hE
  generalize ExtIn.ofNamed hE = m at hst ⊢
  change ExtIn E [idIssueExt, Fs.fsExt, Net.netExt, reflectExt, clockExt] at m
  cases m with
  | here => exact hst
  | there m => cases m with
    | here =>
      have hq := ha hn.symm
      unfold extStepAt at hst ⊢
      obtain ⟨h', s', g'', hs, heq⟩ := hst
      cases heq
      exact ⟨h', s', g'', Or.inl (And.intro hs hq), rfl⟩
    | there m => cases m with
      | here => exact hst
      | there m => cases m with
        | here => exact hst
        | there m => cases m with
          | here =>
            have hr := hc hn.symm
            unfold extStepAt at hst ⊢
            obtain ⟨h', s', g'', hs, heq⟩ := hst
            have hs' : ClockStep op v _ _ _ e' h' s' g'' := hs
            have hge := clockStep_real_ge hs'
            cases heq
            exact ⟨h', s', g'', Or.inl ⟨hs', fun sec nsec mono real he hl =>
              ⟨hr (clockStep_now hs') sec nsec mono real he hl, Nat.le_trans hg (hge mono real hl)⟩⟩, rfl⟩
          | there m => cases m

section statements
attribute [local instance] etcdNetExtsReal

/-- **`etcdNetExts_robust_clockR` with the start bound**: from `Robust` over the clock restricted by
`withStartR R start` (`R` and `start ≤ τ` at every reading), for `start` at most the run's initial real time. -/
theorem etcdNetExts_robust_clockR_lb [lctx : GoLocalContext] [ElemExt Fs.fsExt] [ElemExt clockExt]
    (R : Option (w64 × Nat) → ClockRead → Prop) (start : Nat) (B : Assumption)
    (hB : ∀ c c', B.step c c' → ExtStepAssumption (clockExtA R) c c')
    {crashing stable : List (Expr × state)} {g : GlobalState} {threads bound : Nat}
    (hstart : start ≤ (extGlobal clockExt g.globalWorld).now)
    (h : @Robust _ (etcdNetExtsStallC (C := clockSemStall (withStartR R start))) _ lctx crashing stable g
      threads bound) :
    RobustWithAssumption ((etcdEnvAssumption).and B) crashing stable g threads bound :=
  robustWithAssumption_of_filtered_ex_inv (fun g => start ≤ (extGlobal clockExt g.globalWorld).now)
    (fun _ _ _ hP hs => etcdNetExtsReal_distStep_start start hP hs)
    (fun c c' _ hP hs ha => distStep_of_ext_inv (fun g => start ≤ (extGlobal clockExt g.globalWorld).now)
      (extA := fun ext op v σ e' σ' => (ext = Fs.fsExt.name → Fs.StepAssumption.and etcdSQ (Fs.NoFileMax allIo)
        op v (extLocal Fs.fsExt σ.world) e' (extLocal Fs.fsExt σ'.world)) ∧ clockExtA R ext op v σ e' σ')
      (fun _ _ _ _ _ _ _ _ hg hx hA => etcdNetExtsR_extStep_env_lb R start hg hx hA.1 hA.2) hP hs
      (extStepAssumption_and ha.1 (hB c c' ha.2)))
    (fun _ _ hc hq => etcdNetExtsR_crash_env _ hc hq.1)
    (fun _ _ _ _ _ _ hx => etcdNetExtsR_extStep_ex _ hx) (fun h => h) (fun _ h => h) hstart h

/-- **D1 (a), by cases, with the start bound** (`etcdNetExts_robust_leaseClock_cases` where the no-expiry class's
proof is over `etcdLeaseRS start`: S3's condition, the run bound and `start ≤ τ`), for `start` at most the run's
initial real time (the dist statements' `start` is it: `Nat.le_refl _`). -/
theorem etcdNetExts_robust_leaseClock_casesS [lctx : GoLocalContext] [hfs : ElemExt Fs.fsExt] [ElemExt clockExt]
    (timing noExpiry : Prop) (start : Nat) {crashing stable : List (Expr × state)} {g : GlobalState}
    {threads bound : Nat}
    (hstart : start ≤ (extGlobal clockExt g.globalWorld).now)
    (hN : noExpiry → @Robust _ (etcdNetExtsStallC (C := clockSemStall (etcdLeaseRS start))) _ lctx crashing stable
      g threads bound)
    (hT : timing → ¬ noExpiry → @Robust _ (etcdNetExtsStallC (C := clockSemStall Clock.ReadingCond)) _ lctx crashing
      stable g threads bound)
    (hF : ¬ timing → ¬ noExpiry → @Robust _ etcdNetExtsStall _ lctx crashing stable g threads bound) :
    RobustWithAssumption (etcdLeaseClockAssumption timing noExpiry start) crashing stable g threads bound := by
  by_cases hn : noExpiry
  · exact RobustWithAssumption.mono (A := etcdLeaseClockAssumption timing noExpiry start)
      (A' := (etcdEnvAssumption).and (((Clock.EnvAssumption).when (timing ∨ noExpiry)).and
        ((Clock.RunAssumption start leaseRunSpan).when noExpiry)))
      (fun _ _ h => And.intro h.1.1 (And.intro h.1.2 h.2)) (fun _ _ h => And.intro h.1.1 (And.intro h.1.2 h.2))
      (etcdNetExts_robust_clockR_lb (etcdLeaseR start) start _ (fun _ _ (ha : (((Clock.EnvAssumption).when
        (timing ∨ noExpiry)).and ((Clock.RunAssumption start leaseRunSpan).when noExpiry)).step _ _) =>
        clockExtA_mono (fun _ _ h => And.intro (h.1 (Or.inr hn)) (h.2 hn)) (clockLease_extA ha.1 ha.2))
        hstart (hN hn))
  · exact etcdNetExts_robust_leaseClock_cases (hfs := hfs) timing noExpiry start (fun h => absurd h hn) hT hF

end statements

end real

/-! ## In the logic -/

section sat
variable [ExtSemantics clockExt]

/-- **The restriction with the start bound gives the no-expiry one** (for `etcdLeaseR_reading`, `read_runBound`). -/
theorem etcdLeaseRS_lease {start : Nat} (h : ClockStepSat (etcdLeaseRS start)) : ClockStepSat (etcdLeaseR start) :=
  clockStepSat_mono h (fun _ _ hx => hx.1)

/-- **At a read, under `etcdLeaseRS start`, the reading's real time is at least `start`** (`hR`: `Clock.readAU`'s
fact on every restriction the semantics satisfies). -/
theorem read_startLb {start : Nat} {prev : Option (w64 × Nat)} {sec : w64} {nsec : w32} {mono : w64} {τ' : Nat}
    (hR : ∀ R : Option (w64 × Nat) → ClockRead → Prop, ClockStepSat R → R prev (sec, nsec, mono, τ'))
    (hS : ClockStepSat (etcdLeaseRS start)) : start ≤ τ' :=
  (hR _ hS).2

end sat

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- **A kept reading of this boot is at least `start`**, under any restriction `R` that implies the start bound. -/
theorem bootReading_startLbR {R : Option (w64 × Nat) → ClockRead → Prop} {start : Nat}
    (hRR : ∀ p x, R p x → etcdStartR start p x) (x : w64 × Nat) :
    Clock.bootReading (GF := GF) (hG := hG) x ⊢ ⌜ClockStepSat R → start ≤ x.2⌝ := by
  unfold Clock.bootReading
  iintro ⟨%l, -, %h1, %c1⟩
  ipureintro
  intro hS
  obtain ⟨q, y, hk, hy⟩ := clockChain_getLast (c1 _ hS) h1
  have hx : x.2 = y.2.2.2 := by subst hk; rfl
  rw [hx]
  exact hRR q y hy

/-- **A kept reading of this boot is at least `start`, under `etcdLeaseRS start`.** -/
theorem bootReading_startLb (start : Nat) (x : w64 × Nat) :
    Clock.bootReading (GF := GF) (hG := hG) x ⊢ ⌜ClockStepSat (etcdLeaseRS start) → start ≤ x.2⌝ :=
  bootReading_startLbR (fun _ _ h => h.2) x

end ghost

end EtcdGrove
end Perennial

end
