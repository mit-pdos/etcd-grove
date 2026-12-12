/- Lean-first (no Rocq counterpart).

# The clock's environment assumption, transferred to a proof over the restricted clock (etcd-grove#90, S3)

`EnvTransfer.lean` turns a proof of `Robust` over the file extension restricted by `etcdEnvAssumption`'s
conditions (with its proof-only stall) into the statement `RobustWithAssumption etcdEnvAssumption` over each
extension's own semantics. This file does the same with the clock restricted as well: a proof over
`etcdNetExtsStallC (clockSemStall R)` (the proofs' semantics `etcdNetExtsStall`, the clock's replaced by
Perennial's `clockSemStall R`, `GooseLang/Ext/Clock/Restrict.lean`) gives the statement under
`etcdEnvAssumption.and B` over `etcdNetExtsReal`, for every clock assumption `B` whose steps are readings that
satisfy `R` (`etcdNetExts_robust_clockR`):

* a real clock reading that satisfies `R` is one of `clockSemStall R`'s (never its stall), every other
  extension's step is as in `EnvTransfer.lean` (`etcdNetExtsR_extStep_env`);
* where `clockSemStall R` has a step, the clock has one (`clockSemStall_real_ex`), so where the restricted
  semantics has a step from a state the real one has one (`etcdNetExtsR_extStep_ex`);
* the crashes and the initial states are the clock's (`clockSemStall`'s are `clock_semantics`').

Over `clockSemStall R` the clock's specs hold (`clockSemStall_ok`: `ClockSemOk`, the class every clock-generic
proof takes) and every reading satisfies `R` (`clockSemStall_sat`: `ClockStepSat R`, which the lease proofs take
through `lease.xS3`).

**Form (B) of the lease-timing statement** (`notes/lease-timing-s3-packet.md`, (e)): `etcdClockEnvAssumptionWhen P`
(`ClockEnv.lean`) is `etcdEnvAssumption.and (Clock.EnvAssumption.when P)`, whose clock part's readings satisfy
`etcdClockR P = fun prev x => P → Clock.ReadingCond prev x` (`clockWhen_extA`). So one proof over
`etcdNetExtsLt P := etcdNetExtsStallC (clockSemStall (etcdClockR P))`, for every deployment, gives the statement
(`etcdNetExts_robust_clockWhen`), with no case split on `P`: where `P` fails, `etcdClockR P` holds of every reading
and the stall never fires; where it holds, the proof gets `ClockStepSat Clock.ReadingCond` (`etcdClockSem_sat`).

A further assumption on the clock (D1 (a)'s run bound, `Clock.RunAssumption`) adds one conjunct to `R` and to `B`,
and its own `…_extA` lemma; the transfer is unchanged.

Untrusted: a proof device. Nothing here is named by a statement (`clockSemStall`, `ClockStallStep` stay out of
every statement and axiom, `etc/tcb-collections/lease-timing.txt`).
-/
module

public import Robustness.Transfer
public import Perennial.GooseLang.Ext.Clock.Restrict
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.ClockEnv
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NetExts
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.EnvTransfer

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Robustness

/-! ## The restriction -/

/-- **The clock's restriction for an assumption made when `P`**: S3's condition on every reading when `P`
holds, nothing otherwise. -/
def etcdClockR (P : Prop) (prev : Option (w64 × Nat)) (x : ClockRead) : Prop :=
  P → Clock.ReadingCond prev x

/-- `ClockStepSat` is monotone in its condition. -/
theorem clockStepSat_mono {R R' : Option (w64 × Nat) → ClockRead → Prop} [S : ExtSemantics clockExt]
    (h : ClockStepSat R) (hR : ∀ p x, R p x → R' p x) : ClockStepSat R' := by
  intro gx gc tf h0 s g h' s' g' sec nsec mono real hs he
  exact hR _ _ (@h gx gc tf h0 s g h' s' g' sec nsec mono real hs he)

/-- The clock's semantics restricted for `P` (`clockSemStall (etcdClockR P)`). -/
@[reducible] def etcdClockSem (P : Prop) : ExtSemantics clockExt := clockSemStall (etcdClockR P)

/-- The clock's specs hold over it. -/
theorem etcdClockSem_ok (P : Prop) : letI := etcdClockSem P; ClockSemOk :=
  clockSemStall_ok (etcdClockR P)

/-- **With `P`, every reading satisfies S3's condition** (`Clock.ReadingCond`). -/
theorem etcdClockSem_sat {P : Prop} (hP : P) : ClockStepSat Clock.ReadingCond (S := etcdClockSem P) :=
  clockStepSat_mono (S := etcdClockSem P) (clockSemStall_sat (etcdClockR P)) (fun _ _ h => h hP)

/-! ## The proofs' semantics with the clock's replaced -/

section sem
attribute [local instance] etcdNetExts
variable [GoGlobalContext]

/-- **`etcdNetExtsStall` with the clock's semantics `C`** (`etcdNetExtsStallC clock_semantics` is
`etcdNetExtsStall`, `etcdNetExtsStallC_clock`). -/
@[reducible] def etcdNetExtsStallC (C : ExtSemantics clockExt) : GooseSemantics :=
  ⟨(idIssue_semantics, etcdFsSemStall, Net.net_semantics, reflect_semantics, C, ⟨⟩)⟩

theorem etcdNetExtsStallC_clock : etcdNetExtsStallC clock_semantics = etcdNetExtsStall := rfl

/-- **The proofs' semantics for an assumption on the clocks made when `P`** (form (B)). -/
@[reducible] def etcdNetExtsLt (P : Prop) : GooseSemantics := etcdNetExtsStallC (etcdClockSem P)

/-- Their ghost state: each extension's own, the clock's at `C` (`clock_interp` takes the clock's semantics;
`etcdNetExtsInterpC clock_semantics` is `etcdNetExtsInterp`, `etcdNetExtsInterpC_clock`). -/
@[reducible] def etcdNetExtsInterpC (C : ExtSemantics clockExt) : GooseInterp :=
  ⟨(idIssue_interp, Fs.fs_interp, Net.net_interp, reflect_interp, @clock_interp C, ⟨⟩)⟩

theorem etcdNetExtsInterpC_clock : etcdNetExtsInterpC clock_semantics = etcdNetExtsInterp := rfl

set_option linter.defProp false in
/-- The programs have the issue record (by computation). -/
@[reducible] def etcdNetExtsC_hasIdIssue (C : ExtSemantics clockExt) :
    letI := etcdNetExtsStallC C; letI := etcdNetExtsInterpC C; HasExt idIssueExt :=
  letI := etcdNetExtsStallC C; letI := etcdNetExtsInterpC C
  { registered := rfl, sem_eq := rfl, interp_eq := rfl }

set_option linter.defProp false in
/-- The programs have the Linux file extension, at `etcdFsSemStall` (by computation). -/
@[reducible] def etcdNetExtsC_hasFs (C : ExtSemantics clockExt) :
    letI := etcdNetExtsStallC C; letI := etcdNetExtsInterpC C; letI := etcdFsSemStall; HasExt Fs.fsExt :=
  letI := etcdNetExtsStallC C; letI := etcdNetExtsInterpC C; letI := etcdFsSemStall
  { registered := rfl, sem_eq := rfl, interp_eq := rfl }

set_option linter.defProp false in
/-- The programs have the net extension (by computation). -/
@[reducible] def etcdNetExtsC_hasNet (C : ExtSemantics clockExt) :
    letI := etcdNetExtsStallC C; letI := etcdNetExtsInterpC C; HasExt Net.netExt :=
  letI := etcdNetExtsStallC C; letI := etcdNetExtsInterpC C
  { registered := rfl, sem_eq := rfl, interp_eq := rfl }

set_option linter.defProp false in
/-- The programs have Go's reflection extension (by computation). -/
@[reducible] def etcdNetExtsC_hasReflect (C : ExtSemantics clockExt) :
    letI := etcdNetExtsStallC C; letI := etcdNetExtsInterpC C; HasExt reflectExt :=
  letI := etcdNetExtsStallC C; letI := etcdNetExtsInterpC C
  { registered := rfl, sem_eq := rfl, interp_eq := rfl }

set_option linter.defProp false in
/-- The programs have the clock extension, at `C` (by computation). -/
@[reducible] def etcdNetExtsC_hasClock (C : ExtSemantics clockExt) :
    letI := etcdNetExtsStallC C; letI := etcdNetExtsInterpC C; letI := C; HasExt clockExt :=
  letI := etcdNetExtsStallC C; letI := etcdNetExtsInterpC C; letI := C
  { registered := rfl, sem_eq := rfl, interp_eq := rfl }

end sem

/-! ## Extension-step conditions -/

section cond
variable [GooseExts] [GooseSemantics] [GoGlobalContext]

/-- Two conditions on extension steps together. -/
theorem extStepAssumption_and {f g : String → String → val → state → Expr → state → Prop} {c c' : DistCfg}
    (hf : ExtStepAssumption f c c') (hg : ExtStepAssumption g c c') :
    ExtStepAssumption (fun ext op v σ e' σ' => f ext op v σ e' σ' ∧ g ext op v σ e' σ') c c' := by
  rcases hf with heq | hf
  · exact .inl heq
  rcases hg with heq | hg
  · exact .inl heq
  exact .inr fun _ _ _ _ _ _ ht => ⟨hf _ _ _ _ _ _ ht, hg _ _ _ _ _ _ ht⟩

/-- A condition on extension steps made when `P`. -/
theorem extStepAssumption_when {g : String → String → val → state → Expr → state → Prop} {P : Prop}
    {c c' : DistCfg} (hg : P → ExtStepAssumption g c c') :
    ExtStepAssumption (fun ext op v σ e' σ' => P → g ext op v σ e' σ') c c' := by
  by_cases hP : P
  · rcases hg hP with heq | hg
    · exact .inl heq
    · exact .inr fun _ _ _ _ _ _ ht _ => hg _ _ _ _ _ _ ht
  · exact .inr fun _ _ _ _ _ _ _ h => absurd h hP

/-- **A clock reading satisfies `R`** (the condition `clockSemStall R` keeps), on extension steps. -/
abbrev clockExtA [ElemExt clockExt] (R : Option (w64 × Nat) → ClockRead → Prop) :
    String → String → val → state → Expr → state → Prop :=
  fun ext op _ σ e' σ' => ext = clockExt.name → op = "now" →
    ClockReadingOk R (extLocal clockExt σ.world) e' (extLocal clockExt σ'.world)

/-- **Form (B)'s clock part restricts the readings by `etcdClockR P`.** -/
theorem clockWhen_extA [ElemExt clockExt] {P : Prop} {c c' : DistCfg}
    (h : ((Clock.EnvAssumption).when P).step c c') : ExtStepAssumption (clockExtA (etcdClockR P)) c c' := by
  have h' := extStepAssumption_when (P := P) (g := fun ext op _ σ e' σ' => ext = clockExt.name → op = "now" →
    Clock.ReadingOk (extLocal clockExt σ.world) (extLocal clockExt σ'.world) e') h
  refine ExtStepAssumption.mono ?_ h'
  intro ext op v σ e' σ' hx he ho sec nsec mono real hv hl hP
  exact hx hP he ho sec nsec mono real hv hl

/-- **With `P`, form (B)'s clock part restricts the readings by S3's condition itself.** -/
theorem clockWhen_extA_of {P : Prop} [ElemExt clockExt] (hP : P) {c c' : DistCfg}
    (h : ((Clock.EnvAssumption).when P).step c c') : ExtStepAssumption (clockExtA Clock.ReadingCond) c c' :=
  ExtStepAssumption.mono (fun _ _ _ _ _ _ hx he ho sec nsec mono real hv hl => hx he ho sec nsec mono real hv hl hP)
    (clockWhen_extA h)

end cond

/-! ## The transfer -/

section transfer
attribute [local instance] etcdNetExts
variable [GoGlobalContext]

/-- A step of the clock is a reading. -/
theorem clockStep_now {op : String} {v : val} {h : GMap Loc (NonAtomic val)} {s : ClockLocal}
    {g : ClockGlobal} {e' : Expr} {h' : GMap Loc (NonAtomic val)} {s' : ClockLocal} {g' : ClockGlobal}
    (hs : ClockStep op v h s g e' h' s' g') : op = "now" := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨-, hs⟩ := hs
  revert hs
  split
  · exact absurd rfl hne
  · exact id

/-- A real extension step that satisfies `etcdEnvAssumption`'s condition on steps and, if a clock reading,
`R`, is one of `etcdNetExtsStallC (clockSemStall R)` (never a stall). -/
theorem etcdNetExtsR_extStep_env [ElemExt Fs.fsExt] [ElemExt clockExt]
    (R : Option (w64 × Nat) → ClockRead → Prop) {ext op : String} {v : val} {σ : state}
    {g : GlobalState} {e' : Expr} {σ' : state} {g' : GlobalState}
    (h : @extStep _ etcdNetExtsReal _ ext op v (σ, g) e' (σ', g'))
    (ha : ext = Fs.fsExt.name → Fs.StepAssumption.and etcdSQ (Fs.NoFileMax allIo) op v
      (extLocal Fs.fsExt σ.world) e' (extLocal Fs.fsExt σ'.world))
    (hc : clockExtA R ext op v σ e' σ') :
    @extStep _ (etcdNetExtsStallC (clockSemStall R)) _ ext op v (σ, g) e' (σ', g') := by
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
            cases heq
            exact ⟨h', s', g'', Or.inl ⟨hs', hr (clockStep_now hs')⟩, rfl⟩
          | there m => cases m

/-- An extension step of `etcdNetExtsStallC (clockSemStall R)` from a state gives a real one from it. -/
theorem etcdNetExtsR_extStep_ex (R : Option (w64 × Nat) → ClockRead → Prop) {ext op : String} {v : val}
    {σg : CfgState} {e' : Expr} {σg' : CfgState}
    (h : @extStep _ (etcdNetExtsStallC (clockSemStall R)) _ ext op v σg e' σg') :
    ∃ e'' σg'', @extStep _ etcdNetExtsReal _ ext op v σg e'' σg'' := by
  unfold extStep at h
  obtain ⟨E, hE, hst⟩ := h
  suffices H : ∃ e'' σg'', @extStepAt _ etcdNetExtsReal _ E (ExtIn.ofNamed hE) op v σg e'' σg'' by
    obtain ⟨e'', σg'', H⟩ := H
    exact ⟨e'', σg'', E, hE, H⟩
  generalize ExtIn.ofNamed hE = m at hst ⊢
  change ExtIn E [idIssueExt, Fs.fsExt, Net.netExt, reflectExt, clockExt] at m
  cases m with
  | here => exact ⟨e', σg', hst⟩
  | there m => cases m with
    | here =>
      unfold extStepAt at hst ⊢
      obtain ⟨h', s', g'', hs, -⟩ := hst
      obtain ⟨e'', h'', st'', hr⟩ := Fs.fsSemStall_step_ex _ etcdCQ hs
      exact ⟨e'', _, h'', st'', (), hr, rfl⟩
    | there m => cases m with
      | here => exact ⟨e', σg', hst⟩
      | there m => cases m with
        | here => exact ⟨e', σg', hst⟩
        | there m => cases m with
          | here =>
            unfold extStepAt at hst ⊢
            obtain ⟨h', s', g'', hs, -⟩ := hst
            obtain ⟨e'', h'', s'', g''', hr⟩ := clockSemStall_real_ex R hs
            exact ⟨e'', _, h'', s'', g''', hr, rfl⟩
          | there m => cases m

/-- A real crash that satisfies `etcdCQ` is one of `etcdNetExtsStallC (clockSemStall R)`. -/
theorem etcdNetExtsR_crash_env [ElemExt Fs.fsExt] (R : Option (w64 × Nat) → ClockRead → Prop) {σ σ' : state}
    (h : @Crash _ etcdNetExtsReal σ σ')
    (hq : etcdCQ (extLocal Fs.fsExt σ.world) (extLocal Fs.fsExt σ'.world)) :
    @Crash _ (etcdNetExtsStallC (clockSemStall R)) σ σ' := by
  obtain ⟨h1, h2, hw, h4⟩ := h
  obtain ⟨hw1, hw2, hw3⟩ := hw
  exact @Crash.mk _ (etcdNetExtsStallC (clockSemStall R)) σ σ' h1 h2
    (And.intro hw1 (And.intro (And.intro hw2 hq) hw3)) h4

section statements
attribute [local instance] etcdNetExtsReal

/-- **The etcd deployments' statements under a clock assumption, from proofs over the restricted clock**:
`etcdEnvAssumption.and B` over `etcdNetExtsReal`, from `Robust` over `etcdNetExtsStallC (clockSemStall R)`, for a
clock assumption `B` whose steps are readings that satisfy `R` (`hB`; see the file header). -/
theorem etcdNetExts_robust_clockR [lctx : GoLocalContext] [ElemExt Fs.fsExt] [ElemExt clockExt]
    (R : Option (w64 × Nat) → ClockRead → Prop) (B : Assumption)
    (hB : ∀ c c', B.step c c' → ExtStepAssumption (clockExtA R) c c')
    {crashing stable : List (Expr × state)} {g : GlobalState} {threads bound : Nat}
    (h : @Robust _ (etcdNetExtsStallC (clockSemStall R)) _ lctx crashing stable g threads bound) :
    RobustWithAssumption ((etcdEnvAssumption).and B) crashing stable g threads bound :=
  RobustWithAssumption.of_filtered_ex
    (fun c c' _ hs ha => distStep_of_ext
      (extA := fun ext op v σ e' σ' => (ext = Fs.fsExt.name → Fs.StepAssumption.and etcdSQ (Fs.NoFileMax allIo)
        op v (extLocal Fs.fsExt σ.world) e' (extLocal Fs.fsExt σ'.world)) ∧ clockExtA R ext op v σ e' σ')
      (fun _ _ _ _ _ _ _ _ hx hA => etcdNetExtsR_extStep_env R hx hA.1 hA.2) hs
      (extStepAssumption_and ha.1 (hB c c' ha.2)))
    (fun _ _ hc hq => etcdNetExtsR_crash_env R hc hq.1)
    (fun _ _ _ _ _ _ hx => etcdNetExtsR_extStep_ex R hx) (fun h => h) (fun _ h => h) h

/-- **Form (B): the statement under `etcdClockEnvAssumptionWhen P`, from one proof over `etcdNetExtsLt P`**
(see the file header). -/
theorem etcdNetExts_robust_clockWhen [lctx : GoLocalContext] [ElemExt Fs.fsExt] [ElemExt clockExt] (P : Prop)
    {crashing stable : List (Expr × state)} {g : GlobalState} {threads bound : Nat}
    (h : @Robust _ (etcdNetExtsLt P) _ lctx crashing stable g threads bound) :
    RobustWithAssumption (etcdClockEnvAssumptionWhen P) crashing stable g threads bound :=
  etcdNetExts_robust_clockR (etcdClockR P) _ (fun _ _ ha => clockWhen_extA ha) h

/-- **Form (B), by cases on `P`** (the route for a proof split by deployment class): where `P` holds, a proof over
the clock restricted by S3's condition (`etcdNetExtsStallC (clockSemStall Clock.ReadingCond)`, at which every reading
satisfies it, `clockSemStall_sat`); where it fails, a proof over the proofs' usual semantics `etcdNetExtsStall`
(`etcdNetExts_robust_stall`, `RobustWithAssumption.and_left`: the clock part assumes nothing more). -/
theorem etcdNetExts_robust_clockWhen_cases [lctx : GoLocalContext] [hfs : ElemExt Fs.fsExt] [ElemExt clockExt]
    (P : Prop) {crashing stable : List (Expr × state)} {g : GlobalState} {threads bound : Nat}
    (hT : P → @Robust _ (etcdNetExtsStallC (clockSemStall Clock.ReadingCond)) _ lctx crashing stable g threads bound)
    (hF : ¬ P → @Robust _ etcdNetExtsStall _ lctx crashing stable g threads bound) :
    RobustWithAssumption (etcdClockEnvAssumptionWhen P) crashing stable g threads bound := by
  by_cases hP : P
  · exact etcdNetExts_robust_clockR Clock.ReadingCond _ (fun _ _ ha => clockWhen_extA_of hP ha) (hT hP)
  · exact RobustWithAssumption.and_left (etcdNetExts_robust_stall (hfs := hfs) (hF hP))

end statements

end transfer

end EtcdGrove
end Perennial

end
