/-
Lean-first (no Rocq counterpart).

# A restricted file semantics with a proof-only stall (#50, 7436803699)

An environment assumption may leave a call no step at all: `NoFileMax` (`GooseLang/Ext/Fs/Assumptions.lean`)
excludes every outcome of the second step of a `pwrite` that starts at or past `maxBytes`, and of a
resize past it (the semantics has only `EFBIG` there). The semantics restricted by such an assumption
(`fsSemWithS SQ Q`: step `FsStep ∧ SQ`) then has a thread stuck where the real one is not, which no
proof can show not stuck. `fsSemStall SQ Q` is that semantics with one step more, **a proof-only
stall**: at the second step of a `pwrite`, `ftruncate` or `fallocate` (`StallOp`) from a state where the
real semantics has a step and none satisfies `SQ`, the call steps to `stallLoop`, a pure expression
that only ever steps to itself, nothing changing (`FsStallStep`). It is Upamanyu's choice on #50 (a stall, not `AngelicExit`).

It is not a step of the real semantics and never a covered one: a covered step satisfies `SQ`, so it is a
step of `fsSemStall`'s first kind (`fsExtsStall_extStep_env`). What the transfer needs of it is only
that a real step exists where it does (`fsSemStall_step_ex`): a thread not stuck in `fsSemStall` is not
stuck in the real semantics (`Robustness.noPanics_ex`). So `fsExts_robust_stall` turns `Robust` over
`fsSemStall` into `RobustWithAssumption (Fs.EnvAssumption SQ Q)` over the real semantics
(`RobustWithAssumption.of_filtered_ex`, `Robustness/Transfer.lean`); `etcdstart/EnvTransfer.lean` does
the same for the etcd deployments' extensions (`etcdNetExts_robust_stall`, `etcdFsExts_robust_stall`).

Untrusted: a proof device. Nothing here is part of a statement. (The program logic admits the stall since 2026-12-06,
`FsSemOk`'s `FsSelfStep` arm: `fsSemStall_ok`, `fsSemStall_sat`.)
-/
module

public import Robustness.Transfer
public import GooseLang.Ext.Fs.EnvAssumption
public import GooseLang.Ext.Fs.AdequacyS
public import GooseLang.Ext.Fs.NoMapLockErr

@[expose] public section

noncomputable section

namespace Perennial
namespace Fs

open Robustness


/-- **The proof-only stall**: the call `o` on `v` (one of `StallOp`'s), from a state where the real
semantics has a step (`FsStep`) and none satisfies `SQ`, steps to `stallLoop` (`SemOk.lean`: an
expression that only ever steps to itself), the heap and the state unchanged. -/
def FsStallStep [GooseExts] [GoGlobalContext] (SQ : StepAssumption) (o : String) (v : val)
    (h : GMap Loc (NonAtomic val)) (st : OsState) (e' : Expr) (h' : GMap Loc (NonAtomic val))
    (st' : OsState) : Prop :=
  StallOp o ∧ (∃ e0 h0 st0, FsStep o v h st () e0 h0 st0 ()) ∧
    (∀ e0 h0 st0, FsStep o v h st () e0 h0 st0 () → ¬ SQ o v st e0 st0) ∧
    e' = stallLoop ∧ h' = h ∧ st' = st

/-- **The semantics restricted by `SQ` and `Q`, with the proof-only stall**: `fsSemWithS SQ Q`'s steps
(`FsStep ∧ SQ`) and `FsStallStep SQ`; its crashes and initial states are `fsSemWithS`'s. -/
@[instance_reducible] def fsSemStall (SQ : StepAssumption) (Q : OsState → OsState → Prop) :
    ExtSemantics fsExt where
  step _ o v h st _ e' h' st' _ :=
    (FsStep o v h st () e' h' st' () ∧ SQ o v st e' st') ∨ FsStallStep SQ o v h st e' h' st'
  crash st st' := OsCrash st st' ∧ Q st st'
  initLocal st _ := FsInit st

/-- A step of `fsSemStall` is one of the real semantics, or the real semantics has a step from the
same state. -/
theorem fsSemStall_step_ex [GooseExts] [GoGlobalContext] (SQ : StepAssumption) (Q : OsState → OsState → Prop)
    {o : String} {v : val} {h : GMap Loc (NonAtomic val)} {st : OsState} {e' : Expr}
    {h' : GMap Loc (NonAtomic val)} {st' : OsState}
    (hs : (FsStep o v h st () e' h' st' () ∧ SQ o v st e' st') ∨ FsStallStep SQ o v h st e' h' st') :
    ∃ e'' h'' st'', FsStep o v h st () e'' h'' st'' () := by
  rcases hs with ⟨hs, -⟩ | ⟨-, hex, -⟩
  · exact ⟨_, _, _, hs⟩
  · exact hex

/-- `SQ` keeps a step of every call but a `StallOp`'s (`StepKeeps` off the stalls): where the stall stands
in for the steps `SQ` excludes. -/
def StepKeepsNS (SQ : StepAssumption) : Prop :=
  ∀ [GooseExts] [GoGlobalContext] (o : String) (v : val) (h : GMap Loc (NonAtomic val))
    (st : OsState) (e' : Expr) (h' : GMap Loc (NonAtomic val)) (st' : OsState), ¬ StallOp o →
    (∀ l i b i' b', MapsTo st l i b → MapsTo st l i' b' → i = i' ∧ b = b') →
    FsStep o v h st () e' h' st' () →
      ∃ e'' h'' st'', FsStep o v h st () e'' h'' st'' () ∧ SQ o v st e'' st''

/-- **`SQ ∧ NoFileMax S` keeps every call's step but a `StallOp`'s** when `SQ` keeps every call's step:
`NoFileMax` constrains only `StallOp`s (the etcd deployments' `etcdSQ ∧ NoFileMax allIo`). -/
theorem stepKeepsNS_noFileMax (SQ : StepAssumption) (S : IoSet) (hk : StepKeeps SQ) :
    StepKeepsNS (StepAssumption.and SQ (NoFileMax S)) := by
  intro _ _ o v h st e' h' st' ho huniq hs
  obtain ⟨e'', h'', st'', hs'', hq⟩ := hk o v h st e' h' st' huniq hs
  refine ⟨e'', h'', st'', hs'', hq, ?_⟩
  intro _ t c _ _
  exact ⟨fun hpw => (ho (Or.inl hpw)).elim, fun hr => (ho (Or.inr hr)).elim⟩

/-- **The program logic holds of `fsSemStall SQ Q`** when `SQ` keeps every call's step but a
`StallOp`'s: a step of it is an `FsStep` or a stall (`FsSelfStep`), and where `FsStep` has a step it
has one, the stall when no step satisfies `SQ`. -/
theorem fsSemStall_ok (SQ : StepAssumption) (Q : OsState → OsState → Prop) (hk : StepKeepsNS SQ) :
    letI := fsSemStall SQ Q; FsSemOk := by
  letI := fsSemStall SQ Q
  refine ⟨?_, ?_⟩
  · intro _ _ _ o v h st g e' h' st' g' hs
    cases g; cases g'
    rcases hs with ⟨hs, -⟩ | ⟨ho, -, -, he, hh, hst⟩
    · exact .inl hs
    · exact .inr ⟨ho, he, hh, hst⟩
  · intro _ _ _ o v h st g e' h' st' g' hd hs
    cases g; cases g'
    by_cases ho : StallOp o
    · by_cases hq : ∃ e'' h'' st'', FsStep o v h st () e'' h'' st'' () ∧ SQ o v st e'' st''
      · obtain ⟨e'', h'', st'', h1, h2⟩ := hq
        exact ⟨e'', h'', st'', (), .inl ⟨h1, h2⟩⟩
      · exact ⟨_, _, _, (), .inr ⟨ho, ⟨_, _, _, hs⟩,
          fun e0 h0 st0 h1 h2 => hq ⟨e0, h0, st0, h1, h2⟩, rfl, rfl, rfl⟩⟩
    · obtain ⟨e'', h'', st'', h1, h2⟩ := hk o v h st e' h' st' ho hd hs
      exact ⟨e'', h'', st'', (), .inl ⟨h1, h2⟩⟩

/-- Every step of `fsSemStall SQ Q` satisfies `SQ` or is a stall. -/
theorem fsSemStall_sat (SQ : StepAssumption) (Q : OsState → OsState → Prop) :
    letI := fsSemStall SQ Q; FsStepSat SQ := by
  letI := fsSemStall SQ Q
  refine ⟨fun o v h st g e' h' st' g' hs => ?_⟩
  cases g; cases g'
  rcases hs with ⟨-, hq⟩ | ⟨ho, -, -, he, hh, hst⟩
  · exact .inl hq
  · exact .inr ⟨ho, he, hh, hst⟩

/-- The semantics of a program with Linux files, the file extension's restricted by `SQ` and `Q`, with
the proof-only stall. -/
@[reducible] def fsExtsSemanticsStall (SQ : StepAssumption) (Q : OsState → OsState → Prop) :
    @GooseSemantics fsExts := @GooseSemantics.mk fsExts (fsSemStall SQ Q, reflect_semantics, clock_semantics, ⟨⟩)

section fs
attribute [local instance] fsExts
variable [GoGlobalContext]

/-- A real extension step that satisfies `SQ` when it is the file extension's is one of
`fsExtsSemanticsStall SQ Q` (never its stall). -/
theorem fsExtsStall_extStep_env (SQ : StepAssumption) (Q : OsState → OsState → Prop) [ElemExt fsExt]
    {ext op : String} {v : val} {σ : state} {g : GlobalState} {e' : Expr} {σ' : state}
    {g' : GlobalState} (h : @extStep _ fsExtsSemantics _ ext op v (σ, g) e' (σ', g'))
    (ha : ext = fsExt.name → SQ op v (extLocal fsExt σ.world) e' (extLocal fsExt σ'.world)) :
    @extStep _ (fsExtsSemanticsStall SQ Q) _ ext op v (σ, g) e' (σ', g') := by
  unfold extStep at h ⊢
  obtain ⟨E, hE, hst⟩ := h
  refine ⟨E, hE, ?_⟩
  have hn : E.name = ext := extNamed_name hE
  generalize ExtIn.ofNamed hE = m at hst ⊢
  change ExtIn E [fsExt, reflectExt, clockExt] at m
  cases m with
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
      | there m => cases m

/-- An extension step of `fsExtsSemanticsStall SQ Q` from a state gives a real one from it. -/
theorem fsExtsStall_extStep_ex (SQ : StepAssumption) (Q : OsState → OsState → Prop) {ext op : String}
    {v : val} {σg : CfgState} {e' : Expr} {σg' : CfgState}
    (h : @extStep _ (fsExtsSemanticsStall SQ Q) _ ext op v σg e' σg') :
    ∃ e'' σg'', @extStep _ fsExtsSemantics _ ext op v σg e'' σg'' := by
  unfold extStep at h
  obtain ⟨E, hE, hst⟩ := h
  suffices H : ∃ e'' σg'', @extStepAt _ fsExtsSemantics _ E (ExtIn.ofNamed hE) op v σg e'' σg'' by
    obtain ⟨e'', σg'', H⟩ := H
    exact ⟨e'', σg'', E, hE, H⟩
  generalize ExtIn.ofNamed hE = m at hst ⊢
  change ExtIn E [fsExt, reflectExt, clockExt] at m
  cases m with
  | here =>
    unfold extStepAt at hst ⊢
    obtain ⟨h', s', g'', hs, -⟩ := hst
    obtain ⟨e'', h'', st'', hr⟩ := fsSemStall_step_ex SQ Q hs
    exact ⟨e'', _, h'', st'', (), hr, rfl⟩
  | there m => cases m with
    | here => exact ⟨e', σg', hst⟩
    | there m => cases m with
      | here => exact ⟨e', σg', hst⟩
      | there m => cases m

/-- A real crash that satisfies `Q` is one of `fsExtsSemanticsStall SQ Q`. -/
theorem fsExtsStall_crash_env (SQ : StepAssumption) (Q : OsState → OsState → Prop) [ElemExt fsExt]
    {σ σ' : state} (h : @Crash _ fsExtsSemantics σ σ')
    (hq : Q (extLocal fsExt σ.world) (extLocal fsExt σ'.world)) :
    @Crash _ (fsExtsSemanticsStall SQ Q) σ σ' := by
  obtain ⟨h1, h2, hw, h4⟩ := h
  obtain ⟨hw1, hw2⟩ := hw
  exact @Crash.mk _ (fsExtsSemanticsStall SQ Q) σ σ' h1 h2 (And.intro (And.intro hw1 hq) hw2) h4

/-- **A statement over Linux files under `Fs.EnvAssumption SQ Q`, from a proof over
`fsExtsSemanticsStall SQ Q`** (see the file header): a covered step is one of its real steps, never its
stall, and where it stalls the real semantics has a step. -/
theorem fsExts_robust_stall (SQ : StepAssumption) (Q : OsState → OsState → Prop) [lctx : GoLocalContext]
    [hfs : ElemExt fsExt] {crashing stable : List (Expr × state)} {g : GlobalState}
    {threads bound : Nat}
    (h : @Robust _ (fsExtsSemanticsStall SQ Q) _ lctx crashing stable g threads bound) :
    @RobustWithAssumption _ fsExtsSemantics _ lctx (@Fs.EnvAssumption _ fsExtsSemantics _ hfs SQ Q)
      crashing stable g threads bound :=
  RobustWithAssumption.of_filtered_ex
    (fun _ _ _ hs ha => distStep_of_ext
      (fun _ _ _ _ _ _ _ _ hx hA => fsExtsStall_extStep_env SQ Q hx hA) hs ha)
    (fun _ _ hc hq => fsExtsStall_crash_env SQ Q hc hq)
    (fun _ _ _ _ _ _ hx => fsExtsStall_extStep_ex SQ Q hx) (fun h => h) (fun _ h => h) h

end fs

end Fs
end Perennial

end
