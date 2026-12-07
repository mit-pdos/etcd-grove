/-
Lean-first (no Rocq counterpart).

# Statements over Linux files under environment assumptions, from the proofs (#50)

A program with Linux files alone (`Fs.fsExts`: the file extension and Go's reflection) is stated over
the extensions' own semantics (`Fs.fsExtsSemantics`), for the executions that satisfy
`Fs.EnvAssumption SQ Q` (`GooseLang/Ext/Fs/EnvAssumption.lean`); its proof is over the file extension restricted by
the same conditions (`Fs.fsExtsSemanticsWithS SQ Q`, with `Fs.fsSemWithS SQ Q`: step `FsStep ∧ SQ`,
crash `OsCrash ∧ Q`). `fsExts_robust` turns the latter into the former
(`RobustWithAssumption.of_filtered`, `Robustness/Transfer.lean`), as `etcdstart/EnvTransfer.lean` does
for the etcd deployments. Untrusted: a proof device.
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


section fs
attribute [local instance] fsExts
variable [GoGlobalContext]

/-- A real extension step that satisfies `SQ` when it is the file extension's is one of
`fsExtsSemanticsWithS SQ Q`. -/
theorem fsExts_extStep_env (SQ : StepAssumption) (Q : OsState → OsState → Prop) [ElemExt fsExt]
    {ext op : String} {v : val} {σ : state} {g : GlobalState} {e' : Expr} {σ' : state}
    {g' : GlobalState} (h : @extStep _ fsExtsSemantics _ ext op v (σ, g) e' (σ', g'))
    (ha : ext = fsExt.name → SQ op v (extLocal fsExt σ.world) e' (extLocal fsExt σ'.world)) :
    @extStep _ (fsExtsSemanticsWithS SQ Q) _ ext op v (σ, g) e' (σ', g') := by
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
    exact ⟨h', s', g'', And.intro hs hq, rfl⟩
  | there m => cases m with
    | here => exact hst
    | there m => cases m with
      | here => exact hst
      | there m => cases m

/-- An extension step of `fsExtsSemanticsWithS SQ Q` is a real one. -/
theorem fsExts_extStep_sub (SQ : StepAssumption) (Q : OsState → OsState → Prop) {ext op : String}
    {v : val} {σg : CfgState} {e' : Expr} {σg' : CfgState}
    (h : @extStep _ (fsExtsSemanticsWithS SQ Q) _ ext op v σg e' σg') :
    @extStep _ fsExtsSemantics _ ext op v σg e' σg' := by
  unfold extStep at h ⊢
  obtain ⟨E, hE, hst⟩ := h
  refine ⟨E, hE, ?_⟩
  generalize ExtIn.ofNamed hE = m at hst ⊢
  change ExtIn E [fsExt, reflectExt, clockExt] at m
  cases m with
  | here =>
    unfold extStepAt at hst ⊢
    obtain ⟨h', s', g'', hs, heq⟩ := hst
    exact ⟨h', s', g'', And.left hs, heq⟩
  | there m => cases m with
    | here => exact hst
    | there m => cases m with
      | here => exact hst
      | there m => cases m

/-- A real crash that satisfies `Q` is one of `fsExtsSemanticsWithS SQ Q`. -/
theorem fsExts_crash_env (SQ : StepAssumption) (Q : OsState → OsState → Prop) [ElemExt fsExt]
    {σ σ' : state} (h : @Crash _ fsExtsSemantics σ σ')
    (hq : Q (extLocal fsExt σ.world) (extLocal fsExt σ'.world)) :
    @Crash _ (fsExtsSemanticsWithS SQ Q) σ σ' := by
  obtain ⟨h1, h2, hw, h4⟩ := h
  obtain ⟨hw1, hw2⟩ := hw
  exact @Crash.mk _ (fsExtsSemanticsWithS SQ Q) σ σ' h1 h2 (And.intro (And.intro hw1 hq) hw2) h4

/-- **A statement over Linux files under `Fs.EnvAssumption SQ Q`, from a proof over
`fsExtsSemanticsWithS SQ Q`** (see the file header). -/
theorem fsExts_robust (SQ : StepAssumption) (Q : OsState → OsState → Prop) [lctx : GoLocalContext]
    [hfs : ElemExt fsExt] {crashing stable : List (Expr × state)} {g : GlobalState}
    {threads bound : Nat}
    (h : @Robust _ (fsExtsSemanticsWithS SQ Q) _ lctx crashing stable g threads bound) :
    @RobustWithAssumption _ fsExtsSemantics _ lctx (@Fs.EnvAssumption _ fsExtsSemantics _ hfs SQ Q)
      crashing stable g threads bound :=
  RobustWithAssumption.of_filtered
    (fun _ _ _ hs ha => distStep_of_ext
      (fun _ _ _ _ _ _ _ _ hx hA => fsExts_extStep_env SQ Q hx hA) hs ha)
    (fun _ _ hc hq => fsExts_crash_env SQ Q hc hq)
    (fun _ _ _ _ _ _ hx => fsExts_extStep_sub SQ Q hx) (fun h => h) (fun _ h => h) h

/-- **`fsExts_robust` under a narrower assumption**: a statement under `Fs.EnvAssumption SQ Q` gives it
under `Fs.EnvAssumption (StepAssumption.and SQ SQ') Q`, which covers fewer executions (the WAL tester's
`NoFileMax`, #50 7436803699). -/
theorem fsExts_robust_and (SQ SQ' : StepAssumption) (Q : OsState → OsState → Prop) [lctx : GoLocalContext]
    [hfs : ElemExt fsExt] {crashing stable : List (Expr × state)} {g : GlobalState}
    {threads bound : Nat}
    (h : @Robust _ (fsExtsSemanticsWithS SQ Q) _ lctx crashing stable g threads bound) :
    @RobustWithAssumption _ fsExtsSemantics _ lctx
      (@Fs.EnvAssumption _ fsExtsSemantics _ hfs (StepAssumption.and SQ SQ') Q)
      crashing stable g threads bound := by
  letI := fsExtsSemantics
  refine RobustWithAssumption.mono
    (A := @Fs.EnvAssumption _ fsExtsSemantics _ hfs (StepAssumption.and SQ SQ') Q)
    (A' := @Fs.EnvAssumption _ fsExtsSemantics _ hfs SQ Q) ?_ (fun _ _ hc => hc) (fsExts_robust SQ Q h)
  intro c c' ha
  exact ExtStepAssumption.mono (fun _ _ _ _ _ _ hx hn => (hx hn).1) ha

end fs

end Fs
end Perennial

end
