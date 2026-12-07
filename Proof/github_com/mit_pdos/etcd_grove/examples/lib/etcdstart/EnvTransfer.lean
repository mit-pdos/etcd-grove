/- Lean-first (no Rocq counterpart).

# The etcd deployments' statements under their environment assumptions, from the proofs (#50)

The statements are `RobustWithAssumption etcdEnvAssumption …` over each extension's own semantics
(`etcdNetExtsReal`, `etcdFsExtsReal`); the proofs are over the file extension restricted by the same
conditions (`etcdNetExtsSemantics`, `etcdFsExtsSemantics`, with `etcdFsSem = Fs.fsSemWithS etcdSQ etcdCQ`).
`etcdNetExts_robust` and `etcdFsExts_robust` turn a proof of `Robust` over the latter into the
statement over the former (`Robustness.RobustWithAssumption.of_filtered`, `Robustness/Transfer.lean`):

* a real step that satisfies `etcdEnvAssumption` is a step of the restricted semantics: an extension
  step of the file extension that satisfies `etcdSQ` is one of `etcdFsSem`'s (`FsStep ∧ etcdSQ`), every
  other extension's step is the same in both, and a real crash that satisfies `etcdCQ` is one of
  `etcdFsSem`'s (`OsCrash ∧ etcdCQ`);
* a step of the restricted semantics is a real one (`FsStep ∧ etcdSQ` is an `FsStep`);
* the initial states are the same (`FsInit`, both semantics' `initLocal`).

`etcdEnvAssumption`'s `NoFileMax` (2026-12-05, #50 7436803699) is not a filter of `etcdFsSem`: a covered
step satisfies `etcdSQ`, which is all these use of it. The restricted semantics with it as a filter has
calls with no step (a `pwrite` at `maxBytes`), and so gets a proof-only stall there
(`GooseLang/Ext/Fs/Stall.lean`): `etcdNetExtsStall`, `etcdFsExtsStall` below, and `etcdNetExts_robust_stall`,
`etcdFsExts_robust_stall`, the same transfer from proofs over them (`of_filtered_ex`: a covered step is
one of their real steps, never the stall, and where they stall the real semantics has a step). No proof
is over them yet: the WAL's, which would drop the `EFBIG` case, need the program logic to admit the stall.

Untrusted: a proof device.
-/
module

public import Robustness.Transfer
public import GooseLang.Ext.Fs.Stall
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NetExts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Robustness

/-! ## With the proof-only stall (`GooseLang/Ext/Fs/Stall.lean`) -/

/-- The file extension restricted by all of `etcdEnvAssumption`'s conditions on steps (`NoFileMax`
included) and on crashes, with the proof-only stall where they leave a call no step. -/
@[reducible] def etcdFsSemStall : ExtSemantics Fs.fsExt :=
  Fs.fsSemStall (Fs.StepAssumption.and etcdSQ (Fs.NoFileMax allIo)) etcdCQ

section net
attribute [local instance] etcdNetExts
variable [GoGlobalContext]

/-- A real extension step that satisfies `etcdSQ` when it is the file extension's is one of
`etcdNetExtsSemantics`. -/
theorem etcdNetExts_extStep_env [ElemExt Fs.fsExt] {ext op : String} {v : val} {σ : state}
    {g : GlobalState} {e' : Expr} {σ' : state} {g' : GlobalState}
    (h : @extStep _ etcdNetExtsReal _ ext op v (σ, g) e' (σ', g'))
    (ha : ext = Fs.fsExt.name →
      etcdSQ op v (extLocal Fs.fsExt σ.world) e' (extLocal Fs.fsExt σ'.world)) :
    @extStep _ etcdNetExtsSemantics _ ext op v (σ, g) e' (σ', g') := by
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
      exact ⟨h', s', g'', And.intro hs hq, rfl⟩
    | there m => cases m with
      | here => exact hst
      | there m => cases m with
        | here => exact hst
        | there m => cases m with
          | here => exact hst
          | there m => cases m

/-- An extension step of `etcdNetExtsSemantics` is a real one. -/
theorem etcdNetExts_extStep_sub {ext op : String} {v : val} {σg : CfgState} {e' : Expr}
    {σg' : CfgState} (h : @extStep _ etcdNetExtsSemantics _ ext op v σg e' σg') :
    @extStep _ etcdNetExtsReal _ ext op v σg e' σg' := by
  unfold extStep at h ⊢
  obtain ⟨E, hE, hst⟩ := h
  refine ⟨E, hE, ?_⟩
  generalize ExtIn.ofNamed hE = m at hst ⊢
  change ExtIn E [idIssueExt, Fs.fsExt, Net.netExt, reflectExt, clockExt] at m
  cases m with
  | here => exact hst
  | there m => cases m with
    | here =>
      unfold extStepAt at hst ⊢
      obtain ⟨h', s', g'', hs, heq⟩ := hst
      exact ⟨h', s', g'', And.left hs, heq⟩
    | there m => cases m with
      | here => exact hst
      | there m => cases m with
        | here => exact hst
        | there m => cases m with
          | here => exact hst
          | there m => cases m

/-- A real crash that satisfies `etcdCQ` is one of `etcdNetExtsSemantics`. -/
theorem etcdNetExts_crash_env [ElemExt Fs.fsExt] {σ σ' : state}
    (h : @Crash _ etcdNetExtsReal σ σ')
    (hq : etcdCQ (extLocal Fs.fsExt σ.world) (extLocal Fs.fsExt σ'.world)) :
    @Crash _ etcdNetExtsSemantics σ σ' := by
  obtain ⟨h1, h2, hw, h4⟩ := h
  obtain ⟨hw1, hw2, hw3⟩ := hw
  exact @Crash.mk _ etcdNetExtsSemantics σ σ' h1 h2 (And.intro hw1 (And.intro (And.intro hw2 hq) hw3)) h4

/-- **The etcd deployments' statements, from proofs over `etcdNetExtsSemantics`** (see the file
header). -/
theorem etcdNetExts_robust [lctx : GoLocalContext] [hfs : ElemExt Fs.fsExt]
    {crashing stable : List (Expr × state)} {g : GlobalState} {threads bound : Nat}
    (h : @Robust _ etcdNetExtsSemantics _ lctx crashing stable g threads bound) :
    @RobustWithAssumption _ etcdNetExtsReal _ lctx (@etcdEnvAssumption _ etcdNetExtsReal _ hfs)
      crashing stable g threads bound :=
  RobustWithAssumption.of_filtered
    (fun _ _ _ hs ha => distStep_of_ext
      (fun _ _ _ _ _ _ _ _ hx hA => etcdNetExts_extStep_env hx (fun hn => And.left (hA hn))) hs ha)
    (fun _ _ hc hq => etcdNetExts_crash_env hc hq)
    (fun _ _ _ _ _ _ hx => etcdNetExts_extStep_sub hx) (fun h => h) (fun _ h => h) h

/-- The etcd deployments' extensions, the file extension's semantics `etcdFsSemStall`. -/
@[reducible] def etcdNetExtsStall : GooseSemantics :=
  ⟨(idIssue_semantics, etcdFsSemStall, Net.net_semantics, reflect_semantics, clock_semantics, ⟨⟩)⟩

/-- A real extension step that satisfies `etcdEnvAssumption`'s condition on steps is one of
`etcdNetExtsStall` (never its stall). -/
theorem etcdNetExtsStall_extStep_env [ElemExt Fs.fsExt] {ext op : String} {v : val} {σ : state}
    {g : GlobalState} {e' : Expr} {σ' : state} {g' : GlobalState}
    (h : @extStep _ etcdNetExtsReal _ ext op v (σ, g) e' (σ', g'))
    (ha : ext = Fs.fsExt.name → Fs.StepAssumption.and etcdSQ (Fs.NoFileMax allIo) op v
      (extLocal Fs.fsExt σ.world) e' (extLocal Fs.fsExt σ'.world)) :
    @extStep _ etcdNetExtsStall _ ext op v (σ, g) e' (σ', g') := by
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
          | here => exact hst
          | there m => cases m

/-- An extension step of `etcdNetExtsStall` from a state gives a real one from it. -/
theorem etcdNetExtsStall_extStep_ex {ext op : String} {v : val} {σg : CfgState} {e' : Expr}
    {σg' : CfgState} (h : @extStep _ etcdNetExtsStall _ ext op v σg e' σg') :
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
          | here => exact ⟨e', σg', hst⟩
          | there m => cases m

/-- A real crash that satisfies `etcdCQ` is one of `etcdNetExtsStall`. -/
theorem etcdNetExtsStall_crash_env [ElemExt Fs.fsExt] {σ σ' : state}
    (h : @Crash _ etcdNetExtsReal σ σ')
    (hq : etcdCQ (extLocal Fs.fsExt σ.world) (extLocal Fs.fsExt σ'.world)) :
    @Crash _ etcdNetExtsStall σ σ' := by
  obtain ⟨h1, h2, hw, h4⟩ := h
  obtain ⟨hw1, hw2, hw3⟩ := hw
  exact @Crash.mk _ etcdNetExtsStall σ σ' h1 h2 (And.intro hw1 (And.intro (And.intro hw2 hq) hw3)) h4

/-- **The etcd deployments' statements, from proofs over `etcdNetExtsStall`** (see the file header). -/
theorem etcdNetExts_robust_stall [lctx : GoLocalContext] [hfs : ElemExt Fs.fsExt]
    {crashing stable : List (Expr × state)} {g : GlobalState} {threads bound : Nat}
    (h : @Robust _ etcdNetExtsStall _ lctx crashing stable g threads bound) :
    @RobustWithAssumption _ etcdNetExtsReal _ lctx (@etcdEnvAssumption _ etcdNetExtsReal _ hfs)
      crashing stable g threads bound :=
  RobustWithAssumption.of_filtered_ex
    (fun _ _ _ hs ha => distStep_of_ext
      (fun _ _ _ _ _ _ _ _ hx hA => etcdNetExtsStall_extStep_env hx hA) hs ha)
    (fun _ _ hc hq => etcdNetExtsStall_crash_env hc hq)
    (fun _ _ _ _ _ _ hx => etcdNetExtsStall_extStep_ex hx) (fun h => h) (fun _ h => h) h

end net

section fs
attribute [local instance] etcdFsExts
variable [GoGlobalContext]

/-- A real extension step that satisfies `etcdSQ` when it is the file extension's is one of
`etcdFsExtsSemantics`. -/
theorem etcdFsExts_extStep_env [ElemExt Fs.fsExt] {ext op : String} {v : val} {σ : state}
    {g : GlobalState} {e' : Expr} {σ' : state} {g' : GlobalState}
    (h : @extStep _ etcdFsExtsReal _ ext op v (σ, g) e' (σ', g'))
    (ha : ext = Fs.fsExt.name →
      etcdSQ op v (extLocal Fs.fsExt σ.world) e' (extLocal Fs.fsExt σ'.world)) :
    @extStep _ etcdFsExtsSemantics _ ext op v (σ, g) e' (σ', g') := by
  unfold extStep at h ⊢
  obtain ⟨E, hE, hst⟩ := h
  refine ⟨E, hE, ?_⟩
  have hn : E.name = ext := extNamed_name hE
  generalize ExtIn.ofNamed hE = m at hst ⊢
  change ExtIn E [idIssueExt, Fs.fsExt, reflectExt, clockExt] at m
  cases m with
  | here => exact hst
  | there m => cases m with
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

/-- An extension step of `etcdFsExtsSemantics` is a real one. -/
theorem etcdFsExts_extStep_sub {ext op : String} {v : val} {σg : CfgState} {e' : Expr}
    {σg' : CfgState} (h : @extStep _ etcdFsExtsSemantics _ ext op v σg e' σg') :
    @extStep _ etcdFsExtsReal _ ext op v σg e' σg' := by
  unfold extStep at h ⊢
  obtain ⟨E, hE, hst⟩ := h
  refine ⟨E, hE, ?_⟩
  generalize ExtIn.ofNamed hE = m at hst ⊢
  change ExtIn E [idIssueExt, Fs.fsExt, reflectExt, clockExt] at m
  cases m with
  | here => exact hst
  | there m => cases m with
    | here =>
      unfold extStepAt at hst ⊢
      obtain ⟨h', s', g'', hs, heq⟩ := hst
      exact ⟨h', s', g'', And.left hs, heq⟩
    | there m => cases m with
      | here => exact hst
      | there m => cases m with
        | here => exact hst
        | there m => cases m

/-- A real crash that satisfies `etcdCQ` is one of `etcdFsExtsSemantics`. -/
theorem etcdFsExts_crash_env [ElemExt Fs.fsExt] {σ σ' : state}
    (h : @Crash _ etcdFsExtsReal σ σ')
    (hq : etcdCQ (extLocal Fs.fsExt σ.world) (extLocal Fs.fsExt σ'.world)) :
    @Crash _ etcdFsExtsSemantics σ σ' := by
  obtain ⟨h1, h2, hw, h4⟩ := h
  obtain ⟨hw1, hw2, hw3⟩ := hw
  exact @Crash.mk _ etcdFsExtsSemantics σ σ' h1 h2 (And.intro hw1 (And.intro (And.intro hw2 hq) hw3)) h4

/-- **The etcd single-machine statements over `etcdFsExts`, from proofs over `etcdFsExtsSemantics`**
(see the file header). -/
theorem etcdFsExts_robust [lctx : GoLocalContext] [hfs : ElemExt Fs.fsExt]
    {crashing stable : List (Expr × state)} {g : GlobalState} {threads bound : Nat}
    (h : @Robust _ etcdFsExtsSemantics _ lctx crashing stable g threads bound) :
    @RobustWithAssumption _ etcdFsExtsReal _ lctx (@etcdEnvAssumption _ etcdFsExtsReal _ hfs)
      crashing stable g threads bound :=
  RobustWithAssumption.of_filtered
    (fun _ _ _ hs ha => distStep_of_ext
      (fun _ _ _ _ _ _ _ _ hx hA => etcdFsExts_extStep_env hx (fun hn => And.left (hA hn))) hs ha)
    (fun _ _ hc hq => etcdFsExts_crash_env hc hq)
    (fun _ _ _ _ _ _ hx => etcdFsExts_extStep_sub hx) (fun h => h) (fun _ h => h) h

/-- The etcd single-machine programs' extensions, the file extension's semantics `etcdFsSemStall`. -/
@[reducible] def etcdFsExtsStall : GooseSemantics :=
  ⟨(idIssue_semantics, etcdFsSemStall, reflect_semantics, clock_semantics, ⟨⟩)⟩

/-- A real extension step that satisfies `etcdEnvAssumption`'s condition on steps is one of
`etcdFsExtsStall` (never its stall). -/
theorem etcdFsExtsStall_extStep_env [ElemExt Fs.fsExt] {ext op : String} {v : val} {σ : state}
    {g : GlobalState} {e' : Expr} {σ' : state} {g' : GlobalState}
    (h : @extStep _ etcdFsExtsReal _ ext op v (σ, g) e' (σ', g'))
    (ha : ext = Fs.fsExt.name → Fs.StepAssumption.and etcdSQ (Fs.NoFileMax allIo) op v
      (extLocal Fs.fsExt σ.world) e' (extLocal Fs.fsExt σ'.world)) :
    @extStep _ etcdFsExtsStall _ ext op v (σ, g) e' (σ', g') := by
  unfold extStep at h ⊢
  obtain ⟨E, hE, hst⟩ := h
  refine ⟨E, hE, ?_⟩
  have hn : E.name = ext := extNamed_name hE
  generalize ExtIn.ofNamed hE = m at hst ⊢
  change ExtIn E [idIssueExt, Fs.fsExt, reflectExt, clockExt] at m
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
        | there m => cases m

/-- An extension step of `etcdFsExtsStall` from a state gives a real one from it. -/
theorem etcdFsExtsStall_extStep_ex {ext op : String} {v : val} {σg : CfgState} {e' : Expr}
    {σg' : CfgState} (h : @extStep _ etcdFsExtsStall _ ext op v σg e' σg') :
    ∃ e'' σg'', @extStep _ etcdFsExtsReal _ ext op v σg e'' σg'' := by
  unfold extStep at h
  obtain ⟨E, hE, hst⟩ := h
  suffices H : ∃ e'' σg'', @extStepAt _ etcdFsExtsReal _ E (ExtIn.ofNamed hE) op v σg e'' σg'' by
    obtain ⟨e'', σg'', H⟩ := H
    exact ⟨e'', σg'', E, hE, H⟩
  generalize ExtIn.ofNamed hE = m at hst ⊢
  change ExtIn E [idIssueExt, Fs.fsExt, reflectExt, clockExt] at m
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
        | there m => cases m

/-- A real crash that satisfies `etcdCQ` is one of `etcdFsExtsStall`. -/
theorem etcdFsExtsStall_crash_env [ElemExt Fs.fsExt] {σ σ' : state}
    (h : @Crash _ etcdFsExtsReal σ σ')
    (hq : etcdCQ (extLocal Fs.fsExt σ.world) (extLocal Fs.fsExt σ'.world)) :
    @Crash _ etcdFsExtsStall σ σ' := by
  obtain ⟨h1, h2, hw, h4⟩ := h
  obtain ⟨hw1, hw2, hw3⟩ := hw
  exact @Crash.mk _ etcdFsExtsStall σ σ' h1 h2 (And.intro hw1 (And.intro (And.intro hw2 hq) hw3)) h4

/-- **The etcd single-machine statements over `etcdFsExts`, from proofs over `etcdFsExtsStall`** (see the file header). -/
theorem etcdFsExts_robust_stall [lctx : GoLocalContext] [hfs : ElemExt Fs.fsExt]
    {crashing stable : List (Expr × state)} {g : GlobalState} {threads bound : Nat}
    (h : @Robust _ etcdFsExtsStall _ lctx crashing stable g threads bound) :
    @RobustWithAssumption _ etcdFsExtsReal _ lctx (@etcdEnvAssumption _ etcdFsExtsReal _ hfs)
      crashing stable g threads bound :=
  RobustWithAssumption.of_filtered_ex
    (fun _ _ _ hs ha => distStep_of_ext
      (fun _ _ _ _ _ _ _ _ hx hA => etcdFsExtsStall_extStep_env hx hA) hs ha)
    (fun _ _ hc hq => etcdFsExtsStall_crash_env hc hq)
    (fun _ _ _ _ _ _ hx => etcdFsExtsStall_extStep_ex hx) (fun h => h) (fun _ h => h) h

end fs

end EtcdGrove
end Perennial

end
