/- Lean-first (no Rocq counterpart).

# The etcd deployments' statements under their environment assumptions, from the proofs (#50)

The statements are `RobustWithAssumption etcdEnvAssumption …` over each extension's own semantics
(`etcdNetExtsReal`, `etcdFsExtsReal`); the proofs are over the file extension restricted by the same
conditions, with a proof-only stall where they leave a call no step (`etcdNetExtsStall`, `etcdFsExtsStall`,
over `etcdFsSemStall = Fs.fsSemStall (etcdSQ ∧ NoFileMax allIo) etcdCQ`, `FsExts.lean`;
`GooseLang/Ext/Fs/Stall.lean`). `etcdNetExts_robust_stall` and `etcdFsExts_robust_stall` turn a proof of
`Robust` over the latter into the statement over the former (`Robustness.RobustWithAssumption.of_filtered_ex`,
`Robustness/Transfer.lean`):

* a real step that satisfies `etcdEnvAssumption` is a step of the restricted semantics, never its stall: an
  extension step of the file extension that satisfies `etcdSQ ∧ NoFileMax allIo` is one of `etcdFsSemStall`'s
  first kind (`FsStep ∧ …`), every other extension's step is the same in both, and a real crash that
  satisfies `etcdCQ` is one of `etcdFsSemStall`'s (`OsCrash ∧ etcdCQ`);
* where the restricted semantics has a step (the stall included), the real one has a step from the same
  state (`Fs.fsSemStall_step_ex`);
* the initial states are the same (`FsInit`, both semantics' `initLocal`).

Since 2026-12-06 (`notes/wal-hdl-room.md`, step 2) every etcd deployment's proof is over the stall semantics;
until then over `etcdFsSem = Fs.fsSemWithS etcdSQ etcdCQ` (no `NoFileMax`, no stall), with the transfers
`etcdNetExts_robust`/`etcdFsExts_robust` (`of_filtered`), retired with it.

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

section net
attribute [local instance] etcdNetExts
variable [GoGlobalContext]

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
  change ExtIn E [idIssueExt, Fs.fsExt, Net.netExt, reflectExt, clockExt, sha256Ext sha256NoFilter] at m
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
  change ExtIn E [idIssueExt, Fs.fsExt, Net.netExt, reflectExt, clockExt, sha256Ext sha256NoFilter] at m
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
