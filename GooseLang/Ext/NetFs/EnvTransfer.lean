/-
Lean-first (no Rocq counterpart).

# Networked programs with Linux files under environment assumptions, from the proofs (#50, #88)

A deployment whose machines run `kvraftExts` (`Adequacy.lean`: the net extension, the Linux file
extension, Go's reflection) is stated over the extensions' own semantics (`kvraftExtsSemantics`), for
the executions that satisfy `Fs.EnvAssumption SQ Q` (`GooseLang/Ext/Fs/EnvAssumption.lean`); its proof
is over the file extension restricted by the same conditions (`kvraftExtsWithS SQ Q`: the net
extension's and reflection's own semantics, the file extension's `Fs.fsSemWithS SQ Q`, step
`FsStep ∧ SQ`, crash `OsCrash ∧ Q`). This module gives, for any `SQ` and `Q`:

* `kvraftExtsWithS SQ Q`, its `HasExt` instances (net, file at `fsSemWithS SQ Q`, reflection) and its
  crash interpretation `kvraftExtsCrashInterpS SQ Q` (the file extension's `Fs.fs_crash_interpS SQ Q`,
  the net extension's and reflection's own, which leave nothing);
* `kvraftExts_crashStart_splitS`: the crash resources split as `Net.robust_of_dist_crash_adequacy_fsT`
  asks, into the file extension's at the crash premise `Q` and `emp`;
* `kvraftExts_initR`: the interpretations' conditions on the initial states, and every crashing
  machine's `FsInit`, from `Robust`'s own premises (`fsSemWithS`'s `initLocal` is `FsInit`);
* `kvraftExts_robust`: the transfer, a proof of `Robust` over `kvraftExtsWithS SQ Q` gives the
  statement `RobustWithAssumption (Fs.EnvAssumption SQ Q)` over `kvraftExtsSemantics`
  (`Robustness.RobustWithAssumption.of_filtered`), the three lemmas of `etcdstart/EnvTransfer.lean`'s
  `etcdNetExts_robust` at this list.

General in `SQ` and `Q`: written for `bbolt_etcd_robust` (`examples/bbolt/etcdapi`, at `etcdSQ` and
`bbolt.BoltCrashDb`; `etcdapiSemantics` is `kvraftExtsWithS etcdSQ bbolt.BoltCrashDb`), and meant to be
reused by every other deployment over `kvraftExts` stated under `Fs.EnvAssumption` (bbolt's `netscw`
workload, `notes/bbolt-netscw-proof-plan.md`). Untrusted: a proof device.
-/
module

public import Robustness.Transfer
public import GooseLang.Ext.NetFs.Adequacy
public import GooseLang.Ext.Fs.EnvAssumption
public import GooseLang.Ext.Fs.FilteredSem

@[expose] public section

noncomputable section

namespace Perennial
namespace NetFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Robustness

attribute [local instance] kvraftExts

/-- **The proofs' semantics of `kvraftExts` under `SQ` and `Q`**: the net extension's own (every fault
it allows), the file extension's restricted by `SQ` on steps and `Q` on crashes (`Fs.fsSemWithS SQ Q`),
reflection's own (stateless). -/
@[reducible] def kvraftExtsWithS (SQ : Fs.StepAssumption) (Q : Fs.OsState → Fs.OsState → Prop) :
    GooseSemantics :=
  ⟨(Net.net_semantics, Fs.fsSemWithS SQ Q, reflect_semantics, clock_semantics, ⟨⟩)⟩

/-- The crash interpretations of `kvraftExtsWithS SQ Q`: the net extension's (nothing), the file
extension's at `fsSemWithS SQ Q` (`Fs.fs_crash_interpS SQ Q`: as under the crash premise `Q`),
reflection's (nothing). -/
@[reducible] def kvraftExtsCrashInterpS (SQ : Fs.StepAssumption) (Q : Fs.OsState → Fs.OsState → Prop) :
    letI := kvraftExtsWithS SQ Q; letI := kvraftExtsInterp; GooseCrashInterp :=
  letI := kvraftExtsWithS SQ Q; letI := kvraftExtsInterp
  ⟨(Net.net_crash_interp, Fs.fs_crash_interpS (Fs.fsSemWithS SQ Q) Q (fun _ _ h => h), reflect_crash_interp, clock_crash_interp, ⟨⟩)⟩

set_option linter.defProp false in
/-- The programs have the net extension, with the restricted semantics (by computation). -/
@[reducible] def kvraftExtsWithS_hasNet (SQ : Fs.StepAssumption) (Q : Fs.OsState → Fs.OsState → Prop) :
    letI := kvraftExtsWithS SQ Q; letI := kvraftExtsInterp; HasExt Net.netExt :=
  letI := kvraftExtsWithS SQ Q; letI := kvraftExtsInterp
  { registered := rfl, sem_eq := rfl, interp_eq := rfl }

set_option linter.defProp false in
/-- The programs have the Linux file extension, at `fsSemWithS SQ Q` (by computation): the specs,
stated over a semantics with `FsSemOk` (`Fs.fsSemWithS_ok`), apply to it. -/
@[reducible] def kvraftExtsWithS_hasFs (SQ : Fs.StepAssumption) (Q : Fs.OsState → Fs.OsState → Prop) :
    letI := kvraftExtsWithS SQ Q; letI := kvraftExtsInterp; letI := Fs.fsSemWithS SQ Q;
      HasExt Fs.fsExt :=
  letI := kvraftExtsWithS SQ Q; letI := kvraftExtsInterp; letI := Fs.fsSemWithS SQ Q
  { registered := rfl, sem_eq := rfl, interp_eq := rfl }

set_option linter.defProp false in
/-- The programs have Go's reflection extension, with the restricted semantics (by computation). -/
@[reducible] def kvraftExtsWithS_hasReflect (SQ : Fs.StepAssumption)
    (Q : Fs.OsState → Fs.OsState → Prop) :
    letI := kvraftExtsWithS SQ Q; letI := kvraftExtsInterp; HasExt reflectExt :=
  letI := kvraftExtsWithS SQ Q; letI := kvraftExtsInterp
  { registered := rfl, sem_eq := rfl, interp_eq := rfl }

set_option linter.defProp false in
/-- The programs have the clock extension (`clockExt`, Perennial's: the machines' monotonic
clocks, which `time.now` reads; by computation). -/
@[reducible] def kvraftExtsWithS_hasClock (SQ : Fs.StepAssumption)
    (Q : Fs.OsState → Fs.OsState → Prop) :
    letI := kvraftExtsWithS SQ Q; letI := kvraftExtsInterp; HasExt clockExt :=
  letI := kvraftExtsWithS SQ Q; letI := kvraftExtsInterp
  { registered := rfl, sem_eq := rfl, interp_eq := rfl }

/-- The interpretations of `kvraftExtsWithS SQ Q` accept every initial state of the semantics
(`kvraftInitCompat` with the file extension's `Fs.fs_init_compatS`). -/
theorem kvraftInitCompatS (SQ : Fs.StepAssumption) (Q : Fs.OsState → Fs.OsState → Prop) :
    letI := kvraftExtsWithS SQ Q; letI := kvraftExtsInterp; GooseInitCompat :=
  letI := kvraftExtsWithS SQ Q; letI := kvraftExtsInterp
  ⟨Net.net_init_compat, Fs.fs_init_compatS SQ Q, reflect_init_compat, clock_init_compat, trivial⟩

/-- **The crash resources of `kvraftExtsWithS SQ Q` split** as `Net.robust_of_dist_crash_adequacy_fsT`
asks: the file extension's (crash premise `Q`) and nothing else (the net extension's and reflection's
are `emp`). -/
theorem kvraftExts_crashStart_splitS (SQ : Fs.StepAssumption) (Q : Fs.OsState → Fs.OsState → Prop)
    {GF : BundledGFunctors} :
    letI := kvraftExtsWithS SQ Q; letI := kvraftExtsInterp; letI := kvraftExtsCrashInterpS SQ Q
    letI := Fs.fsSemWithS SQ Q; letI := kvraftExtsWithS_hasFs SQ Q
    ∀ L L' : GooseLocalGS GF, extsCrashStart L L' ⊢
      Fs.osLocalCrashStart Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) ∗ iprop(emp) := by
  letI := kvraftExtsWithS SQ Q; letI := kvraftExtsInterp; letI := kvraftExtsCrashInterpS SQ Q
  letI := Fs.fsSemWithS SQ Q; letI := kvraftExtsWithS_hasFs SQ Q
  intro L L'
  show iprop(iprop(emp) ∗
    (Fs.osLocalCrashStart Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) ∗
      (iprop(emp) ∗ (iprop(emp) ∗ iprop(emp))))) ⊢ _
  iintro ⟨-, Hf, -⟩
  isplitl [Hf]
  · iexact Hf
  · iempintro

/-- **The interpretations' conditions on the machines' initial states, and every crashing machine's
`FsInit`, from `Robust`'s premises alone**: `fsSemWithS`'s `initLocal` is `FsInit`, so
`extsInitLocal` gives each machine's files (as `etcdNetExts_initR`). -/
theorem kvraftExts_initR (SQ : Fs.StepAssumption) (Q : Fs.OsState → Fs.OsState → Prop)
    [GoGlobalContext] (g : GlobalState) (crashing stable : List (Expr × state)) :
    letI := kvraftExtsWithS SQ Q; letI := kvraftExtsInterp; letI := Fs.fsSemWithS SQ Q
    letI := kvraftExtsWithS_hasFs SQ Q
    extsInitGlobal g → (∀ m, m ∈ crashing ++ stable → extsInitLocal m.2 g) →
      extsInitgP g.globalWorld ∧
      (∀ m, m ∈ crashing ++ stable → extsInitP m.2.world g.globalWorld) ∧
      ∀ m, m ∈ crashing → Fs.FsInit (extLocal Fs.fsExt m.2.world) := by
  letI := kvraftExtsWithS SQ Q; letI := kvraftExtsInterp; letI := Fs.fsSemWithS SQ Q
  letI := kvraftExtsWithS_hasFs SQ Q
  intro hg hl
  exact ⟨extsInitgP_of_init (kvraftInitCompatS SQ Q) hg,
    fun m hm => extsInitP_of_init (kvraftInitCompatS SQ Q) (hl m hm),
    fun m hm => (hl m (List.mem_append_left _ hm)).2.1⟩

/-! ## The transfer to the statement over the extensions' own semantics -/

section transfer
variable [GoGlobalContext] (SQ : Fs.StepAssumption) (Q : Fs.OsState → Fs.OsState → Prop)

/-- A real extension step that satisfies `SQ` when it is the file extension's is one of
`kvraftExtsWithS SQ Q`. -/
theorem kvraftExts_extStep_env [ElemExt Fs.fsExt] {ext op : String} {v : val} {σ : state}
    {g : GlobalState} {e' : Expr} {σ' : state} {g' : GlobalState}
    (h : @extStep _ kvraftExtsSemantics _ ext op v (σ, g) e' (σ', g'))
    (ha : ext = Fs.fsExt.name → SQ op v (extLocal Fs.fsExt σ.world) e' (extLocal Fs.fsExt σ'.world)) :
    @extStep _ (kvraftExtsWithS SQ Q) _ ext op v (σ, g) e' (σ', g') := by
  unfold extStep at h ⊢
  obtain ⟨E, hE, hst⟩ := h
  refine ⟨E, hE, ?_⟩
  have hn : E.name = ext := extNamed_name hE
  generalize ExtIn.ofNamed hE = m at hst ⊢
  change ExtIn E [Net.netExt, Fs.fsExt, reflectExt, clockExt] at m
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

/-- An extension step of `kvraftExtsWithS SQ Q` is a real one. -/
theorem kvraftExts_extStep_sub {ext op : String} {v : val} {σg : CfgState} {e' : Expr}
    {σg' : CfgState} (h : @extStep _ (kvraftExtsWithS SQ Q) _ ext op v σg e' σg') :
    @extStep _ kvraftExtsSemantics _ ext op v σg e' σg' := by
  unfold extStep at h ⊢
  obtain ⟨E, hE, hst⟩ := h
  refine ⟨E, hE, ?_⟩
  generalize ExtIn.ofNamed hE = m at hst ⊢
  change ExtIn E [Net.netExt, Fs.fsExt, reflectExt, clockExt] at m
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

/-- A real crash that satisfies `Q` is one of `kvraftExtsWithS SQ Q`. -/
theorem kvraftExts_crash_env [ElemExt Fs.fsExt] {σ σ' : state}
    (h : @Crash _ kvraftExtsSemantics σ σ')
    (hq : Q (extLocal Fs.fsExt σ.world) (extLocal Fs.fsExt σ'.world)) :
    @Crash _ (kvraftExtsWithS SQ Q) σ σ' := by
  obtain ⟨h1, h2, hw, h4⟩ := h
  obtain ⟨hw1, hw2, hw3⟩ := hw
  exact @Crash.mk _ (kvraftExtsWithS SQ Q) σ σ' h1 h2
    (And.intro hw1 (And.intro (And.intro hw2 hq) hw3)) h4

/-- **A statement over `kvraftExts` under `Fs.EnvAssumption SQ Q`, from a proof over
`kvraftExtsWithS SQ Q`** (see the file header). -/
theorem kvraftExts_robust [lctx : GoLocalContext] [hfs : ElemExt Fs.fsExt]
    {crashing stable : List (Expr × state)} {g : GlobalState} {threads bound : Nat}
    (h : @Robust _ (kvraftExtsWithS SQ Q) _ lctx crashing stable g threads bound) :
    @RobustWithAssumption _ kvraftExtsSemantics _ lctx
      (@Fs.EnvAssumption _ kvraftExtsSemantics _ hfs SQ Q) crashing stable g threads bound :=
  RobustWithAssumption.of_filtered
    (fun _ _ _ hs ha => distStep_of_ext
      (fun _ _ _ _ _ _ _ _ hx hA => kvraftExts_extStep_env SQ Q hx hA) hs ha)
    (fun _ _ hc hq => kvraftExts_crash_env SQ Q hc hq)
    (fun _ _ _ _ _ _ hx => kvraftExts_extStep_sub SQ Q hx) (fun h => h) (fun _ h => h) h

end transfer

end NetFs
end Perennial

end
