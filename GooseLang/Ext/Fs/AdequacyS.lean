/-
Crash adequacy for a program with Linux files under premises on its executions: on the extension's
steps (`SQ`) and on crashes (`Q`), `fsSemWithS SQ Q` (`Assumptions.lean`). The proof of the program
is over the restricted semantics, which the specs hold over when `SQ` keeps a step (`FsSemOk`,
`fsSemWithS_ok`). Untrusted.
-/
module

public import GooseLang.Ext.Fs.Adequacy
public import GooseLang.Ext.Fs.FilteredSem
public import Perennial.GooseLang.AdequacyAlong

@[expose] public section

noncomputable section

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

attribute [local instance] fsExts fsExtsInterp fsExts_hasReflect fsExts_hasClock

/-! ## Crash adequacy under premises on steps and crashes -/

/-- The semantics of a program with Linux files, steps restricted by `SQ` and crashes by `Q`. -/
@[reducible] def fsExtsSemanticsWithS (SQ : StepAssumption) (Q : OsState → OsState → Prop) :
    @GooseSemantics fsExts := @GooseSemantics.mk fsExts (fsSemWithS SQ Q, reflect_semantics, clock_semantics, ⟨⟩)

@[reducible] def fsExtsCrashInterpWithS (SQ : StepAssumption) (Q : OsState → OsState → Prop) :
    @GooseCrashInterp fsExts (fsExtsSemanticsWithS SQ Q) fsExtsInterp :=
  @GooseCrashInterp.mk fsExts (fsExtsSemanticsWithS SQ Q) fsExtsInterp (fs_crash_interpS (fsSemWithS SQ Q) Q (fun _ _ h => h), reflect_crash_interp, clock_crash_interp, ⟨⟩)

set_option linter.defProp false in
/-- The program's extension is the file extension, with the restricted semantics: the specs, stated
over a semantics with `FsSemOk` (`fsSemWithS_ok`), apply to it. -/
@[reducible] def fsExtsWithS_hasFs (SQ : StepAssumption) (Q : OsState → OsState → Prop) :
    letI := fsExtsSemanticsWithS SQ Q; letI := fsSemWithS SQ Q; HasExt fsExt :=
  letI := fsExtsSemanticsWithS SQ Q; letI := fsSemWithS SQ Q
  { registered := rfl, sem_eq := rfl, interp_eq := rfl }

set_option linter.defProp false in
/-- The program has Go's reflection extension, with the restricted semantics (by computation). -/
@[reducible] def fsExtsWithS_hasReflect (SQ : StepAssumption) (Q : OsState → OsState → Prop) :
    letI := fsExtsSemanticsWithS SQ Q; HasExt reflectExt :=
  letI := fsExtsSemanticsWithS SQ Q
  { registered := rfl, sem_eq := rfl, interp_eq := rfl }

set_option linter.defProp false in
/-- The programs have the clock extension (`clockExt`, Perennial's: the machines' monotonic
clocks, which `time.now` reads; by computation). -/
@[reducible] def fsExtsWithS_hasClock (SQ : StepAssumption) (Q : OsState → OsState → Prop) :
    letI := fsExtsSemanticsWithS SQ Q; HasExt clockExt :=
  letI := fsExtsSemanticsWithS SQ Q
  { registered := rfl, sem_eq := rfl, interp_eq := rfl }

section adequacySQ
variable [GoGlobalContext] {GF : BundledGFunctors}

/-- The start resources of `[fsExt]`, as `fs_start`, for the restricted semantics. -/
theorem fs_startS (SQ : StepAssumption) (Q : OsState → OsState → Prop) (hk : StepKeeps SQ)
    [hG : HeapGS .hasLC GF] :
    letI := fsExtsSemanticsWithS SQ Q; letI := fsSemWithS SQ Q; letI := fsExtsWithS_hasFs SQ Q
    ∀ (σ : state) (_ : FsInit (extLocal fsExt σ.world)), (⊢ extsLocalStart (GF := GF) σ.world ={⊤}=∗
      ⌜(gooseOsGS (L := hG.goose_localGS)).env = (extLocal fsExt σ.world).env⌝ ∗
      osInv (L := hG.goose_localGS) ∗
      ([∗map] i ↦ f ∈ (extLocal fsExt σ.world).fs.files, osFileStart (L := hG.goose_localGS) i f) ∗
      osShared (L := hG.goose_localGS) (extLocal fsExt σ.world).fs.roots
        ((extLocal fsExt σ.world).fs.treeDur, [])) := by
  letI := fsExtsSemanticsWithS SQ Q; letI := fsSemWithS SQ Q; letI := fsExtsWithS_hasFs SQ Q
  haveI : FsSemOk := fsSemWithS_ok SQ Q hk
  intro σ h
  have Hl : extsLocalStart (GF := GF) σ.world ⊢
      osLocalStart (gooseOsGS (L := hG.goose_localGS)) (extLocal fsExt σ.world) :=
    sep_elim_left
  have hdisk : ∀ i f, (extLocal fsExt σ.world).fs.files !! i = some f →
      ∃ vs sz, f = OsFile.ofDisk vs sz := fun i f hf =>
    let ⟨img, sz, _, e⟩ := (h.2.2.2.2.2.2.1 i f hf).2; ⟨img, sz, e⟩
  iintro Hs
  icases Hl $$ Hs with Hs
  unfold osLocalStart
  icases Hs with ⟨%Henv, Hs⟩
  replace Henv := congrArg envOf Henv
  unfold osStart osStartF treeStart bytesMap metaMap
  icases Hs with ⟨⟨Hb, Hm, Hv⟩, Hd⟩
  ihave Hfs := start_files (gooseOsGS (L := hG.goose_localGS)) hdisk $$ [Hb Hm]
  · iframe
  imod osInv_alloc (L := hG.goose_localGS) ⊤ $$ Hv with #Hinv
  imod osSwitchKit_open (L := hG.goose_localGS) _ _ ⊤ $$ Hd with Hsh
  imodintro
  iframe Hinv Hsh
  isplitl []
  · ipureintro; exact Henv
  iapply BigSepM.bigSepM_mono (fun {i f} _ =>
    (fileStart_eq (L := hG.goose_localGS) i f).1) $$ Hfs


/-- **Crash adequacy for a program with Linux files, under a premise `SQ` on steps and `Q` on
crashes**: as `fsQ_crash_adequacy`, for executions of the semantics whose steps are `FsStep ∧ SQ`
and whose crashes are `OsCrash ∧ Q` (`fsExtsSemanticsWithS SQ Q`). The proof of each generation is
in the terms of that semantics (the specs hold over it when `SQ` keeps a step, `fsSemWithS_ok`), and
after a crash gets `crashRest Q`. With `SQ` true of every step, the executions are
`fsQ_crash_adequacy`'s. -/
theorem fsSQ_crash_adequacy (SQ : StepAssumption) (Q : OsState → OsState → Prop) (hk : StepKeeps SQ)
    [hPre : GooseGpreS GF] :
    letI := fsExtsSemanticsWithS SQ Q; letI := fsSemWithS SQ Q
    letI := fsExtsWithS_hasFs SQ Q
    ∀ (N T : Nat) (e : Expr) (σ : state) (g : GlobalState) (φ : val → Prop)
    (hφ : ∀ p, ¬ φ (PanicV p))
    (Hinit : FsInit (extLocal fsExt σ.world))
    (P : ∀ [GooseGlobalGS .hasLC GF], GooseLocalGS GF → IProp GF)
    (Hstart : ∀ [hG : HeapGS .hasLC GF],
      receiptBound GF = N →
      threadBound GF = T →
      hG.goose_localGS.goose_go_local_context = σ.goState.goLctx →
      (gooseOsGS (L := hG.goose_localGS)).env = (extLocal fsExt σ.world).env →
      ⊢ osInv (L := hG.goose_localGS) -∗
        ([∗map] i ↦ f ∈ (extLocal fsExt σ.world).fs.files,
          osFileStart (L := hG.goose_localGS) i f) -∗
        osShared (L := hG.goose_localGS) (extLocal fsExt σ.world).fs.roots
          ((extLocal fsExt σ.world).fs.treeDur, []) -∗
        ownGoState σ.goState.packageState ={⊤}=∗ P hG.goose_localGS)
    (Hwp : ∀ [hG : HeapGS .hasLC GF],
      receiptBound GF = N →
      threadBound GF = T →
      hG.goose_localGS.goose_go_local_context = σ.goState.goLctx →
      (gooseOsGS (L := hG.goose_localGS)).env = (extLocal fsExt σ.world).env →
      ⊢ P hG.goose_localGS -∗ threadTok ={⊤}=∗
        WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜φ v⌝ }} ∗
        ∀ (L' : GooseLocalGS GF) (V' : Hist), crashed (hC := hG.goose_localGS.goose_crashGS) -∗
          osInv (L := L') -∗
          crashRest Q (gooseOsGS (L := hG.goose_localGS)) (gooseOsGS (L := L')) [] false V' -∗
          ownGoState (hG := L'.goose_go_stateGS) ∅ -∗ £ 1 ={⊤}=∗ P L')
    (n : Nat) (κs : List Observation) (t2 : List Expr) (σ2 : CfgState) (b : Bool)
    (Hsteps : @RealCrashNsteps fsExts (fsExtsSemanticsWithS SQ Q) _ e n
      ([e], ((σ, g) : CfgState)) κs (t2, σ2) b)
    (Hbound : n < N) (Hthreads : σ.threads = 1)
    (Hlive : @RealCrashThreadsBelow fsExts (fsExtsSemanticsWithS SQ Q) _ e T n
      ([e], ((σ, g) : CfgState))),
    (∀ v t2', t2 = Val v :: t2' → φ v) ∧
      (∀ e2, e2 ∈ t2 → @RealNotStuck fsExts (fsExtsSemanticsWithS SQ Q) _ e2 σ2) ∧
      (∀ e2, e2 ∈ t2 → ¬ UnrecoveredPanic e2) := by
  letI := fsExtsSemanticsWithS SQ Q; letI := fsSemWithS SQ Q; letI := fsExtsWithS_hasFs SQ Q
  haveI : FsSemOk := fsSemWithS_ok SQ Q hk
  intro N T e σ g φ hφ Hinit P Hstart Hwp n κs t2 σ2 b Hsteps Hbound Hthreads Hlive
  refine @goose_crash_adequacy fsExts fsExtsInterp (fsExtsSemanticsWithS SQ Q) _
    (fsExtsCrashInterpWithS SQ Q) GF hPre N T e σ g φ hφ ⟨trivial, trivial, trivial, trivial⟩ ⟨Hinit, trivial, trivial, trivial⟩
    (fun L => iprop(⌜(gooseOsGS (L := L)).env = (extLocal fsExt σ.world).env⌝ ∗ P L))
    ?_ ?_ n κs t2 σ2 b Hsteps Hbound Hthreads Hlive
  · intro hG HN HT Hlctx
    iintro _ Hs Hgs
    imod fs_startS SQ Q hk σ Hinit $$ Hs with ⟨%Henv, #Hinv, Hfs, Hd⟩
    imod Hstart HN HT Hlctx Henv $$ Hinv Hfs Hd Hgs with HP
    imodintro
    iframe HP
    ipureintro; exact Henv
  · intro hG HN HT Hlctx
    iintro ⟨%Henv, HP⟩ Htok
    imod Hwp HN HT Hlctx Henv $$ HP Htok with ⟨Hwp, Hcrash⟩
    imodintro
    iframe Hwp
    iintro %L' Hcr Hcs Hgs Hlc
    have Hc : @extsCrashStart fsExts (fsExtsSemanticsWithS SQ Q) fsExtsInterp
        (fsExtsCrashInterpWithS SQ Q) GF hG.goose_localGS L' ⊢
        osLocalCrashStart Q (gooseOsGS (L := hG.goose_localGS)) (gooseOsGS (L := L')) := by
      unfold extsCrashStart Exts.crashStart; exact sep_elim_left
    icases Hc $$ Hcs with Hcs
    unfold osLocalCrashStart osCrashStart
    icases Hcs with ⟨%Henv', Hv, %V', Hr⟩
    imod osInv_alloc (L := L') ⊤ $$ Hv with #Hinv
    imod Hcrash $$ %L' %V' Hcr Hinv Hr Hgs Hlc with HP
    imodintro
    iframe HP
    ipureintro; exact (congrArg envOf Henv').trans Henv


/-- `fsSQ_crash_adequacy` with the thread bound on the execution (Perennial's
`goose_crash_adequacy_below`): about every execution with crashes along which fewer than `T`
threads are live (`RealCrashNstepsBelow`), so the step count is not bounded by `T`. -/
theorem fsSQ_crash_adequacy_below (SQ : StepAssumption) (Q : OsState → OsState → Prop) (hk : StepKeeps SQ)
    [hPre : GooseGpreS GF] :
    letI := fsExtsSemanticsWithS SQ Q; letI := fsSemWithS SQ Q
    letI := fsExtsWithS_hasFs SQ Q
    ∀ (N T : Nat) (e : Expr) (σ : state) (g : GlobalState) (φ : val → Prop)
    (hφ : ∀ p, ¬ φ (PanicV p))
    (Hinit : FsInit (extLocal fsExt σ.world))
    (P : ∀ [GooseGlobalGS .hasLC GF], GooseLocalGS GF → IProp GF)
    (Hstart : ∀ [hG : HeapGS .hasLC GF],
      receiptBound GF = N →
      threadBound GF = T →
      hG.goose_localGS.goose_go_local_context = σ.goState.goLctx →
      (gooseOsGS (L := hG.goose_localGS)).env = (extLocal fsExt σ.world).env →
      ⊢ osInv (L := hG.goose_localGS) -∗
        ([∗map] i ↦ f ∈ (extLocal fsExt σ.world).fs.files,
          osFileStart (L := hG.goose_localGS) i f) -∗
        osShared (L := hG.goose_localGS) (extLocal fsExt σ.world).fs.roots
          ((extLocal fsExt σ.world).fs.treeDur, []) -∗
        ownGoState σ.goState.packageState ={⊤}=∗ P hG.goose_localGS)
    (Hwp : ∀ [hG : HeapGS .hasLC GF],
      receiptBound GF = N →
      threadBound GF = T →
      hG.goose_localGS.goose_go_local_context = σ.goState.goLctx →
      (gooseOsGS (L := hG.goose_localGS)).env = (extLocal fsExt σ.world).env →
      ⊢ P hG.goose_localGS -∗ threadTok ={⊤}=∗
        WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜φ v⌝ }} ∗
        ∀ (L' : GooseLocalGS GF) (V' : Hist), crashed (hC := hG.goose_localGS.goose_crashGS) -∗
          osInv (L := L') -∗
          crashRest Q (gooseOsGS (L := hG.goose_localGS)) (gooseOsGS (L := L')) [] false V' -∗
          ownGoState (hG := L'.goose_go_stateGS) ∅ -∗ £ 1 ={⊤}=∗ P L')
    (n : Nat) (κs : List Observation) (t2 : List Expr) (σ2 : CfgState) (b : Bool)
    (Hsteps : @RealCrashNstepsBelow fsExts (fsExtsSemanticsWithS SQ Q) _ e T n
      ([e], ((σ, g) : CfgState)) κs (t2, σ2) b)
    (Hbound : n < N) (Hthreads : σ.threads = 1),
    (∀ v t2', t2 = Val v :: t2' → φ v) ∧
      (∀ e2, e2 ∈ t2 → @RealNotStuck fsExts (fsExtsSemanticsWithS SQ Q) _ e2 σ2) ∧
      (∀ e2, e2 ∈ t2 → ¬ UnrecoveredPanic e2) := by
  letI := fsExtsSemanticsWithS SQ Q; letI := fsSemWithS SQ Q; letI := fsExtsWithS_hasFs SQ Q
  haveI : FsSemOk := fsSemWithS_ok SQ Q hk
  intro N T e σ g φ hφ Hinit P Hstart Hwp n κs t2 σ2 b Hsteps Hbound Hthreads
  refine @goose_crash_adequacy_below fsExts fsExtsInterp (fsExtsSemanticsWithS SQ Q) _
    (fsExtsCrashInterpWithS SQ Q) GF hPre N T e σ g φ hφ ⟨trivial, trivial, trivial, trivial⟩ ⟨Hinit, trivial, trivial, trivial⟩
    (fun L => iprop(⌜(gooseOsGS (L := L)).env = (extLocal fsExt σ.world).env⌝ ∗ P L))
    ?_ ?_ n κs t2 σ2 b Hsteps Hbound Hthreads
  · intro hG HN HT Hlctx
    iintro _ Hs Hgs
    imod fs_startS SQ Q hk σ Hinit $$ Hs with ⟨%Henv, #Hinv, Hfs, Hd⟩
    imod Hstart HN HT Hlctx Henv $$ Hinv Hfs Hd Hgs with HP
    imodintro
    iframe HP
    ipureintro; exact Henv
  · intro hG HN HT Hlctx
    iintro ⟨%Henv, HP⟩ Htok
    imod Hwp HN HT Hlctx Henv $$ HP Htok with ⟨Hwp, Hcrash⟩
    imodintro
    iframe Hwp
    iintro %L' Hcr Hcs Hgs Hlc
    have Hc : @extsCrashStart fsExts (fsExtsSemanticsWithS SQ Q) fsExtsInterp
        (fsExtsCrashInterpWithS SQ Q) GF hG.goose_localGS L' ⊢
        osLocalCrashStart Q (gooseOsGS (L := hG.goose_localGS)) (gooseOsGS (L := L')) := by
      unfold extsCrashStart Exts.crashStart; exact sep_elim_left
    icases Hc $$ Hcs with Hcs
    unfold osLocalCrashStart osCrashStart
    icases Hcs with ⟨%Henv', Hv, %V', Hr⟩
    imod osInv_alloc (L := L') ⊤ $$ Hv with #Hinv
    imod Hcrash $$ %L' %V' Hcr Hinv Hr Hgs Hlc with HP
    imodintro
    iframe HP
    ipureintro; exact (congrArg envOf Henv').trans Henv

end adequacySQ

end Fs
end Perennial

end
