/-
The program logic over the semantics restricted by premises (`Assumptions.lean`, `fsSemWithS SQ Q`).
The program logic's specs hold over it when `SQ` keeps a step from every
state `FsStep` has one from (`StepKeeps`, giving `FsSemOk`). Untrusted.
-/
module

public import GooseLang.Ext.Fs.CrashTok
public import GooseLang.Ext.Fs.Assumptions

@[expose] public section

noncomputable section

namespace Perennial
namespace Fs

/-- `SQ` keeps a step from every state, with mappings that do not overlap, that `FsStep` has one
from. -/
def StepKeeps (SQ : StepAssumption) : Prop :=
  ∀ [GooseExts] [GoGlobalContext] (o : String) (v : val) (h : GMap Loc (NonAtomic val))
    (st : OsState) (e' : Expr) (h' : GMap Loc (NonAtomic val)) (st' : OsState),
    (∀ l i b i' b', MapsTo st l i b → MapsTo st l i' b' → i = i' ∧ b = b') →
    FsStep o v h st () e' h' st' () →
      ∃ e'' h'' st'', FsStep o v h st () e'' h'' st'' () ∧ SQ o v st e'' st''

theorem fsSemWithS_ok (SQ : StepAssumption) (Q : OsState → OsState → Prop) (hk : StepKeeps SQ) :
    letI := fsSemWithS SQ Q; FsSemOk := by
  letI := fsSemWithS SQ Q
  refine ⟨fun _ _ _ _ _ _ _ _ _ hs => .inl hs.1, ?_⟩
  intro _ _ _ o v h st g e' h' st' g' hd hs
  cases g; cases g'
  obtain ⟨e'', h'', st'', h1, h2⟩ := hk o v h st e' h' st' hd hs
  exact ⟨e'', h'', st'', (), h1, h2⟩

/-- Every step of the semantics satisfies `SQ`, or is a `StallOp`'s step to itself (`FsSelfStep`,
the stall of `fsSemStall`, since 2026-12-06): what a proof over `fsSemWithS SQ Q` or
`fsSemStall SQ Q` may use of the premise on steps (`wp_os_stepX`'s continuation gets the semantics'
step). -/
class FsStepSat (SQ : StepAssumption) [S : ExtSemantics fsExt] : Prop where
  sat_or_self : ∀ [GooseExts] [GoGlobalContext] {tf : GoTypeFns} (o : String) (v : val)
    (h : GMap Loc (NonAtomic val)) (st : OsState) (g : Unit) (e' : Expr)
    (h' : GMap Loc (NonAtomic val)) (st' : OsState) (g' : Unit),
    S.step tf o v h st g e' h' st' g' → SQ o v st e' st' ∨ FsSelfStep o v h st e' h' st'

/-- A step of an operation other than a `StallOp` satisfies `SQ`. -/
theorem FsStepSat.sat {SQ : StepAssumption} [S : ExtSemantics fsExt] [hsat : FsStepSat SQ]
    [GooseExts] [GoGlobalContext] {tf : GoTypeFns} (o : String) (v : val)
    (h : GMap Loc (NonAtomic val)) (st : OsState) (g : Unit) (e' : Expr)
    (h' : GMap Loc (NonAtomic val)) (st' : OsState) (g' : Unit)
    (hs : S.step tf o v h st g e' h' st' g')
    (hn : ¬ StallOp o := by first | decide | (simp only [StallOp]; decide) | simp_all [StallOp]) :
    SQ o v st e' st' :=
  (hsat.sat_or_self o v h st g e' h' st' g' hs).resolve_right (fun hx => hn hx.1)

theorem fsSemWithS_sat (SQ : StepAssumption) (Q : OsState → OsState → Prop) :
    letI := fsSemWithS SQ Q; FsStepSat SQ := by
  letI := fsSemWithS SQ Q
  exact ⟨fun _ _ _ _ _ _ _ _ _ hs => .inl hs.2⟩

/-- The crash interpretation of a semantics `S` whose crashes are `OsCrash`es under the premise `Q`
(`fsSemWithS SQ Q`, `fsSemStall SQ Q`: `hc` by `fun _ _ h => h`): as under the premise `Q` alone (steps
are no part of it). -/
@[instance_reducible] def fs_crash_interpS (S : ExtSemantics fsExt) (Q : OsState → OsState → Prop)
    (hc : ∀ st st', S.crash st st' → OsCrash st st' ∧ Q st st') :
    @ExtCrashInterp fsExt S fs_interp :=
  @ExtCrashInterp.mk fsExt S fs_interp (fun hL hL' => osLocalCrashStart Q hL hL')
    (fun _ hPre hL st st' hcr =>
      os_local_crash hL Q hPre st st' (hc st st' hcr).1 (hc st st' hcr).2)

/-- The ghost state can be allocated for every initial state of `fsSemWithS SQ Q` (its `initLocal`
is `fs_semantics`'s, `FsInit`, which is `fs_interp`'s `initP`; `fs_init_compat`'s). -/
theorem fs_init_compatS (SQ : StepAssumption) (Q : OsState → OsState → Prop) :
    @ExtInitCompat fsExt (fsSemWithS SQ Q) fs_interp :=
  @ExtInitCompat.mk fsExt (fsSemWithS SQ Q) fs_interp (fun _ _ => trivial) (fun _ _ h => h)

end Fs
end Perennial

end
