/-
The program logic's specs hold for any semantics of the extension whose steps are steps of the
extension's own (`FsStep`) and which keeps a step wherever `FsStep` has one (`FsSemOk`): a semantics
that restricts the extension's steps by a premise on the executions (an assumption about the
environment: `Assumptions.lean`'s `fsSemWithS`) and keeps a step from every state `FsStep` has one
from. The specs
are stated over a semantics `S` with `[FsSemOk]`; `fs_semantics` is one. Untrusted.

Since 2026-12-06 (`notes/wal-hdl-room.md`, step 1) a step of `S` may also be a **stall** of a `pwrite`,
`ftruncate` or `fallocate` end (`StallOp`, `FsSelfStep`): the proof-only stall of `fsSemStall`
(`Stall.lean`), where an assumption on steps leaves the real semantics' steps none. The call steps to
`stallLoop`, a pure expression that only ever steps to itself, nothing else changing: it never returns
and never panics, and its weakest precondition holds of any postcondition with no resource
(`World.lean`'s `wp_stallLoop`), so a lifting lemma's continuation handles the stall by giving the
files' world back unchanged, whatever the caller did with its own resources. A step of any other
operation is an `FsStep` (`FsSemOk.step_sub`).
-/
module

public import GooseLang.Ext.Fs.Impl

@[expose] public section

noncomputable section

namespace Perennial
namespace Fs

/-- The calls a stall may stop: the second steps of `pwrite`, `ftruncate` and `fallocate`, where
`NoFileMax` may leave no step. -/
def StallOp (o : String) : Prop := o = "PWriteFinish" ∨ o = "FtruncateFinish" ∨ o = "FallocFinish"

/-- What a stalled call steps to: `(rec f _ := f #()) #()`, which only ever steps to itself. -/
def stallLoop [GooseExts] : Expr :=
  App (Val (RecV (.BNamed "f") .BAnon (App (Var "f") (Val (LitV LitUnit))))) (Val (LitV LitUnit))

/-- **A stall of a `StallOp`**: the call steps to `stallLoop`, nothing changing (the shape of
`fsSemStall`'s stall, `Stall.lean`'s `FsStallStep`, without its condition). -/
def FsSelfStep [GooseExts] (o : String) (_v : val) (h : GMap Loc (NonAtomic val)) (st : OsState)
    (e' : Expr) (h' : GMap Loc (NonAtomic val)) (st' : OsState) : Prop :=
  StallOp o ∧ e' = stallLoop ∧ h' = h ∧ st' = st

/-- `S`'s steps are `FsStep`s or a `StallOp`'s stall (`FsSelfStep`), and `S` has a step from every state (with mappings that do not
overlap, as every reachable state's) and operation `FsStep` has one from. -/
class FsSemOk [S : ExtSemantics fsExt] : Prop where
  step_or_self : ∀ [GooseExts] [GoGlobalContext] {tf : GoTypeFns} (o : String) (v : val)
    (h : GMap Loc (NonAtomic val)) (st : OsState) (g : Unit) (e' : Expr)
    (h' : GMap Loc (NonAtomic val)) (st' : OsState) (g' : Unit),
    S.step tf o v h st g e' h' st' g' →
      FsStep o v h st g e' h' st' g' ∨ FsSelfStep o v h st e' h' st'
  step_ex : ∀ [GooseExts] [GoGlobalContext] {tf : GoTypeFns} (o : String) (v : val)
    (h : GMap Loc (NonAtomic val)) (st : OsState) (g : Unit) (e' : Expr)
    (h' : GMap Loc (NonAtomic val)) (st' : OsState) (g' : Unit),
    (∀ l i b i' b', MapsTo st l i b → MapsTo st l i' b' → i = i' ∧ b = b') →
    FsStep o v h st g e' h' st' g' →
      ∃ e'' h'' st'' g'', S.step tf o v h st g e'' h'' st'' g''

/-- A step of an operation other than a `StallOp` is an `FsStep`. -/
theorem FsSemOk.step_sub [S : ExtSemantics fsExt] [FsSemOk] [GooseExts] [GoGlobalContext]
    {tf : GoTypeFns} (o : String) (v : val)
    (h : GMap Loc (NonAtomic val)) (st : OsState) (g : Unit) (e' : Expr)
    (h' : GMap Loc (NonAtomic val)) (st' : OsState) (g' : Unit)
    (hs : S.step tf o v h st g e' h' st' g')
    (hn : ¬ StallOp o := by first | decide | (simp only [StallOp]; decide) | simp_all [StallOp]) :
    FsStep o v h st g e' h' st' g' :=
  (FsSemOk.step_or_self o v h st g e' h' st' g' hs).resolve_right (fun hx => hn hx.1)

instance fs_semantics_ok : @FsSemOk fs_semantics where
  step_or_self _ _ _ _ _ _ _ _ _ hs := .inl hs
  step_ex _ _ _ _ _ _ _ _ _ _ hs := ⟨_, _, _, _, hs⟩

end Fs
end Perennial

end
