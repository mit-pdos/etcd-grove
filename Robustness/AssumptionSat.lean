/-
Lean-first (no Rocq counterpart).

# Satisfiability witnesses of a top-level statement's assumptions

A top-level statement (`def X.spec : Prop`, `Spec/**/TopLevelRobustness.lean`) is
`∀ binders, Robust crashing stable g threads bound` (or `RobustWithAssumption step_assumption crashing
stable g threads bound`, with the same antecedents). If its assumptions, together with `Robust`'s own
antecedents (fresh machines in their extensions' initial states, `RobustStart`), cannot all hold,
the statement is vacuous. `assumption_sat% X.spec` is the proposition that they can:
older examples prove it by a theorem (no gate requires one: CLAUDE.md, "Top-level results and trust")

    theorem X.premisesSat : assumption_sat% X.spec := …

in `Proof/<the example's path>/TopLevelWitness.lean` (a part's under its root), which the build
checks. The proposition is computed from `X.spec`'s definition, so it cannot drift from the
statement. Walking `X.spec`'s `∀` binders in order:

* the definition's own parameters and the instance binders (`[sem : go.Semantics]`, the packages'
  `Assumptions`, …) stay universal: the witness must work for every instance;
* data binders (`σ`, `g`, `k`, `dir`, …) become `∃`;
* assumptions (binders whose type is a `Prop`) become conjuncts;
* a `let` is substituted into what follows;
* the conclusion `Robust crashing stable g threads bound` (or `RobustWithAssumption step_assumption
  crashing stable g threads bound`) becomes `RobustStart crashing stable g`.

Some binders are **left out** (with every binder whose type depends on one left out; a binder
kept may not depend on one left out):
* an assumption that mentions `HeapGS` or a constant of the namespace `Iris`: an Iris contract (class
  (a) of `notes/` and the coordinator's survey), which rule 36 turns into per-function axioms, not
  witnessed here;
* the binders named in `without [h₁, …]`: the witness's header says why each is left out,
  e.g. an opaque environment
  proposition (`apply.backendUnderQuota`), which no Lean proof can establish.

Untrusted: a witness only adds evidence; nothing uses it.
-/
module

public import Lean
public import Robustness.Statement

@[expose] public section

noncomputable section

namespace Perennial
namespace Robustness

section start
variable [GooseExts] [GooseSemantics]

/-- **`Robust`'s antecedents** (`Robust`, `Statement.lean`): every machine of `crashing ++ stable`
is a fresh Go process with the context `lctx`, in its extensions' initial state, on the shared state
`g`, itself in its extensions' initial state. A statement whose assumptions cannot hold together with
these is vacuous. -/
def RobustStart [GoGlobalContext] [lctx : GoLocalContext] (crashing stable : List (Expr × state)) (g : GlobalState) :
    Prop :=
  (∀ m, m ∈ crashing ++ stable → Fresh lctx m.2) ∧ extsInitGlobal g ∧
    (∀ m, m ∈ crashing ++ stable → extsInitLocal m.2 g)

/-- A fresh process with the context `lctx` and the extensions' local state `w` (#80: the environment
it is launched with is the Linux extension's, part of `w`; until 2026-12-04 core GooseLang's `state.env`,
which this set empty). -/
def freshState [lctx : GoLocalContext] (w : ExtsLocalState exts) : state :=
  { heap := ∅, goState := ⟨lctx, ∅⟩, world := w, threads := 1 }

theorem fresh_freshState [lctx : GoLocalContext] (w : ExtsLocalState exts) :
    Fresh lctx (freshState w) :=
  ⟨rfl, rfl, rfl⟩

/-- `RobustStart` of one machine. -/
theorem robustStart_one [GoGlobalContext] [lctx : GoLocalContext] {e : Expr} {σ : state} {g : GlobalState}
    (hf : Fresh lctx σ) (hg : extsInitGlobal g) (hl : extsInitLocal σ g) :
    RobustStart [] [(e, σ)] g ∧ RobustStart [(e, σ)] [] g := by
  refine ⟨⟨?_, hg, ?_⟩, ⟨?_, hg, ?_⟩⟩ <;> intro m hm <;> simp at hm <;> subst hm <;> assumption

/-- `RobustStart` of machines that all start in the state `σ`. -/
theorem robustStart_same [GoGlobalContext] [lctx : GoLocalContext] {crashing stable : List (Expr × state)} {σ : state}
    {g : GlobalState} (hs : ∀ m, m ∈ crashing ++ stable → m.2 = σ) (hf : Fresh lctx σ)
    (hg : extsInitGlobal g) (hl : extsInitLocal σ g) : RobustStart crashing stable g :=
  ⟨fun m hm => by rw [hs m hm]; exact hf, hg, fun m hm => by rw [hs m hm]; exact hl⟩

end start

/-- Proves `extsInitGlobal g` or `extsInitLocal σ g` for a closed list of extensions and concrete
states: unfolds the componentwise definitions, then each extension's initial state. -/
macro "exts_init" : tactic =>
  `(tactic| first
    | exact ⟨trivial, trivial⟩
    | exact ⟨rfl, trivial⟩
    | (simp only [extsInitGlobal, extsInitLocal, ExtsInitGlobal, ExtsInitLocal, freshState]
       <;> (first
         | trivial
         | exact ⟨trivial, trivial⟩
         | (constructor <;> (first | trivial | rfl))
         | (simp <;> trivial))))

end Robustness
end Perennial

namespace AssumptionSatMeta

open Lean Meta Elab Term

/-- Whether `t` mentions `HeapGS` or a constant of the namespace `Iris` (an Iris assumption). -/
meta def isIrisAssumption (t : Expr) : Bool :=
  (t.find? fun e => match e with
    | .const n _ => Bool.or (n == ``Perennial.HeapGS) ((`Iris).isPrefixOf n)
    | _ => false).isSome

/-- The proposition `assumption_sat%` builds from the body `e` of a statement (see the file header):
`drop` are the names given in `without`, `dropped` the binders left out so far. Returns the
proposition and the names of the binders it left out. -/
meta partial def assumptionSatOf (drop : List Name) (dropped : Array FVarId) (e : Expr) :
    MetaM (Expr × Array Name) := do
  let e ← instantiateMVars e
  match e with
  | .forallE n t b bi =>
    withLocalDecl n bi t fun x => do
      let b' := b.instantiate1 x
      let tIsProp ← isProp t
      let dep := t.hasAnyFVar (dropped.contains ·)
      if Bool.or dep (Bool.or (drop.contains n) (Bool.and tIsProp (isIrisAssumption t))) then
        let (rest, names) ← assumptionSatOf drop (dropped.push x.fvarId!) b'
        if rest.containsFVar x.fvarId! then
          throwError "assumption_sat%: the binder {n} is left out, but what follows depends on it"
        return (rest, names.push n)
      let (rest, names) ← assumptionSatOf drop dropped b'
      if bi.isInstImplicit then
        return (← mkForallFVars #[x] rest, names)
      if tIsProp then
        if rest.containsFVar x.fvarId! then
          throwError "assumption_sat%: what follows the assumption {n} depends on its proof"
        return (mkAnd t rest, names)
      return (← mkAppM ``Exists #[← mkLambdaFVars #[x] rest], names)
  | .letE _ _ v b _ =>
    -- a `let` in the statement (`let addrs := …; Robust …`): substituted
    assumptionSatOf drop dropped (b.instantiate1 v)
  | _ =>
    let args := e.getAppArgs
    let lvls := e.getAppFn.constLevels!
    if e.isAppOf ``Perennial.Robustness.Robust then
      return (mkAppN (mkConst ``Perennial.Robustness.RobustStart lvls) (args.extract 0 (args.size - 2)), #[])
    -- `RobustWithAssumption`'s arguments are `Robust`'s with the environment assumption after the Go
    -- context (`[GooseExts] [GooseSemantics] [GoGlobalContext] [lctx] step_assumption crashing stable g
    -- threads bound`): its antecedents are `Robust`'s
    if e.isAppOf ``Perennial.Robustness.RobustWithAssumption && args.size == 10 then
      return (mkAppN (mkConst ``Perennial.Robustness.RobustStart lvls)
        (args.extract 0 4 ++ args.extract 5 8), #[])
    throwError "assumption_sat%: the statement's conclusion is not `Robust …` or \
      `RobustWithAssumption …`:{indentExpr e}"

/-- `assumption_sat% X.spec` (optionally `without [h, …]`): the assumptions of the statement `X.spec`
are satisfiable together with `Robust`'s antecedents (see the file header). -/
syntax (name := assumptionSatStx) "assumption_sat% " ident (" without " "[" ident,* "]")? : term

@[term_elab assumptionSatStx] meta def elabAssumptionSat : TermElab := fun stx _ => do
  let declName ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let drop : List Name :=
    if stx[2].isNone then [] else (stx[2][2].getSepArgs.map (·.getId)).toList
  let info ← getConstInfo declName
  let some val := info.value? | throwError "assumption_sat%: {declName} has no definition"
  let lvls := info.levelParams.map mkLevelParam
  let val := val.instantiateLevelParams info.levelParams lvls
  lambdaTelescope val fun params body => do
    let (p, names) ← assumptionSatOf drop #[] body
    for n in drop do
      unless names.contains n do
        throwError "assumption_sat%: {declName} has no binder {n} to leave out"
    mkForallFVars params p

end AssumptionSatMeta

end
