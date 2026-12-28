/-
Self-test of the polarity walk (`etc/PolWalk.lean`), run by `etc/polwalk.py --selftest`. Not a module of the build: the
walk elaborates this file over the modules `etc/polwalk.py` imports, then walks its axioms to `stT`. Each axiom's signs must
be exactly those of its `expect` line. The axioms are toys; nothing imports them.
-/
namespace PolwalkSelftest
open Perennial Perennial.sync Iris Iris.BI

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : sync.Assumptions]

/-- The target. -/
axiom stT : IProp GF

/-- An invariant whose body mentions the target, as the repository's are written (`kvInv`). -/
noncomputable def stInv (l : Loc) : IProp GF := iprop(∃ P, inv nroot iprop(P ∗ (stT ∨ ⌜l = null⌝)))
/-- ... and through a parameter. -/
noncomputable def stInvOf (P : IProp GF) : IProp GF := inv nroot iprop(∃ n : Nat, ⌜n = 0⌝ ∗ P)

/-! Without an invariant -/

-- expect: st_pre -
axiom st_pre : ∀ (f : val), {{ (stT : IProp GF) }} (App (Val f) (Val #())) {{ RET #(); True }}
-- expect: st_post +
axiom st_post : ∀ (f : val), {{ (True : IProp GF) }} (App (Val f) (Val #())) {{ RET #(); stT }}
-- expect: st_callback_pre +
axiom st_callback_pre : ∀ (f k : val), ({{ (stT : IProp GF) }} (App (Val k) (Val #())) {{ RET #(); True }}) →
  {{ (True : IProp GF) }} (App (Val f) (Val #())) {{ RET #(); True }}
-- expect: st_equiv + -
axiom st_equiv : ∀ (P : IProp GF), P ⊣⊢ stT
-- an accessor written out: received, and owed again
-- expect: st_accessor + -
axiom st_accessor : ∀ (f : val),
  {{ (|={⊤, ∅}=> stT ∗ (stT ={∅, ⊤}=∗ True) : IProp GF) }} (App (Val f) (Val #())) {{ RET #(); True }}

/-! The variable of a quantifier: its type is received by a `∀` and given by an `∃`, in a separation-logic formula (where the
binder is a lambda) as in Lean's logic. `stH` is a hypothesis that mentions the target. -/

abbrev stH : Prop := ⊢ (stT : IProp GF)

-- expect: st_forall_post -
axiom st_forall_post : ∀ (f : val),
  {{ (True : IProp GF) }} (App (Val f) (Val #())) {{ RET #(); ∀ (_ : stH (GF := GF)), (True : IProp GF) }}
-- expect: st_forall_pre +
axiom st_forall_pre : ∀ (f : val),
  {{ (∀ (_ : stH (GF := GF)), True : IProp GF) }} (App (Val f) (Val #())) {{ RET #(); True }}
-- several binders, one hypothesis among them
-- expect: st_forall_nested -
axiom st_forall_nested : ⊢ (iprop(∀ (n : Nat) (_ : stH (GF := GF)) (m : Nat), ⌜n = m⌝) : IProp GF)
-- the body keeps the place's sign
-- expect: st_forall_body +
axiom st_forall_body : ⊢ (iprop(∀ (_ : Nat), stT) : IProp GF)
-- expect: st_exists_post +
axiom st_exists_post : ∀ (f : val),
  {{ (True : IProp GF) }} (App (Val f) (Val #())) {{ RET #(); ∃ (_ : stH (GF := GF)), (True : IProp GF) }}
-- expect: st_exists_pre -
axiom st_exists_pre : ∀ (f : val),
  {{ (∃ (_ : stH (GF := GF)), True : IProp GF) }} (App (Val f) (Val #())) {{ RET #(); True }}
-- Lean's own quantifiers, inside `⌜ ⌝`
-- expect: st_pure_forall -
axiom st_pure_forall : ⊢ (iprop(⌜∀ (_ : stH (GF := GF)), True⌝) : IProp GF)
-- expect: st_pure_exists +
axiom st_pure_exists : ⊢ (iprop(⌜∃ (_ : stH (GF := GF)), True⌝) : IProp GF)
-- a triple's own variable: the caller gets it (`∀ x, Q x -∗ Φ x` is what the caller supplies)
-- expect: st_ret_var +
axiom st_ret_var : ∀ (f : val),
  {{ (True : IProp GF) }} (App (Val f) (Val #())) {{ (_x : {_n : Nat // stH (GF := GF)}), RET #(); True }}
/-- A predicate over a type that mentions the target. -/
noncomputable def stPred (_ : {_n : Nat // stH (GF := GF)}) : IProp GF := iprop(True)
-- the predicate not written as a lambda: the quantifier's `α` shows the type
-- expect: st_forall_const -
axiom st_forall_const : ⊢ (BIBase.forall (stPred (GF := GF)) : IProp GF)
-- expect: st_exists_const +
axiom st_exists_const : ⊢ (BIBase.exists (stPred (GF := GF)) : IProp GF)
-- `sForall Ψ` is `∀ P, Ψ P → P`: it receives `Ψ`; `sExists` gives it
-- expect: st_sforall -
axiom st_sforall : ⊢ (BIBase.sForall (fun _ => stH (GF := GF)) : IProp GF)
-- expect: st_sexists +
axiom st_sexists : ⊢ (BIBase.sExists (fun _ => stH (GF := GF)) : IProp GF)
/-- A function the walk knows nothing of. -/
axiom stFn (P : stH (GF := GF) → IProp GF) : IProp GF
-- expect: st_other_lambda + -
axiom st_other_lambda : ⊢ (stFn (fun _ => iprop(True)) : IProp GF)

/-! In an invariant: at both signs, reported apart, with the invariant's own sign -/

-- expect: st_inv_pre ±inv-
axiom st_inv_pre : ∀ (f : val), {{ inv nroot (stT : IProp GF) }} (App (Val f) (Val #())) {{ RET #(); True }}
-- expect: st_inv_post ±inv+
axiom st_inv_post : ∀ (f : val), {{ (True : IProp GF) }} (App (Val f) (Val #())) {{ RET #(); inv nroot stT }}
-- expect: st_inv_callback ±inv+
axiom st_inv_callback : ∀ (f k : val), ({{ inv nroot (stT : IProp GF) }} (App (Val k) (Val #())) {{ RET #(); True }}) →
  {{ (True : IProp GF) }} (App (Val f) (Val #())) {{ RET #(); True }}
-- a wand inside the body does not take the occurrence out of the invariant
-- expect: st_inv_wand ±inv-
axiom st_inv_wand : ∀ (f : val),
  {{ inv nroot iprop(stT -∗ (True : IProp GF)) }} (App (Val f) (Val #())) {{ RET #(); True }}
-- expect: st_inv_def ±inv-
axiom st_inv_def : ∀ (f : val) (l : Loc), {{ stInv (GF := GF) l }} (App (Val f) (Val #l)) {{ RET #(); True }}
-- expect: st_inv_param ±inv-
axiom st_inv_param : ∀ (f : val), {{ stInvOf (GF := GF) stT }} (App (Val f) (Val #())) {{ RET #(); True }}
-- received both in an invariant and outside it
-- expect: st_inv_and_own - ±inv-
axiom st_inv_and_own : ∀ (f : val),
  {{ inv nroot (stT : IProp GF) ∗ stT }} (App (Val f) (Val #())) {{ RET #(); True }}

/-! The other forms, which the walk unfolds to `inv` -/

-- expect: st_cinv ±inv-
axiom st_cinv [CInvG GF] : ∀ (f : val) (γ : GName),
  {{ CancelableInvariant.cinv nroot γ (stT : IProp GF) }} (App (Val f) (Val #())) {{ RET #(); True }}
-- expect: st_nainv ±inv-
axiom st_nainv [NaInvG GF] : ∀ (f : val) (p : NaInvPoolName),
  {{ NonAtomicInvariant.inv p nroot (stT : IProp GF) }} (App (Val f) (Val #())) {{ RET #(); True }}
-- expect: st_mutex ±inv-
axiom st_mutex : ∀ (f : val) (γ : internal.sync.LockNames) (m : Loc),
  {{ isMutex γ m (stT : IProp GF) }} (App (Val f) (Val #m)) {{ RET #(); True }}
-- the read-write lock also takes that its resource splits: `□ (P (q1 + q2) ∗-∗ P q1 ∗ P q2)`
-- expect: st_rwmutex + - ±inv-
axiom st_rwmutex : ∀ (f : val) (rw : Loc),
  {{ ownRWMutex rw (fun _ => (stT : IProp GF)) }} (App (Val f) (Val #rw)) {{ RET #(); True }}

end PolwalkSelftest
