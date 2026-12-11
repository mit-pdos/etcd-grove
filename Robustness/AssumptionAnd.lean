/-
Lean-first (no Rocq counterpart).

# Combining environment assumptions [Trusted definition!]

`Assumption.and A B` (`Robustness/Statement.lean`, section "Environment assumptions"): the executions both
cover: those every step and crash of which satisfies `A` and `B` (etcd's file assumptions and the clock's
drift, #90 S3). `Assumption.when P A`: `A` if `P` holds, no condition otherwise.
-/
module

public import Robustness.Statement

@[expose] public section

namespace Perennial
namespace Robustness

section env
variable [GooseExts] [GooseSemantics] [GoGlobalContext]

/-- **Both assumptions**: a step satisfies both step parts, a crash both crash parts. -/
def Assumption.and (A B : Assumption) : Assumption :=
  ⟨fun c c' => A.step c c' ∧ B.step c c', fun σ σ' => A.crash σ σ' ∧ B.crash σ σ'⟩

/-- **An assumption made only when `P` holds** (a fact of the deployment, fixed for the execution): with
`P`, `A`'s conditions; without it, none. -/
def Assumption.when (P : Prop) (A : Assumption) : Assumption :=
  ⟨fun c c' => P → A.step c c', fun σ σ' => P → A.crash σ σ'⟩

end env

end Robustness
end Perennial

end
