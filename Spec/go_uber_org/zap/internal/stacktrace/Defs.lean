/-
The vocabulary of zap's captured stacks (`internal/stacktrace/stack.go`; p2-su-zap, 2026-12-24).
-/
module

public import GeneratedProof.go_uber_org.zap.internal.stacktrace
public import Perennial.Proof.runtime.Base
public import Spec.go_uber_org.zap.internal.pool.Defs

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_uber_org

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- An element of `_stackPool` (exclusive): a stack with room for at least one counter. -/
def zap.stacktrace.pooledStack (st : Loc) : IProp GF :=
  iprop(∃ (v : zap.internal.stacktrace.Stack) (xs : List w64), st ↦ v ∗ v.storage' ↦* xs ∗
    ⌜1 ≤ xs.length ∧ xs.length < 2 ^ 42⌝)

/-- **A captured stack** (exclusive): its counters, some length, and its frames. -/
def zap.ownStack (st : Loc) : IProp GF :=
  iprop(∃ (v : zap.internal.stacktrace.Stack) (xs : List w64), st ↦ v ∗ v.storage' ↦* xs ∗
    ⌜1 ≤ xs.length ∧ xs.length < 2 ^ 42⌝ ∗ runtime.ownFrames v.frames')

end defs

end EtcdGrove
end Perennial
