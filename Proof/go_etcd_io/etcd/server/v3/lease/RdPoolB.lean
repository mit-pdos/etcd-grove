/-
**The lessor's reader handle with its bound** (lease timing S5 stage B, #90, 2026-12-08; `notes/bounds-plan.md`).
Lean-first (no Rocq counterpart).

`lessorRdPoolB γl`: the lessor's reader pool (`lessorRdPool`) with the bound on live threads under which the
lessor's leases' pools exist (`isLeaseObj`'s, `threadBound GF ≤ 2^30 - 1`): the owner's handle, so that a spec
calling the lessor (`Renew`, `Lookup`, then a lease's `Remaining`/`Keys`) takes the handle and a level token, not
the bound (the follow-up of `etc/bounds-allow.txt`'s peer-lease-handler entry, for the lease-primary functions).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.InvLessor

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lease

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The lessor's reader pool with the leases' pools' bound** (persistent; see the file header). -/
def lessorRdPoolB (γl : GName) : IProp GF :=
  iprop(lessorRdPool γl ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝)

instance lessorRdPoolB_persistent (γl : GName) : Persistent (lessorRdPoolB (GF := GF) γl) := by
  unfold lessorRdPoolB; infer_instance

/-- The handle, from the pool and the bound. -/
theorem lessorRdPoolB_intro (γl : GName) (h : threadBound GF ≤ 2 ^ 30 - 1) :
    lessorRdPool (GF := GF) γl ⊢ lessorRdPoolB γl := by
  iintro #Hp
  unfold lessorRdPoolB
  iframe Hp
  ipureintro; exact h

/-- The pool and the bound, from the handle. -/
theorem lessorRdPoolB_elim (γl : GName) :
    lessorRdPoolB (GF := GF) γl ⊢ lessorRdPool γl ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ := by
  unfold lessorRdPoolB; exact .rfl

end defs

end lease
end EtcdGrove
end Perennial
