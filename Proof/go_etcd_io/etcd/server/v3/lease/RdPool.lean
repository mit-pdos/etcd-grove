/-
**The lessor's reader pool, made** (the lease-src plan, 2026-11-02; `notes/lease-src-plan.md`).
Lean-first (no Rocq counterpart).

`lessorRdPool_init`: the pool (`lessorRdPool`, `InvLessor.lean`) of `n` reader slots of the lessor's
lock, enough for every thread but one. The lessor's lock is the lease package's, so this is the
owner turning its stock of slots into a pool (`notes/bounds-plan.md`; `etc/bounds-allow.txt`):
`NewServer` gives it the `2^30 - 2` slots of `NewLessor`'s it does not keep, and `NewLessor`'s
`lessorPoolAuth` (the pool's pinned name).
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

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- **The lessor's reader pool, from `n` reader slots** (enough for every thread but one), under the
pool `NewLessor` made, stocked once (`lessorPoolAuth`, lease-timing 2026-12-08). -/
theorem lessorRdPool_init (γl : GName) (E : CoPset) (n : Nat) (Hn : threadBound GF ≤ n + 1)
    (HN : ↑lessorPoolN ⊆ E := by exact fun _ _ => CoPset.mem_full) :
    lessorPoolAuth (GF := GF) γl ∗ ([∗list] _x ∈ List.replicate n (), lessorRdOf (GF := GF) γl) ⊢
      |={E}=> lessorRdPool γl :=
  lessorRdPool_make γl E n Hn HN

end proof

end lease
end EtcdGrove
end Perennial
