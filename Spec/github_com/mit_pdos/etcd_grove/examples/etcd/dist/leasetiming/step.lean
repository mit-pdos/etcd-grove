/- Lean-first (no Rocq counterpart).

`step(st, in, out)` (`examples/etcd/dist/leasetiming`): on registers `rs` holding `ps` (read-only),
its verdict is `ltStep (absOf ps) in out`'s, and the registers it returns (read-only) hold its state
when it allows the operation. `n` bounds the slice's length and every pending list's (so `len+1`
never overflows); the result's are bounded by `n + 1`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ModelSpec

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]

/-- See the file header. -/
abbrev step.spec : Prop :=
  ∀ (sl : GoSlice) (rs : List reg) (ps : List (GoString × Reg)) (x : Input) (y : Output) (n : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      sl ↦*□ rs ∗ regsHold rs ps ∗
      ⌜rs.length ≤ n ∧ (∀ p ∈ ps, p.2.pend.length ≤ n) ∧ n + 1 < 2 ^ 63⌝ }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.step))
      (Val #sl)) (Val #x)) (Val #y))
  {{ (ok : Bool) (sl' : GoSlice), RET (PairV #ok #sl');
      ∃ (rs' : List reg) (ps' : List (GoString × Reg)), sl' ↦*□ rs' ∗ regsHold rs' ps' ∗
      ⌜rs'.length ≤ n + 1 ∧ (∀ p ∈ ps', p.2.pend.length ≤ n + 1) ∧
        ok = (ltStep (absOf ps) x y).isSome ∧
        ∀ s', ltStep (absOf ps) x y = some s' → absOf ps' = s'⌝ }}

end spec

end leasetiming
end EtcdGrove
end Perennial
