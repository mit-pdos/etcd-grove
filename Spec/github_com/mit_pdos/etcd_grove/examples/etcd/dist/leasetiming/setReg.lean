/- Lean-first (no Rocq counterpart).

`setReg(st, r)` (`examples/etcd/dist/leasetiming`): a new slice, `st` with every register of `r`'s key
replaced by `r`, and `r` appended if there is none (`setRegL`). `len(st)+1` is the capacity it
makes: the caller keeps it from overflowing.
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
abbrev setReg.spec : Prop :=
  ∀ (sl : GoSlice) (rs : List reg) (dq : DFrac) (r : reg),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      sl ↦*{dq} rs ∗ ⌜rs.length + 1 < 2 ^ 63⌝ }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.setReg)) (Val #sl))
      (Val #r))
  {{ (out : GoSlice), RET #out;
      sl ↦*{dq} rs ∗ out ↦* setRegL rs r ∗ ownSliceCap reg out (DFrac.own 1) }}

end spec

end leasetiming
end EtcdGrove
end Perennial
