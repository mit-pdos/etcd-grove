/- Lean-first (no Rocq counterpart).

`without(xs, v)` (`examples/etcd/dist/leasetiming`): a new slice, `xs` without its first `v`, and
whether `v` was in it (`withoutL`).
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
abbrev without.spec : Prop :=
  ∀ (xs : GoSlice) (l : List GoString) (dq : DFrac) (v : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      xs ↦*{dq} l }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.without)) (Val #xs))
      (Val #v))
  {{ (out : GoSlice) (found : Bool), RET (PairV #out #found);
      xs ↦*{dq} l ∗ out ↦* (withoutL v l).1 ∗ ownSliceCap GoString out (DFrac.own 1) ∗
      ⌜found = (withoutL v l).2⌝ }}

end spec

end leasetiming
end EtcdGrove
end Perennial
