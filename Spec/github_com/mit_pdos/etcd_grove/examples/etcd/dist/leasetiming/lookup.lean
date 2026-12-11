/- Lean-first (no Rocq counterpart).

`lookup(st, key)` (`examples/etcd/dist/leasetiming`): `key`'s first register in `st`, or `reg{key: key}`
(`lookupL`).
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
abbrev lookup.spec : Prop :=
  ∀ (sl : GoSlice) (rs : List reg) (dq : DFrac) (k : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      sl ↦*{dq} rs }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.lookup')) (Val #sl))
      (Val #k))
  {{ (r : reg), RET #r; sl ↦*{dq} rs ∗ ⌜r = lookupL rs k⌝ }}

end spec

end leasetiming
end EtcdGrove
end Perennial
