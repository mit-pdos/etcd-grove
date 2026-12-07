/- Lean-first (no Rocq counterpart).

`uniform(n)` (`examples/etcd/dist/leasetiming`): a number in `[0, n)`, for `n > 0` (Go's `%` by zero
panics). Which number is not specified (the generator's distribution is outside the theorem).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Base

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
abbrev uniform.spec : Prop :=
  ∀ (n : w64), uint.Z n ≠ 0 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.uniform)) (Val #n))
  {{ (r : w64), RET #r; ⌜uint.Z r < uint.Z n⌝ }}

end spec

end leasetiming
end EtcdGrove
end Perennial
