/- Lean-first (no Rocq counterpart).

`regEqual(a, b)` (`examples/etcd/dist/leasetiming`): whether the two registers have the same key,
value and pending values (`a.pend`'s and `b.pend`'s contents, `pa` and `pb`).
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
abbrev regEqual.spec : Prop :=
  ∀ (a b : reg) (pa pb : List GoString) (dqa dqb : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      a.pend' ↦*{dqa} pa ∗ b.pend' ↦*{dqb} pb }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.regEqual)) (Val #a))
      (Val #b))
  {{ (eq : Bool), RET #eq; a.pend' ↦*{dqa} pa ∗ b.pend' ↦*{dqb} pb ∗
      ⌜eq = decide (a.key' = b.key' ∧ a.cur' = b.cur' ∧ pa = pb)⌝ }}

end spec

end leasetiming
end EtcdGrove
end Perennial
