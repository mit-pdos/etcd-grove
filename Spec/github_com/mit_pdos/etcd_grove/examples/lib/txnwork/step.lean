/- Lean-first (no Rocq counterpart).

`step(c, in, out)` (txnwork.go): the configurations `c` steps to by `(in, out)` (`stepL`: `outEqual` against `mrun`'s output), `c` a configuration `Bounded` (any `n`), the input of the workload's size.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- See the file header. -/
abbrev step.spec : Prop :=
  ∀ (c : mcfg) (g : GCfg) (n : Nat) (x : Input) (xm : InM) (y : Output) (ym : OutM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ cfgOwn c g ∗ inOwn x xm ∗ outOwn y ym ∗ ⌜Bounded n g ∧ WorkIn xm ∧ g.pend.length + 1 < 2 ^ 63⌝ }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.step)) (Val #c)) (Val #x)) (Val #y))
  {{ (r : GoSlice) (cs : List mcfg), RET #r; r ↦* cs ∗ [∗list] c';g' ∈ cs;stepL g xm ym, cfgOwn c' g' }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
