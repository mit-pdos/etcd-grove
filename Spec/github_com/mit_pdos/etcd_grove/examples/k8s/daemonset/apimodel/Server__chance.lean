/-
`s.chance(flag, admin)`: a flagged choice, which happens only if it may (`mayHappen`). It draws from `math/rand`, which the
package's initialization gives initialized.
Lean-first (no Rocq counterpart); phase 3 of `notes/k8s-daemonset-plan.md` (the model API server's
specs, D50's internal layer).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.daemonset.apimodel.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apimodel

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.k8s.daemonset

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : apimodel.Assumptions]

abbrev Server.chance.spec : Prop :=
  ∀ [ApiDeps] (s : Loc) (γ : ApiNames) (cfg : apimodel.Config) (flag admin : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.daemonset.apimodel ∗ isServer s γ cfg }}
    (App (App (Val (s @!! go.GoType.PointerType apimodel.Server.ty @!! go!"chance")) (Val #flag)) (Val #admin))
  {{ (b : Bool), RET #b; ⌜b = true → mayHappen flag admin⌝ }}

end spec

end apimodel
end EtcdGrove
end Perennial
