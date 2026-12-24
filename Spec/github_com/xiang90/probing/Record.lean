/-
The worker updates a live status under its measurement lock. An error may
later be read by the monitor, so recordFailure needs its Error permission.
-/
module

public import Spec.github_com.xiang90.probing.Status

@[expose] public section
noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

abbrev probing.status.recordFailure.spec : Prop :=
  ∀ (s : Loc) (e : GoInterface),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing ∗ probing.observed s ∗ http.errStrOk e }}
      (App (Val (s @!! go.GoType.PointerType github_com.xiang90.probing.status.ty @!! go!"recordFailure")) (Val #e))
    {{ RET #(); True }}

abbrev probing.status.record.spec : Prop :=
  ∀ (s : Loc) (rtt : w64) (stamp : time.Time),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing ∗ probing.observed s }}
      (App (App (Val (s @!! go.GoType.PointerType github_com.xiang90.probing.status.ty @!! go!"record"))
        (Val #rtt)) (Val #stamp))
    {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
