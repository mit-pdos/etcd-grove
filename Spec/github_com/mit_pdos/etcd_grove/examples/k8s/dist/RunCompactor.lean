/- Lean-first (no Rocq counterpart). **Draft** (K12 S4; proof in K12b, step S7).

`RunCompactor(w, addrs, ready)` (`examples/k8s/dist/compactor.go`): the compactor workload's orchestrator.
**The triple:** of a compactor workload (`Workload.CompactorOk`), from the machine's level-0 token, its
addresses and the compactor orchestrator's share `cO addrsL`, with `ready` callable, it returns (post
`True`: robustness is the absence of `CheckLog`'s panic). **`cO` is a parameter**: K11's protocol shape
(the S1 start design, `notes/k8s-dist-k12-scope.md` §3.2), not designed yet.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.DispatchDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Net k8s client etcd_dist
open github_com.mit_pdos.etcd_grove.examples.k8s

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : dist.Assumptions]

/-- See the file header. -/
abbrev RunCompactor.spec (cO : List GoString → IProp GF) : Prop :=
  ∀ [NetProtoGS] (w : Workload) (addrs : GoSlice) (addrsL : List GoString) (ready : GoFunc),
  w.CompactorOk →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist ∗
      levelTok 0 ∗ addrs ↦*□ addrsL ∗ {{ True }} (App (Val #ready) (Val #())) {{ RET #(); True }} ∗
      cO addrsL }}
    (App (App (App (Val (@! dist.RunCompactor)) (Val #w.val)) (Val #addrs)) (Val #ready))
  {{ (r : dist.Result), RET #r; True }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
