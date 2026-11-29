/- Lean-first (no Rocq counterpart). **Draft** (K12 S4; proof in K12b, step S7).

`CompactorNode(c, addr, eps)` (`examples/k8s/dist/compactor.go`): the compactor workload's client machine
`c` (the writer, an API server with its own compactor, or the shared compactor's), serving at `addr`,
`addrsL`'s `c`-th address. **The triple:** for `c` below `CompactorMachines`, from the machine's thread
token, the endpoints and the machine's share `cN c addrsL epsL`, it does not panic (it never returns).
**`cN` is a parameter**: K11's protocol shape (the S1 start design, `notes/k8s-dist-k12-scope.md` §3.2),
not designed yet.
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
abbrev CompactorNode.spec (cN : w64 → List GoString → List GoString → IProp GF) : Prop :=
  ∀ [NetProtoGS] (c : w64) (addr : GoString) (eps : GoSlice) (addrsL epsL : List GoString),
  0 ≤ sint.Z c → sint.Z c < compactorMachines → addrsL[sint.nat c]? = some addr → epsL ≠ [] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist ∗
      threadTok ∗ eps ↦*□ epsL ∗ cN c addrsL epsL }}
    (App (App (App (Val (@! dist.CompactorNode)) (Val #c)) (Val #addr)) (Val #eps))
  {{ RET #(); True }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
