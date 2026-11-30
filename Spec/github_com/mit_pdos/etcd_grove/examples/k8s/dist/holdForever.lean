/- Lean-first (no Rocq counterpart).

`holdForever()` (`examples/k8s/dist/dist.go`): a `time.Sleep` loop that never ends, keeping an API server
machine's process alive (putgetk's, `etcd/dist/putgetk/holdForever.lean`). K12 S6, a callee of `StoreNode`.

**The triple:** it never returns (the postcondition `False`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.k8s

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev holdForever.spec : Prop :=
  {{ (True : IProp GF) }}
    (App (Val (@! dist.holdForever)) (Val #()))
  {{ RET #(); False }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
