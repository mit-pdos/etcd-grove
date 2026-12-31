/-
`newFlushDaemon(flush, nil)` allocates a flush daemon over the real clock, not started. It is called by klog's `init` (`init.0`), before klog is initialized: so no `isPkgInit` of klog.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Base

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

/-- See the file header. -/
abbrev klog.newFlushDaemon.spec : Prop :=
  ∀ (flush : GoFunc),
  {{ (True : IProp GF) }}
    (App (App (Val (@! k8s_io.klog.v2.newFlushDaemon)) (Val #flush)) (Val #GoInterface.nil))
  {{ (l : Loc), RET #l; True }}

end spec

end EtcdGrove
end Perennial
