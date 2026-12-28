/-
`(*loggingT).printf(s, nil, nil, format, args...)` of klog's `logging`: `printfDepth` at depth 1.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Base
public import Spec.k8s_io.klog.v2.Args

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
abbrev klog.loggingT.printf.spec : Prop :=
  ∀ (s : w32) (f : GoString) (args : GoSlice) (xs : List GoInterface) (dq : DFrac),
  (s = W32 1 ∨ s = W32 2) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.klog.v2 ∗ args ↦*{dq} xs ∗ klog.argsOk f xs }}
    (App (App (App (App (App (Val ((globalAddr k8s_io.klog.v2.logging) @!! go.GoType.PointerType k8s_io.klog.v2.loggingT.ty @!! go!"printf")) (Val #s)) (Val #(null : Loc))) (Val #GoInterface.nil)) (Val #f)) (Val #args))
  {{ RET #(); args ↦*{dq} xs ∗ klog.argsOk f xs }}

end spec

end EtcdGrove
end Perennial
