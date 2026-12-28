/-
`(*loggingT).printfDepth(s, nil, nil, depth, format, args...)` of klog's `logging`, for a warning or an error, with its
default settings: it formats the arguments (`klog.argsOk`), which come back, and logs the line.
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
abbrev klog.loggingT.printfDepth.spec : Prop :=
  ∀ (s : w32) (depth : w64) (f : GoString) (args : GoSlice) (xs : List GoInterface) (dq : DFrac),
  (s = W32 1 ∨ s = W32 2) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.klog.v2 ∗ args ↦*{dq} xs ∗ klog.argsOk f xs }}
    (App (App (App (App (App (App (Val ((globalAddr k8s_io.klog.v2.logging) @!! go.GoType.PointerType k8s_io.klog.v2.loggingT.ty @!! go!"printfDepth")) (Val #s)) (Val #(null : Loc))) (Val #GoInterface.nil)) (Val #depth)) (Val #f)) (Val #args))
  {{ RET #(); args ↦*{dq} xs ∗ klog.argsOk f xs }}

end spec

end EtcdGrove
end Perennial
