/-
`(*moduleSpec).String()` of an empty `-vmodule` filter gives some text (the default of the flag `vmodule`), under klog's
lock, whose invariant `R` it does not use. It is called by klog's `init` (`init.0`), before klog is initialized: so no `isPkgInit` of klog.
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
abbrev klog.moduleSpec.String.spec : Prop :=
  ∀ (m : Loc) (γ : _) (R : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ isPkgInit (PROP := IProp GF) pkg_id.bytes ∗
      sync.isMutex γ (structFieldRef k8s_io.klog.v2.loggingT go!"mu" (globalAddr k8s_io.klog.v2.logging)) R ∗
      m ↦ k8s_io.klog.v2.moduleSpec.mk slice.nil }}
    (App (Val (m @!! go.GoType.PointerType k8s_io.klog.v2.moduleSpec.ty @!! go!"String")) (Val #()))
  {{ (t : GoString), RET #t; m ↦ k8s_io.klog.v2.moduleSpec.mk slice.nil }}

end spec

end EtcdGrove
end Perennial
