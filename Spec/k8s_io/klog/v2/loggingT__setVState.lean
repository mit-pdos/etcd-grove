/-
`(*loggingT).setVState(verbosity, filter, false)`: the verbosity is set and `filterLength` is the filter's length; the filter
itself is not kept (that is `setFilter`, which klog's `init` does not ask for). It is called by klog's `init` (`init.0`), before klog is initialized: so no `isPkgInit` of klog.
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
abbrev klog.loggingT.setVState.spec : Prop :=
  ∀ (l : Loc) (v v0 n0 : w32) (filter : GoSlice),
  let F := fun f => structFieldRef k8s_io.klog.v2.settings f (structFieldRef k8s_io.klog.v2.loggingT go!"settings" l)
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ F go!"verbosity" ↦ v0 ∗ F go!"filterLength" ↦ n0 }}
    (App (App (App (Val (l @!! go.GoType.PointerType k8s_io.klog.v2.loggingT.ty @!! go!"setVState")) (Val #v)) (Val #filter)) (Val #false))
  {{ RET #(); F go!"verbosity" ↦ v ∗ F go!"filterLength" ↦ (W32 (sint.Z filter.len)) }}

end spec

end EtcdGrove
end Perennial
