/-
`(*severityValue).String()` gives some text (the defaults of the flags `stderrthreshold` and
`alsologtostderrthreshold`). It is called by klog's `init` (`init.0`), before klog is initialized: so no `isPkgInit` of klog.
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
abbrev klog.severityValue.String.spec : Prop :=
  ∀ (p : Loc) (v : k8s_io.klog.v2.severityValue),
  {{ isPkgInit (PROP := IProp GF) pkg_id.strconv ∗ p ↦ v }}
    (App (Val (p @!! go.GoType.PointerType k8s_io.klog.v2.severityValue.ty @!! go!"String")) (Val #()))
  {{ (t : GoString), RET #t; p ↦ v }}

end spec

end EtcdGrove
end Perennial
