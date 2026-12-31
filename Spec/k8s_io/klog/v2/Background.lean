/-
`klog.Background()`: some logger. Lean-first; for client-go's
delaying queue.
-/
module

public import Proof.k8s_io.klog.v2.Init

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

/-- `klog.Background()`: some `Logger` (`klogLogger`: no contextual logger is set, `klogInit`). Nothing is said of
what its methods do. -/
abbrev klog.Background.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.klog.v2 }}
    (App (Val (@! k8s_io.klog.v2.Background)) (Val #()))
  {{ (l : github_com.go_logr.logr.Logger), RET #l; True }}

end spec

end EtcdGrove
end Perennial
