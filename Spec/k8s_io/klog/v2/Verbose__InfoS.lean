/-
`v.InfoS(msg, keysAndValues...)` (klog v2.140.0, `klog.go:1496-1500`) on a **disabled** `Verbose`: it returns at once and
reads neither the format nor the arguments. Proved over the translated body (2026-12-28; until then an axiom, which spoke of an enabled
`Verbose` too).

**Not covered: an enabled `Verbose`**, which formats its arguments and writes the log line. klog's verbosity is 0 in the programs verified
here (`klogInit`: nothing they are built from sets `-v` or `-vmodule`), and every translated call is through `klog.V(3)`,
which `klog.V.spec` says is disabled. A program that raises the verbosity cannot use this spec.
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
abbrev klog.Verbose.InfoS.spec : Prop :=
  ∀ (v : k8s_io.klog.v2.Verbose) (msg : GoString) (args : GoSlice),
  v.enabled' = false →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.klog.v2 }}
    (App (App (Val (v @!! k8s_io.klog.v2.Verbose.ty @!! go!"InfoS")) (Val #msg)) (Val #args))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
