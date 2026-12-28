/-
`netutil.normalizePort(port)` (`pkg/netutil/host_normalize.go`) of a non-empty port: `":" + port`.
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.netutil.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI _root_.Perennial.go_etcd_io.etcd.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev netutil.normalizePort.spec : Prop :=
  ∀ (port : GoString), port ≠ [] →
  {{ (True : IProp GF) }}
    (App (Val (@! netutil.normalizePort)) (Val #port))
  {{ RET #(go!":" ++ port); True }}

end spec

end EtcdGrove
end Perennial
