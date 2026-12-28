/-
`(*ListenerOptions).IsTLS()` (`listener_opts.go`): whether there is a TLS configuration with a certificate or key file.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.OptsDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- See the file header. -/
abbrev transport.ListenerOptions.IsTLS.spec : Prop :=
  ∀ (lo : Loc) (d : DFrac) (v : transport.ListenerOptions) (dt : DFrac) (ti : transport.TLSInfo),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗ lo ↦{d} v ∗ transport.tlsAt v.tlsInfo' dt ti }}
    (App (Val (lo @!! go.GoType.PointerType transport.ListenerOptions.ty @!! go!"IsTLS")) (Val #()))
  {{ (b : Bool), RET #b; lo ↦{d} v ∗ transport.tlsAt v.tlsInfo' dt ti }}

end spec

end EtcdGrove
end Perennial
