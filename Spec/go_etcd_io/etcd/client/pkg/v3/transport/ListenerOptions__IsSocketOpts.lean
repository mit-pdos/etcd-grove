/-
`(*ListenerOptions).IsSocketOpts()` (`listener_opts.go`): whether a socket option is set.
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
abbrev transport.ListenerOptions.IsSocketOpts.spec : Prop :=
  ∀ (lo : Loc) (d : DFrac) (v : transport.ListenerOptions) (ds : DFrac) (so : transport.SocketOpts),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗ lo ↦{d} v ∗ transport.soptsAt v.socketOpts' ds so }}
    (App (Val (lo @!! go.GoType.PointerType transport.ListenerOptions.ty @!! go!"IsSocketOpts")) (Val #()))
  {{ (b : Bool), RET #b; lo ↦{d} v ∗ transport.soptsAt v.socketOpts' ds so ∗ ⌜so.ReusePort' = false → so.ReuseAddress' = false → b = false⌝ }}

end spec

end EtcdGrove
end Perennial
