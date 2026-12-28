/-
`(*ListenerOptions).IsTimeout()` (`listener_opts.go`): whether a timeout is set.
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
abbrev transport.ListenerOptions.IsTimeout.spec : Prop :=
  ∀ (lo : Loc) (d : DFrac) (v : transport.ListenerOptions),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗ lo ↦{d} v }}
    (App (Val (lo @!! go.GoType.PointerType transport.ListenerOptions.ty @!! go!"IsTimeout")) (Val #()))
  {{ (b : Bool), RET #b; lo ↦{d} v ∗ ⌜b = !(decide (v.readTimeout' = W64 0) && decide (v.writeTimeout' = W64 0))⌝ }}

end spec

end EtcdGrove
end Perennial
