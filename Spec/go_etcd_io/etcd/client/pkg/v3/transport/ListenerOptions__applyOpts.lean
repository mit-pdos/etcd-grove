/-
`(*ListenerOptions).applyOpts(opts)` (`listener_opts.go`): the options' updates, in order.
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
abbrev transport.ListenerOptions.applyOpts.spec : Prop :=
  ∀ (lo : Loc) (v : transport.ListenerOptions) (sl : GoSlice) (dq : DFrac) (fs : List GoFunc)
    (us : List (transport.ListenerOptions → transport.ListenerOptions)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗ lo ↦ v ∗ sl ↦*{dq} fs ∗ ([∗list] f;u ∈ fs;us, transport.optOk f u) }}
    (App (Val (lo @!! go.GoType.PointerType transport.ListenerOptions.ty @!! go!"applyOpts")) (Val #sl))
  {{ RET #(); lo ↦ us.foldl (fun v u => u v) v ∗ sl ↦*{dq} fs }}

end spec

end EtcdGrove
end Perennial
