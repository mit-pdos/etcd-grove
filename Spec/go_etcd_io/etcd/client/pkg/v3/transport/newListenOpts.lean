/-
`transport.newListenOpts(opts...)` (`listener_opts.go`): new options, by the updates.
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
abbrev transport.newListenOpts.spec : Prop :=
  ∀ (sl : GoSlice) (dq : DFrac) (fs : List GoFunc)
    (us : List (transport.ListenerOptions → transport.ListenerOptions)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗ sl ↦*{dq} fs ∗ ([∗list] f;u ∈ fs;us, transport.optOk f u) }}
    (App (Val (@! transport.newListenOpts)) (Val #sl))
  {{ (lo : Loc), RET #lo; lo ↦ transport.optsOf us ∗ sl ↦*{dq} fs }}

end spec

end EtcdGrove
end Perennial
