/-
The options of a listener (`client/pkg/transport/listener_opts.go`): an option `f` writes some fields of the
`ListenerOptions` it is given, `u : ListenerOptions → ListenerOptions` (`optOk f u`).
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.ListenerBase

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

/-- `f` is a `ListenerOption` that updates the options by `u` (persistent). -/
def transport.optOk (f : GoFunc) (u : transport.ListenerOptions → transport.ListenerOptions) : IProp GF :=
  iprop(□ ∀ (lo : Loc) (v : transport.ListenerOptions),
    {{ lo ↦ v }} (App (Val #f) (Val #lo)) {{ RET #(); lo ↦ u v }})

instance transport.optOk_persistent (f : GoFunc) (u : transport.ListenerOptions → transport.ListenerOptions) :
    Persistent (transport.optOk (GF := GF) f u) := by
  unfold transport.optOk; infer_instance

/-- The options the updates `us` make, in order, of the zero value. -/
def transport.optsOf (us : List (transport.ListenerOptions → transport.ListenerOptions)) : transport.ListenerOptions :=
  us.foldl (fun v u => u v) (zero_val transport.ListenerOptions)

/-- The `*SocketOpts` of the options: `nil`, or readable. -/
def transport.soptsAt (p : Loc) (ds : DFrac) (so : transport.SocketOpts) : IProp GF :=
  iprop(⌜p = null⌝ ∨ p ↦{ds} so)

/-- The `*TLSInfo` of the options: `nil`, or readable. -/
def transport.tlsAt (p : Loc) (dt : DFrac) (ti : transport.TLSInfo) : IProp GF :=
  iprop(⌜p = null⌝ ∨ p ↦{dt} ti)

end spec

end EtcdGrove
end Perennial
