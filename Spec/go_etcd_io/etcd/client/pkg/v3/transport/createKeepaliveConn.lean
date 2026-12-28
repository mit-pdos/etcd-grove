/-
`transport.createKeepaliveConn(c)` (`keepalive_listener.go`) on a `*net.TCPConn`: a new `*keepAliveConn` that embeds it, and
`nil`. (Any other type gives `ErrNotTCP`; `keepaliveListener` wraps only the `*net.TCPListener`.)
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.ListenerBase

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.client.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev transport.createKeepaliveConn.spec : Prop :=
  ∀ (t : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport }}
    (App (Val (@! transport.createKeepaliveConn))
      (Val #(interface.mkOk (go.GoType.PointerType _root_.Perennial.net.TCPConn.ty) #t)))
  {{ (k : Loc), RET (PairV #k #interface.nil); k.[transport.keepAliveConn, go!"TCPConn"] ↦ t }}

end spec

end EtcdGrove
end Perennial
