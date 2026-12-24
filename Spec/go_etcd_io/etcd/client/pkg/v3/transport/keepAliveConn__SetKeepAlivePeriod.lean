/-
`(*keepAliveConn).SetKeepAlivePeriod(d)` (`keepalive_listener*.go`) on the acceptor's end of a connection: the embedded
`*net.TCPConn`'s; an error of a connection, or `nil`.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.ListenerBase

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net go_etcd_io.etcd.client.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- See the file header. -/
abbrev transport.keepAliveConn.SetKeepAlivePeriod.spec : Prop :=
  ∀ (k t : Loc) (cn : Nat) (a : GoString) (x y : GoInterface) (d : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗
      k.[transport.keepAliveConn, go!"TCPConn"] ↦□ t ∗ net.connAt t cn true a x y ∗
      connIs (Gg := hG.goose_globalGS) cn }}
    (App (Val (k @!! go.GoType.PointerType transport.keepAliveConn.ty @!! go!"SetKeepAlivePeriod")) (Val #d))
  {{ (err : GoInterface), RET #err; netErrOrNil err }}

end spec

end EtcdGrove
end Perennial
