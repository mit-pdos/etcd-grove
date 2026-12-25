/-
`(*keepaliveListener).Accept` (`keepalive_listener.go`), over a listener whose `Accept` gives `*net.TCPConn`s
(`tcpAcceptedFinal`): a connection with the same contract, a `*keepAliveConn`, or an error. Its errors include a failed
`SetKeepAlive`, wrapped by `fmt.Errorf`: the connection is then dropped, not closed
(`nonissues/etcd-transport-keepalive-accept-error-leaks-conn.md`).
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
abbrev transport.keepaliveListener.Accept.spec : Prop :=
  ∀ (k : Loc) (ii : GoInterfaceOk) (A : IProp GF) (la : GoString) (P Q : GoString → Proto GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗
      k.[transport.keepaliveListener, go!"Listener"] ↦□ GoInterface.ok ii ∗
      lisAcceptOk ii A (tcpAcceptedFinal la P Q) ∗ A }}
    (App (Val (k @!! go.GoType.PointerType transport.keepaliveListener.ty @!! go!"Accept")) (Val #()))
  {{ (c : GoInterface) (err : GoInterface), RET (PairV #c #err);
      A ∗ ((⌜err = interface.nil⌝ ∗ netAcceptedFinal la P Q c) ∨ netErrOk err) }}

end spec

end EtcdGrove
end Perennial
