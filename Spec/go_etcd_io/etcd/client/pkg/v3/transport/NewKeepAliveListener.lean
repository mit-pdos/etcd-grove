/-
`transport.NewKeepAliveListener(l, scheme, tlscfg)` (`keepalive_listener.go`), the scheme not `"https"`: from the right to
serve a TCP listener (`tcpAcceptedFinal`), the right to serve the returned one, whose connections have the same contract and
the keep-alive options set, and `nil`.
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
abbrev transport.NewKeepAliveListener.spec : Prop :=
  ∀ (l : GoInterface) (scheme : GoString) (cfg : Loc) (la : GoString) (P Q : GoString → Proto GF),
  scheme ≠ go!"https" →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗
      lisServe l (tcpAcceptedFinal la P Q) }}
    (App (App (App (Val (@! transport.NewKeepAliveListener)) (Val #l)) (Val #scheme)) (Val #cfg))
  {{ (l' : GoInterface), RET (PairV #l' #interface.nil); lisServe l' (netAcceptedFinal la P Q) }}

end spec

end EtcdGrove
end Perennial
