/-
`transport.newKeepAliveListener(cfg, addr)` (`listener.go`) with `cfg` `nil`: listens at `addr` (`net.Listen`), a valid
address or a wildcard whose protocols are set (`lisAddrProto`); the right to serve the listener, whose connections have
the keep-alive options set, or an error and no listener.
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

/-- See the file header. -/
abbrev transport.newKeepAliveListener.spec : Prop :=
  ∀ (la : GoString) (P Q : GoString → Proto GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗ lisAddrProto la P Q }}
    (App (App (Val (@! transport.newKeepAliveListener)) (Val #null)) (Val #la))
  {{ (l : GoInterface) (err : GoInterface), RET (PairV #l #err); (⌜err = interface.nil⌝ ∗ lisServe l (netAccepted la P Q)) ∨ (⌜l = interface.nil⌝ ∗ netErrOk err) }}

end spec

end EtcdGrove
end Perennial
