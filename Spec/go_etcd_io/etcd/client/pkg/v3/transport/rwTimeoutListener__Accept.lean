/-
`(*rwTimeoutListener).Accept` (`timeout_listener.go`): a connection of the wrapped listener, wrapped in a `*timeoutConn`, with the
contract of a connection; or an error. The wrapped listener's connections must be ones whose read deadline fails only for good
(`netAcceptedFinal`), as those of a `*net.TCPListener` and of etcd's `keepaliveListener` are: `timeoutConn` relies on it.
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
abbrev transport.rwTimeoutListener.Accept.spec : Prop :=
  ∀ (ln : Loc) (ii : GoInterfaceOk) (A : IProp GF) (la : GoString) (P Q : GoString → Proto GF) (wt rt : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗ 
      ln.[transport.rwTimeoutListener, go!"Listener"] ↦□ GoInterface.ok ii ∗
      ln.[transport.rwTimeoutListener, go!"writeTimeout"] ↦□ wt ∗ ln.[transport.rwTimeoutListener, go!"readTimeout"] ↦□ rt ∗
      lisAcceptOk ii A (netAcceptedFinal la P Q) ∗ A }}
    (App (Val (ln @!! go.GoType.PointerType transport.rwTimeoutListener.ty @!! go!"Accept")) (Val #()))
  {{ (c : GoInterface) (err : GoInterface), RET (PairV #c #err);
      A ∗ ((⌜err = interface.nil⌝ ∗ netAccepted la P Q c) ∨ netErrOk err) }}

end spec

end EtcdGrove
end Perennial
