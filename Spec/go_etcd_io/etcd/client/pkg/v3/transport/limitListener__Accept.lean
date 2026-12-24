/-
`(*limitListener).Accept` (`limit_listen.go`): once fewer than `n` connections it accepted are open, a connection of the
wrapped listener, with the same contract (a `*limitListenerConn`, whose `Close` lets another in), or an error.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.LimitDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- See the file header. -/
abbrev transport.limitListener.Accept.spec : Prop :=
  ∀ (ln : Loc) (ii : GoInterfaceOk) (A : IProp GF) (la : GoString) (P Q : GoString → Proto GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗ transport.isLimitListener ln ii ∗
      lisAcceptOk ii A (netAccepted la P Q) ∗ A }}
    (App (Val (ln @!! go.GoType.PointerType transport.limitListener.ty @!! go!"Accept")) (Val #()))
  {{ (c : GoInterface) (err : GoInterface), RET (PairV #c #err);
      A ∗ ((⌜err = interface.nil⌝ ∗ netAccepted la P Q c) ∨ netErrOk err) }}

end spec

end EtcdGrove
end Perennial
