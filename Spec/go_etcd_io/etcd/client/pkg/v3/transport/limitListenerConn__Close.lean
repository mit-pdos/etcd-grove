/-
`(*limitListenerConn).Close()` (`limit_listen.go`): the wrapped connection's `Close`, and the listener's `release`, once.
Any thread may call it, any number of times.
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
abbrev transport.limitListenerConn.Close.spec : Prop :=
  ∀ (lc : Loc) (ii : GoInterfaceOk) (R : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗ transport.isLimitConn lc ii ∗ errMethodOk ii go!"Close" R }}
    (App (Val (lc @!! go.GoType.PointerType transport.limitListenerConn.ty @!! go!"Close")) (Val #()))
  {{ (err : GoInterface), RET #err; netErrOrNil err ∗ □ R }}

end spec

end EtcdGrove
end Perennial
