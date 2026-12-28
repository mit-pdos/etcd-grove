/-
`(*limitListener).release()` (`limit_listen.go`) receives one.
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
abbrev transport.limitListener.release.spec : Prop :=
  ∀ (ln : Loc) (ii : GoInterfaceOk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗ transport.isLimitListener ln ii }}
    (App (Val (ln @!! go.GoType.PointerType transport.limitListener.ty @!! go!"release")) (Val #()))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
