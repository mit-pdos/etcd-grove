/-
`(*etcdserverpb.DowngradeRequest).PbModelReset()` (#37 S4.3 batch I, `AuthenticateRequest`'s with an enum; `proto.Reset`): `*m = DowngradeRequest{}`, on an owned
message in any state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeRequest

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev DowngradeRequest.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ downgradeReqAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DowngradeRequest.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val etcdserverpb.DowngradeRequest) }}

end spec

end EtcdGrove
end Perennial
