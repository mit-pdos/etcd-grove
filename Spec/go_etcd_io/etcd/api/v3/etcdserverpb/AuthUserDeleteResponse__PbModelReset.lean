/-
`(*etcdserverpb.AuthUserDeleteResponse).PbModelReset()` (#37 S4.3 batch D, by the S4.1 recipe; `proto.Reset`): `*m = AuthUserDeleteResponse{}`, on an owned
message in any state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserDeleteResponse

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
abbrev AuthUserDeleteResponse.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ authUserDeleteRespAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserDeleteResponse.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val etcdserverpb.AuthUserDeleteResponse) }}

end spec

end EtcdGrove
end Perennial
