/-
`(*etcdserverpb.PutRequest).PbModelReset()` (#37 S4.1; `proto.Reset`): `*m = PutRequest{}`, on an owned
message in any state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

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
abbrev PutRequest.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ putReqAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.PutRequest.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val etcdserverpb.PutRequest) }}

end spec

end EtcdGrove
end Perennial
