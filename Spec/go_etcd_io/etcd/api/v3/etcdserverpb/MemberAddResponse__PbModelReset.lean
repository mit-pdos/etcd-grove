/-
`(*etcdserverpb.MemberAddResponse).PbModelReset()` (#37 S4.3 batch H, 2026-12-04, `MemberRemoveResponse`'s files with a singular `Member` (field 2) handled as its `Header` is (`optMember`, as `PutResponse`'s `optKv`), by the S4.1 recipe; `proto.Reset`): `*m = MemberAddResponse{}`, on an owned
message in any state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberAddResponse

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
abbrev MemberAddResponse.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ memberAddRespAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberAddResponse.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val etcdserverpb.MemberAddResponse) }}

end spec

end EtcdGrove
end Perennial
