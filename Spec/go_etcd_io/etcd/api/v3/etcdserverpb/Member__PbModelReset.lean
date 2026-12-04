/-
`(*etcdserverpb.Member).PbModelReset()` (#37 S4.3 batch H, 2026-12-04, `MemberUpdateRequest`'s files with `Name`, `ClientURLs` and `IsLearner` added, by the S4.1 recipe; `proto.Reset`): `*m = Member{}`, on an owned
message in any state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMember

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
abbrev Member.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ memberAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.Member.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val etcdserverpb.Member) }}

end spec

end EtcdGrove
end Perennial
