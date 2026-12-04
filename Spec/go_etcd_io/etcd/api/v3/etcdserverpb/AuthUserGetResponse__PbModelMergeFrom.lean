/-
`(*etcdserverpb.AuthUserGetResponse).PbModelMergeFrom(src)` (#37 S4.3 batch H, 2026-12-04; by the S4.1 recipe): a frozen `src` (or nil) merged into a
`AuthUserGetResponse` being decoded (`authUserGetRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`; `src`'s roles appended). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGetResponse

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
abbrev AuthUserGetResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserGetRespC) (src : Loc) (cs : AuthUserGetRespC),
  {{ authUserGetRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ authUserGetRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserGetResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); authUserGetRespDecSt l (if src = null then c else authUserGetRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
