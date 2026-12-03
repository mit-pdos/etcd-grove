/-
`(*etcdserverpb.PutResponse).PbModelMergeFrom(src)` (#37 S4.1): a frozen `src` (or nil) merged into a
`PutResponse` being decoded (`putRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse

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
abbrev PutResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : PutRespC) (src : Loc) (cs : PutRespC),
  {{ putRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ putRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.PutResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); putRespDecSt l (if src = null then c else putRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
