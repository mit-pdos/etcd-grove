/-
`(*etcdserverpb.ResponseHeader).PbModelMergeFrom(src)` (#37 S4.1): a frozen `src` (or nil) merged into one
being decoded (`hdrMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeader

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
abbrev ResponseHeader.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : HdrC) (src : Loc) (cs : HdrC),
  {{ hdrDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ hdrRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.ResponseHeader.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); hdrDecSt l (if src = null then c else hdrMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
