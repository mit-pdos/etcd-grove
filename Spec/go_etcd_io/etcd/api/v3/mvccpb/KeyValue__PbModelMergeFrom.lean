/-
`(*mvccpb.KeyValue).PbModelMergeFrom(src)` (#37 S4.1): a frozen `src` (or nil) merged into one
being decoded (`kvMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbKeyValue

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
abbrev mvccpb.KeyValue.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : KvC) (src : Loc) (cs : KvC),
  {{ kvDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ kvRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType mvccpb.KeyValue.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); kvDecSt l (if src = null then c else kvMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
