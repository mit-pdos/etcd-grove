/-
`(*etcdserverpb.DeleteRangeRequest).PbModelClone()` (#37 S4.3, by the S4.1 recipe; `proto.Clone`): a nil receiver returned as is;
a frozen one (`delRangeReqRoC`) merged into a new `DeleteRangeRequest{}`, which then holds exactly its content, owned
(`delRangeReqDecC`: owned, its empty `bytes` fields nil). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeRequest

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
abbrev DeleteRangeRequest.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : DelRangeReqC),
  {{ (⌜l = null⌝ ∨ delRangeReqRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DeleteRangeRequest.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.DeleteRangeRequest.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.DeleteRangeRequest.ty) #l'⌝ ∗
        delRangeReqDecC l' c }}

end spec

end EtcdGrove
end Perennial
