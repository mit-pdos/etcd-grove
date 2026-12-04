/-
`(*etcdserverpb.ResponseOp).PbModelMergeFrom(src)` (#37 S4.3 batch E): a frozen `src` (or nil) merged into a
`ResponseOp` being decoded (`respOpDecSt`): `respOpMergeC`. Mutually recursive with `TxnResponse.PbModelMergeFrom`
(proved together, `ResponseOp__PbModelMergeFrom.lean`, by induction on `src`'s size). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseOwn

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
abbrev ResponseOp.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : RespOpC) (src : Loc) (cs : RespOpC),
  {{ respOpDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ respOpRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.ResponseOp.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); respOpDecSt l (if src = null then c else respOpMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
