/-
`(*etcdserverpb.RequestOp).PbModelMergeFrom(src)` (#37 S4.3 batch E): a frozen `src` (or nil) merged into a
`RequestOp` being decoded (`reqOpDecSt`): `reqOpMergeC`. Mutually recursive with `TxnRequest.PbModelMergeFrom`
(proved together, `RequestOp__PbModelMergeFrom.lean`, by induction on `src`'s size). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestOwn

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
abbrev RequestOp.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : ReqOpC) (src : Loc) (cs : ReqOpC),
  {{ reqOpDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ reqOpRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestOp.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); reqOpDecSt l (if src = null then c else reqOpMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
