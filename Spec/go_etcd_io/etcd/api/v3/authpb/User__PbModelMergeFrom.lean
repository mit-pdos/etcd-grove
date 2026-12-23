/-
`(*authpb.User).PbModelMergeFrom(src)` (#91 landing B2, 2026-12-23): a frozen `src` (or nil) merged into a
`User` being decoded (`authUserMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.authpb.PbUser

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
abbrev User.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserC) (src : Loc) (cs : AuthUserC),
  {{ authUserDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ authUserRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType authpb.User.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); authUserDecSt l (if src = null then c else authUserMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
