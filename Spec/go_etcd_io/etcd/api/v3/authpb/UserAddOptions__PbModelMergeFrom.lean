/-
`(*authpb.UserAddOptions).PbModelMergeFrom(src)` (#37 S4.3 batch F, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `UserAddOptions` being decoded (`userAddOptsDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`userAddOptsMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.authpb.PbUserAddOptions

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
abbrev UserAddOptions.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : UserAddOptsC) (src : Loc) (cs : UserAddOptsC),
  {{ userAddOptsDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ userAddOptsRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType authpb.UserAddOptions.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); userAddOptsDecSt l (if src = null then c else userAddOptsMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
