/-
`proto.Merge(dst, src)` of a frozen `*T` into a `*T` being merged into, at a message type whose generated merge
methods meet `PbMergeOk` (`PbMergeOk.lean`): the destination holds the type's `merge` of the two contents and
stays a merge destination; the source, frozen, is unchanged. Translated with its body over the protobuf model
(`models/protobuf-go/proto/merge.go`); users: the client's `GetStreamToGetResponse` (`client/v3/kv.go`, each
streamed chunk's `RangeResponse` merged into one), at `RangeResponse` (`pbRangeRespC_mergeOk`). SpecPlan's
`Proto.Merge.spec` (`SpecPlan/Spec/google_golang_org/protobuf/proto/Merge.lean`): the same shape (`mergeDst`,
`merge`), the source here frozen (`roC`, as every source this tree merges from is) instead of `msgAt` at any
fraction. Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMergeOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev proto.MergePb.spec : Prop :=
  ∀ (I : PbTypeC GF) (M : PbMergeC I), PbMergeOk I M →
  ∀ (dst : Loc) (c : I.data.C) (src : Loc) (cs : I.data.C),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ M.dst dst c ∗
      I.data.roC src cs }}
    (App (App (Val (@! google_golang_org.protobuf.proto.Merge))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #dst)))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #src)))
  {{ RET #(); M.dst dst (M.merge c cs) }}

end spec

end EtcdGrove
end Perennial
