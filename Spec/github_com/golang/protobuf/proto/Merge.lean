/-
github.com/golang/protobuf v1.5.4's `proto.Merge(dst, src)` of a frozen `*T` into a `*T` being merged into, at a
message type whose generated merge methods meet `PbMergeOk` and whose pointer type is a v2 message: v2's
`proto.Merge` of the two (`proto.MergePb.spec`). Translated with its body from the model
(`models/golang-protobuf/proto/proto.go`: v1.5.4's `protoV2.Merge(MessageV2(dst), MessageV2(src))`, unchanged).
Users: the client's `GetStreamToGetResponse` (`client/v3/kv.go`: each streamed chunk's `RangeResponse` merged
into one, at `RangeResponse`). Lean-first.
-/
module

public import Proof.github_com.golang.protobuf.proto.Base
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
abbrev proto.Merge.spec : Prop :=
  ∀ (I : PbTypeC GF) (M : PbMergeC I), PbMergeOk I M →
  go.typeSetContains (go.GoType.PointerType I.data.ty)
    google_golang_org.protobuf.reflect.protoreflect.ProtoMessage.ty = true →
  ∀ (dst : Loc) (c : I.data.C) (src : Loc) (cs : I.data.C),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.golang.protobuf.proto ∗ M.dst dst c ∗ I.data.roC src cs }}
    (App (App (Val (@! github_com.golang.protobuf.proto.Merge))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #dst)))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #src)))
  {{ RET #(); M.dst dst (M.merge c cs) }}

end spec

end EtcdGrove
end Perennial
