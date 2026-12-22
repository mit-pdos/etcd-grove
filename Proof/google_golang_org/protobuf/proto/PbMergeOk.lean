/-
**A message type's merge** (`proto.Merge`'s vocabulary, the client's streamed `Get`, #101 item 7, 2026-12-21):
the protobuf model's `Merge(dst, src)` (`models/protobuf-go/proto/merge.go`) is
`modelOf(dst).PbModelMerge(modelOf(src).PbModelSelf())`, stuck if that returns `false` (a source of another
type, not modelled). `PbMergeC I` is what a merge is at a type `I`: the destination predicate `dst l c` (a
`*T` at `l` holding `c` while it is merged into: owned with its slices' capacity and its sub-messages
writable, as SpecPlan's `mergeDst`) and the content function `merge c src` (SpecPlan's `merge`, the type's
own law); `PbMergeOk I M` the contract of the type's generated `PbModelSelf` and `PbModelMerge` at it, as
`PbCodecOk` (`PbCodecOk.lean`) is of the codec methods: `*T` implements `pbModelMessage`, `PbModelSelf()` is
the receiver as an `interface{}`, `PbModelMerge(src)` of a frozen `*T` (`roC`) returns `true` and leaves
`dst l (merge c cs)`. Generic: no instance and no axiom here; `proto.MergePb` is proved from it, and each type
proves it from its methods' proved specs (`pbRangeRespC_mergeOk`, `etcdserverpb/PbRangeResponseMerge.lean`).
Also `ufWire_append` (unknown fields appended stay valid: a merge appends them).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- **Valid unknown fields appended stay valid** (a merge appends the source's to the destination's). -/
theorem ufWire_append {s : FieldSchema} {a b : List w8} (ha : ufWire s a) (hb : ufWire s b) :
    ufWire s (a ++ b) := by
  induction ha with
  | nil => simpa using hb
  | cons num wt tag v rest ht hv hr _ ih =>
    have e : tag ++ v ++ rest ++ b = tag ++ v ++ (rest ++ b) := by simp only [List.append_assoc]
    rw [e]
    exact .cons num wt tag v (rest ++ b) ht hv hr ih

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A message type's merge** (see the file header): the destination predicate and the content merge. -/
structure PbMergeC (I : PbTypeC GF) where
  /-- A `*T` at `l` holding `c` while it is merged into. -/
  dst : Loc → I.data.C → IProp GF
  /-- The content `src` merged into `c`. -/
  merge : I.data.C → I.data.C → I.data.C

/-- **The contract of a type's generated `PbModelSelf` and `PbModelMerge` at a merge `M`** (see the file
header). -/
def PbMergeOk (I : PbTypeC GF) (M : PbMergeC I) : Prop :=
  go.typeSetContains (go.GoType.PointerType I.data.ty)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true ∧
  -- `PbModelSelf()`
  (∀ (l : Loc),
    {{ (True : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelSelf")) (Val #()))
    {{ RET #(interface.mkOk (go.GoType.PointerType I.data.ty) #l); True }}) ∧
  -- `PbModelMerge(src)` of a frozen source of the same type
  (∀ (l : Loc) (c : I.data.C) (src : Loc) (cs : I.data.C),
    {{ M.dst l c ∗ I.data.roC src cs }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelMerge"))
        (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #src)))
    {{ RET #true; M.dst l (M.merge c cs) }})

end defs

end EtcdGrove
end Perennial
