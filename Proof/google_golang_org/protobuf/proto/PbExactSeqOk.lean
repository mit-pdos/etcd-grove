/-
**What the generated marshal writes, at every size, on the size caches its own size pass left** (`PbExactSeqOk`): the form
of `PbExactOk` for a type whose sub-messages have sub-messages (`TxnRequest`, `TxnResponse`).

`PbExactOk`'s append holds whatever the size caches hold. For these types that is not provable: a cached `PbModelSize`
of a sub-message on an empty cache sums its own sub-messages' cached sizes, and nothing says those are up to date. The
calls a marshal makes are, on one message (grpc's `codecV2.Marshal`, `encoding/proto/proto.go`: `proto.Size`, then
`MarshalOptions{UseCachedSize: true}`): `PbModelSize(false)`, `PbModelSize(true)`, `PbModelAppend(b, true)`. So the
message after the first is held in a state `F`, which the second keeps and the third takes.

`F` is the instance's to choose: whoever uses this learns of it only what the clauses say. It is a premise: nothing here
is assumed of any type.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbExactOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The generated marshal's bytes, at every size, its calls in their order** (see the file header). -/
def PbExactSeqOk (I : PbTypeC GF) (O : PbOwned I) (Q : I.data.C → Prop) : Prop :=
  ∃ F : PbHold → Loc → I.data.C → IProp GF,
  -- it is the message still
  (∀ (h : PbHold) (l : Loc) (c : I.data.C), F h l c ⊢ pbHeld I O h l c) ∧
  -- `PbModelSize(false)`, on a message held in any state, gives it
  (∀ (h : PbHold) (l : Loc) (c : I.data.C),
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ pbHeld I O h l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelSize")) (Val #false))
    {{ (n : w64), RET #n; F h l c }}) ∧
  -- `PbModelSize(true)` keeps it
  (∀ (h : PbHold) (l : Loc) (c : I.data.C),
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ F h l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelSize")) (Val #true))
    {{ (n : w64), RET #n; F h l c }}) ∧
  -- `PbModelAppend(b, true)` on it: if `nil`, `c`'s encoding was appended
  (∀ (h : PbHold) (l : Loc) (c : I.data.C) (b : GoSlice) (bs : List w8),
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ F h l c ∗ b ↦* bs ∗
        ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelAppend")) (Val #b))
        (Val #true))
    {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
        pbHeld I O h l c ∗
        (⌜err = GoInterface.nil⌝ -∗
          b' ↦* (bs ++ pbEncC I c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ ⌜Q c⌝) }})

end defs

end EtcdGrove
end Perennial
