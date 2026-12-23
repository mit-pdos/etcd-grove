/-
**Which error a failing generated marshal returns** (#91, landing B, 2026-12-23), beside `PbMarshalFailOk`
(`PbMarshalFailOk.lean`), which says only that it is not `nil`.

- `pbUtf8Err err`: `err` is a `*pbcodec.Error` holding the model's invalid-UTF-8 message, kept for good.
- `PbAppendErr ty roC fresh size refused`: `(*T).PbModelAppend(b, cached)` of a frozen message whose content is
  `refused` returns that error, and gives the buffer back. One statement for every message type, so that a parent's
  proof takes its sub-messages' at their own `roC` and `fresh`.
- `PbMarshalErrOk I refused`: what `proto.Marshal` needs of a type (`proto.MarshalPbErr.spec`): the uncached size pass
  gives a witness `fresh` with which the append of a `refused` content returns that error; and `refused` contents do not
  marshal.

**Why not `¬ marshals`** (and why `PbMarshalFailOk` is not strengthened instead). In Go, a request nested too deep still
marshals, with a `nil` error: `Marshal` checks no nesting (the size pass and the append, `models/protobuf-go/proto/model.go`'s
`modelMarshal`; protobuf-go v1.36.12 `proto/encode.go:174-210`); only `Unmarshal` does (`internal/impl/decode.go:105`, at
most `protowire.DefaultRecursionLimit` = 10000 levels). `marshals` means "encodes and round-trips", so for
`InternalRaftRequest` it includes the nesting of its transaction (`irrWTxn`, `PbInternalRaftRequestSubs.lean`), and "does
not marshal, so an error" is not what Go does there. (Read off the code, not proved in Lean.) `refused` is the instance's
own: the contents with a `string` field that is not valid UTF-8, at any level. Of a content neither `refused` nor
marshalling, this file says nothing.

**The size mismatch** is the generated append's only other error (`&pbcodec.Error{Msg: "size mismatch"}`, a parent whose
sub-message's bytes are not as many as its size): the instances' proofs exclude it, the sizes being computed from the
same frozen content.

**The context variables**: that the error is neither `context.Canceled`'s value nor `context.DeadlineExceeded`'s needs
the values these variables hold, which `context`'s initializer sets: `pbUtf8Err_notCtx` (`PbUtf8ErrCtx.lean`), from
`isPkgInit` of `context`. It cannot be part of this law: freshness of the error's location says nothing of what a variable
holds, and `proto` does not import `context`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Net.GeneratedProof.models_lab.pbcodec

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The protobuf model's invalid-UTF-8 error message. -/
abbrev pbUtf8ErrMsg : GoString := go!"string field contains invalid UTF-8"

/-- **The invalid-UTF-8 error of the generated codecs** (`&pbcodec.Error{Msg: "string field contains invalid
UTF-8"}`), kept for good. -/
def pbUtf8Err (err : GoInterface) : IProp GF :=
  iprop(∃ e : Loc, ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
    e ↦□ models_lab.pbcodec.Error.mk pbUtf8ErrMsg)

instance pbUtf8Err_persistent (err : GoInterface) : Persistent (pbUtf8Err (GF := GF) err) := by
  unfold pbUtf8Err; infer_instance

instance pbErr_ite_persistent (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- **`(*T).PbModelAppend(b, cached)` of a frozen message whose content is `refused`** (a `string` field that is not
valid UTF-8): the invalid-UTF-8 error, with the buffer given back (`sliceKeep`: `b`'s array). -/
def PbAppendErr {C : Type} (ty : go.GoType) (roC fresh : Loc → C → IProp GF) (size : C → Nat)
    (refused : C → Prop) : Prop :=
  ∀ (l : Loc) (c : C) (b : GoSlice) (bs : List w8) (cached : Bool),
  refused c → bs.length + size c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ roC l c ∗ (if cached then fresh l c else True) ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType ty @!! go!"PbModelAppend")) (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗ sliceKeep w8 b b' ∗ pbUtf8Err err }}

/-- **A `refused` content makes the generated marshal return the invalid-UTF-8 error** (see the file header). -/
def PbMarshalErrOk (I : PbTypeC GF) (refused : I.data.C → Prop) : Prop :=
  (∀ c, refused c → ¬ I.data.marshals (I.data.modelOf c)) ∧
  ∃ fresh : Loc → I.data.C → IProp GF,
  (∀ (l : Loc) (c : I.data.C), Persistent (fresh l c)) ∧
  -- PbModelSize(false): the size, and the witness
  (∀ (l : Loc) (c : I.data.C),
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ I.data.roC l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelSize")) (Val #false))
    {{ (n : w64), RET #n; ⌜I.data.size c < 2 ^ 63 → sint.Z n = I.data.size c⌝ ∗
        (⌜I.data.size c < 2 ^ 63⌝ -∗ fresh l c) }}) ∧
  PbAppendErr I.data.ty I.data.roC fresh I.data.size refused

end defs

end EtcdGrove
end Perennial
