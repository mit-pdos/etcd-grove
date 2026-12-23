/-
**`proto.Marshal` of an `*etcdserverpb.InternalRaftRequest`, the post the codec gives** (etcd-grove#94 pinE, 2026-12-16; #91
landing B1, 2026-12-23): `proto.MarshalIRR.coreSpec` is `proto.MarshalIRR.spec` with an error arm that says only what the
error is, a `*pbcodec.Error` kept for good with the model's message, and none of `applyErrIs`, `notCtxTree`, `marshalErrIs`,
`errMsgP` (facts of the methods of the error's tree), which `proto.MarshalIRR.wp_proof` (`MarshalIRR.lean`) proves from it and
from `pbcodec`'s translated `Error`. It was the axiom `proto.MarshalIRR.coreOk`, without the size premise and without
`isPkgInit context`, until 2026-12-23; it is now proved from the translated codec (`proto.MarshalIRR.coreOk_of_codec`,
`MarshalIRRCodec.lean`; closed in `MarshalIRRCodecLinked.lean`), on no axiom of this repository.

**What `proto.Marshal` is here.** Not protobuf-go's code but the protobuf model's (`models/protobuf-go`, the
etcd project's `module_models`, #37 S3b; the one trusted step D1, `models/protobuf-go/proto/model.go`: the
model agrees with protobuf-go on the bytes and on the error's class, not on the error's value). Its error is a
`*pbcodec.Error` (`models/pbcodec/pbcodec.go:54-61`), returned exactly when a proto3 string field of the request is not
valid UTF-8 (`EtcdPb.irrRefused`, so not `apply.irrUtf8Ok`). The codec's other error, a sub-message whose append length
differs from its cached size, is proved impossible: `modelMarshal` computes the sizes, then appends with them, and the
frozen message has every size cache in protobuf's invariant (`pbCacheInv`).

**The premises.**
- `irrSize c < 2 ^ 48`: `Marshal` allocates the encoded size, and `make` panics from `2 ^ 48` bytes on (Go test
  `examples/axiomcx/marshaluserbig`); the axiom lacked it, and was false.
- `isPkgInit context`: the error arm says that the error is neither context variable's value, which needs what they hold;
  `proto` does not import `context`.
- the frozen message (`irrRoC`), hidden cells included: it has `ufWire` at every level, so the unknown fields cannot encode a
  field the message declares (`notes/axiom-review/request-unknown-known-field.md`).
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalIRR
public import Net.Spec.models_lab.pbcodec.Error__Error

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- The invalid-UTF-8 error of the protobuf model's generated codecs (`&pbcodec.Error{Msg: "string field contains
invalid UTF-8"}`). -/
abbrev proto.utf8ErrMsg : GoString := go!"string field contains invalid UTF-8"

/-- See the file header: `proto.MarshalIRR.spec` whose error arm is a `*pbcodec.Error` holding `proto.utf8ErrMsg`, kept for
good, that is neither context variable's value. -/
abbrev proto.MarshalIRR.coreSpec : Prop :=
  ∀ (p : Loc) (c : EtcdPb.IrrC) (rq : apply.IRRModel),
  apply.irrRepr c → apply.irrOfC c = rq → apply.irrDepthOk rq → irrSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗ EtcdPb.irrRoC p c }}
    (App (Val (@! google_golang_org.protobuf.proto.Marshal))
      (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.InternalRaftRequest.ty) #p)))
  {{ (d : GoSlice) (err : GoInterface), RET (PairV #d #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ (bs : List w8),
        d ↦* bs ∗ ownSliceCap w8 d (DFrac.own 1) ∗
        ⌜apply.irrDecode bs = some rq ∧ (rq.header ≠ none → bs ≠ []) ∧
          apply.irrPutsLe bs.length rq⌝) ∨
      (⌜¬ apply.irrUtf8Ok rq⌝ ∗ ∃ l : Loc,
        ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #l⌝ ∗
        l ↦□ models_lab.pbcodec.Error.mk proto.utf8ErrMsg ∗
        (□ ∀ c : GoInterface, globalAddr _root_.Perennial.context.Canceled ↦□ c -∗ ⌜c ≠ err⌝) ∗
        (□ ∀ c : GoInterface, globalAddr _root_.Perennial.context.DeadlineExceeded ↦□ c -∗ ⌜c ≠ err⌝)) }}

end spec

section leaf
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- `*pbcodec.Error`'s method set is `Error() string` only (goose's `ptr_method_set`). -/
theorem proto.pbcodecError_methods [models_lab.pbcodec.Assumptions] :
    _root_.Perennial.errors.isLeafError ⟨go.GoType.PointerType models_lab.pbcodec.Error.ty, v⟩ ∧
    methodSet (go.GoType.PointerType models_lab.pbcodec.Error.ty) !! go!"Is" = none ∧
    methodSet (go.GoType.PointerType models_lab.pbcodec.Error.ty) !! go!"As" = none ∧
    methodSet (go.GoType.PointerType models_lab.pbcodec.Error.ty) !! go!"GRPCStatus" = none ∧
    methodSet (go.GoType.PointerType models_lab.pbcodec.Error.ty) !! go!"Format" = none ∧
    methodSet (go.GoType.PointerType models_lab.pbcodec.Error.ty) !! go!"Error" =
      some (go.signature.Signature [] false [go.string]) := by
  have h := fun m =>
    go.method_set_is (t := go.GoType.PointerType models_lab.pbcodec.Error.ty) m
  have hAs := h go!"As"; have hU := h go!"Unwrap"; have hIs := h go!"Is"
  have hG := h go!"GRPCStatus"; have hF := h go!"Format"; have hE := h go!"Error"
  simp only [go.methodSetLookup_cons, go.methodSetLookup_nil, gooseReduceIteDecide] at hAs hU hIs hG hF hE
  exact ⟨by simp [_root_.Perennial.errors.isLeafError, hAs, hU], hIs, hAs, hG, hF, hE⟩

/-- A `*pbcodec.Error` is a leaf pointer error (`errLeaf`) and a plain node (`errors.plainErrNode`). -/
theorem proto.pbcodecError_leaf [models_lab.pbcodec.Assumptions] (l : Loc) :
    errLeaf ⟨go.GoType.PointerType models_lab.pbcodec.Error.ty, #l⟩ ∧
    errors.plainErrNode ⟨go.GoType.PointerType models_lab.pbcodec.Error.ty, #l⟩ := by
  obtain ⟨hleaf, hIs, hAs, hG, hF, hE⟩ := proto.pbcodecError_methods (v := #l)
  exact ⟨⟨⟨_, _, rfl, rfl⟩, hleaf, by simp [hIs], hG, hF, hE⟩, hAs, hG, hF⟩

end leaf

section notCtx
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A leaf pointer error that is a plain node and neither context variable's value is `notCtxTree`**: its
one-error tree (`errors.errorIsTree_leaf`) holds no context error. -/
theorem proto.notCtxTree_ptrLeaf [_root_.Perennial.errors.Assumptions] (e : GoInterfaceOk) (h : errLeaf e) (hp : errors.plainErrNode e) :
    errMsgOk (GF := GF) e ∗
      (□ ∀ c : GoInterface, globalAddr _root_.Perennial.context.Canceled ↦□ c -∗
        ⌜c ≠ GoInterface.ok e⌝) ∗
      (□ ∀ c : GoInterface, globalAddr _root_.Perennial.context.DeadlineExceeded ↦□ c -∗
        ⌜c ≠ GoInterface.ok e⌝) ⊢
    notCtxTree (GoInterface.ok e) := by
  iintro ⟨#Hm, #Hc, #Hd⟩
  iunfold notCtxTree
  isplitl
  · iintro !> %c #Hcv
    ihave %Hne := Hc $$ %c Hcv
    iunfold errors.noMatchTree
    iexists (· = GoInterface.ok e), (fun _ => False)
    isplitl
    · iapply _root_.Perennial.errors.errorIsTree_leaf e _ c h.2.1 h.2.2.1
    isplitl
    · ipureintro
      refine ⟨rfl, _root_.Perennial.errors.treeTyped_pointer e c h.1, ?_⟩
      rintro ii hii
      cases hii
      exact ⟨fun h' => Hne h'.symm, id⟩
    · iintro !> %ii %hii
      cases hii
      iunfold ctxFreeNode
      isplitr
      · ipureintro; exact hp
      · iexact Hm
  · iintro !> %c #Hcv
    ihave %Hne := Hd $$ %c Hcv
    iunfold errors.noMatchTree
    iexists (· = GoInterface.ok e), (fun _ => False)
    isplitl
    · iapply _root_.Perennial.errors.errorIsTree_leaf e _ c h.2.1 h.2.2.1
    isplitl
    · ipureintro
      refine ⟨rfl, deTyped_single e (deTypedErr_ptr e h.1), ?_⟩
      rintro ii hii
      cases hii
      exact ⟨fun h' => Hne h'.symm, id⟩
    · iintro !> %ii %hii
      cases hii
      iunfold ctxFreeNode
      isplitr
      · ipureintro; exact hp
      · iexact Hm

end notCtx

end EtcdGrove
end Perennial
