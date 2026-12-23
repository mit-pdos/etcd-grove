/-
**The trust boundary of `proto.Marshal` of an `*etcdserverpb.InternalRaftRequest`**, narrowed (etcd-grove#94
pinE, helper marshal, 2026-12-16): `proto.MarshalIRR.coreSpec` is `proto.MarshalIRR.spec` with an error arm that
says only what the error is, a fresh `*pbcodec.Error` kept for good with the model's message, and none of
`applyErrIs`, `notCtxTree`, `marshalErrIs`, `errMsgP` (facts of the methods of the error's tree), which
`proto.MarshalIRR.wp_proof` (`MarshalIRR.lean`) now proves from it and from `pbcodec`'s translated `Error`.
Until then the axiom was `proto.MarshalIRR.wp_proof` itself (pin gate rows `dyn proto.MarshalIRR.wp_proof
.Error .Is .Unwrap`: its post claimed methods of the nodes of an existential error tree).

**What `proto.Marshal` is here.** Not protobuf-go's code but the protobuf model's (`models/protobuf-go`, the
etcd project's `module_models`, #37 S3b; the one trusted step D1, `models/protobuf-go/proto/model.go`: the
model agrees with protobuf-go on the bytes and on the error's class, not on the error's value). Its error, on
every path, is a `*pbcodec.Error` (`models/pbcodec/pbcodec.go:54-61`, translated with its body,
`Net/Code/models_lab/pbcodec.lean:132`, pinned by `pbcodec.Assumptions`, which `etcdserverpb.Assumptions`
imports, `Code/go_etcd_io/etcd/api/v3/etcdserverpb.lean:267`):
- `Marshal` (`models/protobuf-go/proto/encode.go:105-118`): a non-`nil` message (here a non-`nil`
  `*InternalRaftRequest` interface) goes to `modelOf(m)` (`model.go`, a type assertion to the methods'
  interface, which `*InternalRaftRequest` has) and `MarshalOptions{}.modelMarshal(nil, x)`, whose error it
  returns as is (`modelEmptyBytes` returns no error).
- `modelMarshal` (`model.go`): returns `x.PbModelAppend(b, true)`'s error as is, else `errRequiredNotSet`
  only if `!x.PbModelIsInit()`; `InternalRaftRequest.PbModelIsInit` returns `true` (proto3: every generated
  `PbModelIsInit` of etcd's API packages is `return true`), so that error is never returned.
- `PbModelAppend` of `InternalRaftRequest` and of every message it reaches (pbgen's pbmodel mode,
  translated: `Code/go_etcd_io/etcd/api/v3/etcdserverpb/chunk0.lean:48434`, `ptr_PbModelAppend_unfold` in
  `etcdserverpb.Assumptions`, `chunk1.lean:216`; the sub-messages' in `authpb.lean`, `membershippb.lean`,
  `mvccpb.lean`) has exactly three kinds of error return: a sub-message's `PbModelAppend` error passed up as
  is (`b2, err := m.F.PbModelAppend(b, cached); if err != nil { return b2, err }`); `&pbcodec.Error{Msg:
  "string field contains invalid UTF-8"}` (`if !pbcodec.ValidString(m.F)`: 42 sites in `etcdserverpb`'s
  `chunk0.lean`, 1 in `authpb.lean` (2314), 5 in `membershippb.lean` (233, 267, ...), none in `mvccpb`); and
  `&pbcodec.Error{Msg: "size mismatch"}` (a sub-message whose append length differs from its cached size:
  107 sites in `etcdserverpb`, 2 in `authpb`, 3 in `membershippb`, 2 in `mvccpb`). (The third message, `"cannot
  parse invalid wire-format data"`, is `PbModelUnmarshal`'s, not reached here.) So every error is a fresh
  `*pbcodec.Error` with one of two messages.
- The size mismatch is excluded: `modelMarshal` computes the sizes (`PbModelSize(false)`, which stores every
  level's size cache) and then appends with the cached sizes, so a mismatch needs a write of the content (owned
  read-only by the precondition) or of a size cache to another value than the content's size (excluded by protobuf's
  invariant, `pbCacheInv`, which the frozen message holds at every level). The invalid-UTF-8 error is returned exactly when a proto3 string field of the
  request is not valid UTF-8 (`apply.irrUtf8Ok`), as before.

**The context variables** (what `notCtxTree` needs of the error, besides its methods): the error is not the
value of `context.Canceled` (an `errors.New` `*errorString`, go1.27.3 `src/context/context.go:168`) nor of
`context.DeadlineExceeded` (`deadlineExceededError{}`, `context.go:172`): both are set by `context`'s
initializer, before any call, and kept for good (`↦□`), and neither is of type `*pbcodec.Error` (the error is
allocated by this call in any case). The statement before the narrowing claimed this already, inside
`notCtxTree` (`errors.Is` against both answers `false`).

**Known false at 2^48 bytes and more** (interim, #91; to be repaired by the landing that proves this statement from
the translated body): the statement has no premise on the size, and `Marshal` of a request whose encoding takes 2^48
bytes or more panics (`makeslice`; Go test `examples/axiomcx/marshaluserbig`, which
shows the same gap of `proto.MarshalUser` and `proto.MarshalRole`). Below it, the premise is the translated body's (`proto.MarshalPb.wp_proof` at
`pbIrrC`): the codec's frozen message, hidden cells included. Until 2026-12-23 it was
`apply.internalRaftRequestFullIs`, and the statement was false for two reasons that premise allowed: it owns neither
`state` nor `sizeCache`, which `Marshal` writes; and it holds the unknown fields at any bytes, so they could encode a
field the message declares (at a wire type its decoder takes), and `Marshal`'s bytes would decode to another request
than the post says (`notes/axiom-review/request-unknown-known-field.md`, Go test
`examples/axiomcx/unknownknownfield`). The frozen message has `ufWire` at every level, which excludes it.

The axiom claims no method of any value: its post has the error's dynamic type, a points-to and the two
inequalities only.
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalIRR
public import Net.Spec.models_lab.pbcodec.Error__Error

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- The invalid-UTF-8 error of the protobuf model's generated codecs (`&pbcodec.Error{Msg: "string field contains
invalid UTF-8"}`). -/
abbrev proto.utf8ErrMsg : GoString := go!"string field contains invalid UTF-8"

/-- See the file header: `proto.MarshalIRR.spec` whose error arm is a fresh `*pbcodec.Error` holding
`proto.utf8ErrMsg`, kept for good, that is neither context variable's value. -/
abbrev proto.MarshalIRR.coreSpec : Prop :=
  ∀ (p : Loc) (c : EtcdPb.IrrC) (rq : apply.IRRModel),
  apply.irrRepr c → apply.irrOfC c = rq → apply.irrDepthOk rq →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ EtcdPb.irrRoC p c }}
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

/-- The trust boundary of `proto.Marshal` of an `*InternalRaftRequest` (see the file header and
`Spec/google_golang_org/protobuf/proto/MarshalIRR.lean`'s; until etcd-grove#94 pinE the axiom
`proto.MarshalIRR.wp_proof`, now a theorem from this one). -/
axiom proto.MarshalIRR.coreOk [_root_.Perennial.google_golang_org.protobuf.proto.Assumptions] :
  proto.MarshalIRR.coreSpec (GF := GF) (hG := hG)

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
