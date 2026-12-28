/-
**A context the client's watch takes** (`watchCtx`; 2026-11-04, W1 of Q1 (b),
`notes/k8s-compactor-plan.md`, the user's approval of D1 (a)). Lean-first.

The client's watch reads two things of its caller's context (W0's survey):
- its `Done()` channel, in the `select`s of `Watch`, `serveSubstream`, `waitCancelSubstreams` and
  `sendCloseSubstream`;
- its `Err()`: while it may not be done (`waitCancelSubstreams`, `closeSubstream`), and once it is
  (`closeSubstream`, after `waitCancelSubstreams` saw `Done()` closed: the error is not `nil`).
Its gRPC stream runs under a context of its own, `WithCancel(&valCtx{ctx})` (an `isContext`). So the
watch's premise on the caller's context is `isContext`'s `Done()` triple (`"#HDone"`: a channel with
`isContextDone`) and its `Err()` triples (`"#HErr"`, Go's contract of `Err()`), without its `Value()`
or its `*cancelCtx` parent. Every `isContext` gives both (`watchCtx_of_isContext`). So does a context
outside Perennial's model whose `Done()` is one broadcast channel, such as k8s's
`wait.ContextForChannel(stop)` (`channelContext.Err`'s spec is of this form).

Since premise fixes 8 (D5, approved by etcd-grove-81) its outgoing metadata is grpc's
(`metadata.outgoingCtxOkC`, `"#HOut"`): `streamKeyFromCtx` reads it, and the stream context
`WithCancel(&valCtx{ctx})` reaches it through `valCtx`'s promoted `Value`.

Since the context sweep's fixes (2026-11-13, decided by etcd-grove-81; `notes/ctx-sweep-fixes.md`)
it also has `isContext`'s `Value(&cancelCtxKey)` triple (`"#HCC"`: the call returns, and a
`*cancelCtx` it returns is a valid one, `isCancelCtxAny`): `WithCancel(&valCtx{ctx})`'s
`propagateCancel` calls `parentCancelCtx(&valCtx{ctx})`, which calls `ctx.Value(&cancelCtxKey)`
(promoted) and dereferences a `*cancelCtx` it returns (go1.27.3 `context.go:388-392`). Without the
clause, a context whose `Value` panics there, or returns a typed-nil `*cancelCtx`, met the premise and
made the watch panic (`examples/premisefix/watchctx`).

Since 2026-12-28 (discovery) `"#HDone"` lets `Done()` return nil (`doneOrNil`), as `context.Background()`'s does: a
`select` case on a nil channel never fires. `v3discovery`'s `waitPeers` watches under `Background()`.
-/
module

public import Perennial.Proof.context
public import Proof.context.LibKeysChain
public import Perennial.Golang.Theory.Chan

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace context

open Iris Iris.BI Iris.ProofMode _root_.Perennial.context

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]

/-- **The channel `ch` that `Done()` returned** (persistent): the context's, or nil, for a context that is never done
(`context.Background()`). -/
def doneOrNil (s : ContextDesc (IProp GF)) (ch : GoChan) : IProp GF :=
  iprop(⌜ch = chan.nil⌝ ∨ ∃ γch : ChanNames, isContextDone s ch γch)

instance doneOrNil_persistent (s : ContextDesc (IProp GF)) (ch : GoChan) :
    Persistent (doneOrNil (GF := GF) s ch) := by
  unfold doneOrNil; infer_instance

/-- **A context the client's watch takes** (persistent; see the file header). -/
abbrev watchCtx (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) : IProp GF :=
  iprop(
  "#HDone" ∷
    □ (∀ Φ : val → IProp GF, True -∗
      ▷ (∀ ch : GoChan, doneOrNil s ch -∗ Φ #ch) -∗
      WP (App (Val #(methods c.ty go!"Done" c.v)) (Val #())) {{ Φ }}) ∗
  "#HErr" ∷
    (∀ cl : Broadcast, □ (∀ Φ : val → IProp GF,
      (match cl with
       | .Done => ContextClosed s.Done_gn
       | _ => iprop(True)) -∗
      ▷ (∀ err : GoInterface,
          (match cl with
           | .Done => iprop(⌜err ≠ interface.nil⌝)
           | _ => if err = interface.nil then iprop(True)
                  else iprop(□ s.PDone ∗ ContextClosed s.Done_gn)) -∗
          (if err = interface.nil then iprop(True) else isCtxErr err) -∗
          Φ #err) -∗
      WP (App (Val #(methods c.ty go!"Err" c.v)) (Val #())) {{ Φ }})) ∗
  "#HOut" ∷ metadata.outgoingCtxOkC c ∗
  "#HCC" ∷
    □ (∀ Φ : val → IProp GF, True -∗
      ▷ (∀ v : GoInterface, isCancelCtxAny v -∗ Φ #v) -∗
      WP (App (Val #(methods c.ty go!"Value" c.v)) (Val #cancelCtxKeyAny)) {{ Φ }}))

instance watchCtx_persistent (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    Persistent (watchCtx (GF := GF) c s) := by
  unfold watchCtx; infer_instance

/-- **Every model context with grpc's outgoing metadata is one the watch takes**: `isContext`'s
`Done()` and `Err()` triples. -/
theorem watchCtx_of_isContext (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    isContext (GF := GF) c s ∗ metadata.outgoingCtxOkC c ⊢ watchCtx c s := by
  iintro ⟨#H, #Ho⟩
  iunfold isContext at H
  iunfold isContextDef at H
  iNamed H
  unfold watchCtx
  isplitr
  · imodintro
    iintro %Φ - HΦ
    iapply HDone
    · itrivial
    inext
    iintro %ch %γch #Hd
    iapply HΦ
    unfold doneOrNil
    iright; iexists γch; iexact Hd
  isplitr
  · iexact HErr
  isplitr
  · iexact Ho
  · iexact HValue

/-- `watchCtx`'s outgoing-metadata clause. -/
theorem watchCtx_outgoingC (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    watchCtx (GF := GF) c s ⊢ metadata.outgoingCtxOkC c := by
  iintro #H
  unfold watchCtx
  iNamed H
  iexact HOut

/-- `watchCtx`'s outgoing metadata, some `om` (errdesc stage 1, 2026-11-20). -/
theorem watchCtx_outMD (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    watchCtx (GF := GF) c s ⊢ ∃ om, metadata.outMD c om := by
  iintro #H
  ihave #Ho := watchCtx_outgoingC c s $$ H
  iunfold metadata.outgoingCtxOkC at Ho
  iexact Ho

/-- `watchCtx`'s `Value(&cancelCtxKey)` clause (`isContext`'s `"#HValue"`). -/
theorem watchCtx_cancelCtxKey (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    watchCtx (GF := GF) c s ⊢
      □ (∀ Φ : val → IProp GF, True -∗
        ▷ (∀ v : GoInterface, isCancelCtxAny v -∗ Φ #v) -∗
        WP (App (Val #(methods c.ty go!"Value" c.v)) (Val #cancelCtxKeyAny)) {{ Φ }}) := by
  iintro #H
  unfold watchCtx
  iNamed H
  iexact HCC

end defs

end context
end EtcdGrove
end Perennial
