/-
**A stream context's errors, as `togRPCError` takes them** (#101 item 7, ledger 2026-12-21 "stream context
(2)"). Lean-first.

A stream handler's context (`srvCtxWeak`) may return, once done, `rpctypes.ErrGRPCNoLeader` (`noLeaderErr`, a
`*status.Error`), which the read path returns as it is or wrapped by `fmt.Errorf`'s `%w` (`rangeKeys`). Such an
error has no exact tree at every target (`applyErrIs`: a `*status.Error`'s `Is` panics at a typed-nil
`*status.Error` target), but matches no context error (`v3rpc.ctxNoMatch`), which is what `togRPCError` needs
(`srvErrIs`'s right disjunct). Here: a `*status.Error` that grpc's `status` accepts matches no context error
(`v3rpc.ctxNoMatch_of_statusPtr`), its node answering `Is` with `false` at any target that is no
`*status.Error` (`v3rpc.statusNode_noMatch`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvKV

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A leaf error grpc's `status` accepts is a one-error tree that matches nothing, at a target that
is no `*status.Error`**: its `Is` method, if it has one (then it is a `*status.Error`,
`grpcErrMethodsOk`), answers `false` there (the clause's `true` needs the target's message to be the
error's, at a target whose premise is vacuous; any other message `m'` gives `false`), and it unwraps to
nothing. -/
theorem v3rpc.statusNode_noMatch (e : GoInterfaceOk) (t : GoInterface)
    (ht : ∀ tii, t = GoInterface.ok tii →
      tii.ty ≠ go.GoType.PointerType google_golang_org.grpc.internal.status.Error.ty)
    (hleaf : _root_.Perennial.errors.isLeafError e) :
    go_etcd_io.etcd.cache.v3.grpcErrMethodsOk (GF := GF) e ⊢
      _root_.Perennial.errors.errorWalkNode (GF := GF) (· = GoInterface.ok e)
        (_root_.Perennial.errors.isRelOf (fun _ => False))
        (_root_.Perennial.errors.unwrapRelOf (· = GoInterface.ok e)) t e := by
  iintro Hm
  obtain ⟨-, hU1, hU2⟩ := hleaf
  unfold _root_.Perennial.errors.errorWalkNode
  simp only [hU1, hU2, ↓reduceIte]
  isplitl [Hm]
  · by_cases hIs : methodSet e.ty !! go!"Is" = some (go.Signature [go.error] false [go.bool])
    · simp only [hIs, ↓reduceIte]
      iunfold go_etcd_io.etcd.cache.v3.grpcErrMethodsOk at Hm
      icases Hm with ⟨-, HI⟩
      ihave ⟨-, -, %s, %c, %m, -, #HIs⟩ := HI $$ %hIs
      iintro !> %Φ - HΦ
      ihave HIs' := HIs $$ %t %(if m = go!"x" then go!"y" else go!"x") %Φ
      iapply HIs'
      · iintro %tii %h
        exfalso; exact ht tii h.1 h.2
      · inext
        iintro %b %hb
        iapply HΦ
        ipureintro
        intro hb'
        have hmm := hb hb'
        by_cases hx : m = go!"x"
        · rw [if_pos hx] at hmm; rw [hx] at hmm; exact absurd hmm (by decide)
        · rw [if_neg hx] at hmm; exact hx hmm
    · simp only [hIs, ↓reduceIte]
      ipureintro; intro h; cases h
  · ipureintro; intro _ h; cases h

variable [ctx_sem : _root_.Perennial.context.Assumptions]

/-- **A `*status.Error` grpc's `status` accepts matches no context error** (`v3rpc.ctxNoMatch`): its
one-error tree (`v3rpc.statusNode_noMatch`) at `context.Canceled`'s value (a `*errors.errorString`) and
at `context.DeadlineExceeded`'s (`deadlineExceededError{}`), neither of which it is (their types differ);
its value is a pointer, as `TreeTyped` asks (`stTypedErr`), and of no `deadlineExceededError` type. -/
theorem v3rpc.ctxNoMatch_of_statusPtr (e : GoInterfaceOk)
    (hty : e.ty = go.GoType.PointerType google_golang_org.grpc.internal.status.Error.ty) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      go_etcd_io.etcd.cache.v3.statusErrOk (GF := GF) (GoInterface.ok e) ⊢
      v3rpc.ctxNoMatch (GoInterface.ok e) := by
  iintro ⟨#Hpc, #Hs⟩
  ihave Hctx : (_root_.Perennial.context.isInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpc
  icases Hctx with ⟨-, -, -, -, -, ⟨%x, #Hcx, -⟩, #Hde, -⟩
  iunfold go_etcd_io.etcd.cache.v3.statusErrOk at Hs
  ihave ⟨-, %Hleaf, -, -, %Hst, -⟩ := Hs $$ %e %rfl
  have hne_es : go.GoType.PointerType google_golang_org.grpc.internal.status.Error.ty ≠
      go.GoType.PointerType _root_.Perennial.errors.errorString.ty := by
    unfold google_golang_org.grpc.internal.status.Error.ty _root_.Perennial.errors.errorString.ty
    simp
  have hne_de : go.GoType.PointerType google_golang_org.grpc.internal.status.Error.ty ≠
      _root_.Perennial.context.deadlineExceededError.ty := by
    unfold google_golang_org.grpc.internal.status.Error.ty
      _root_.Perennial.context.deadlineExceededError.ty
    simp
  have hne_de' : _root_.Perennial.context.deadlineExceededError.ty ≠
      go.GoType.PointerType google_golang_org.grpc.internal.status.Error.ty := fun h => hne_de h.symm
  have hne_es' : go.GoType.PointerType _root_.Perennial.errors.errorString.ty ≠
      go.GoType.PointerType google_golang_org.grpc.internal.status.Error.ty := fun h => hne_es h.symm
  iunfold v3rpc.ctxNoMatch
  isplitl
  · iintro !> %c #Hc
    icombine Hcx Hc gives %hc
    subst hc
    iunfold errors.noMatchTree
    iexists (· = GoInterface.ok e), (fun _ => False)
    isplitl
    · iintro !> %ii %hii
      cases hii
      ihave ⟨-, -, Hm, -⟩ := Hs $$ %e %rfl
      iapply v3rpc.statusNode_noMatch e _ _ Hleaf $$ Hm
      intro tii h
      cases h
      exact hne_es'
    isplitl
    · ipureintro
      refine ⟨rfl, ?_, ?_⟩
      · intro ii tii hii ht hty'
        cases hii
        exact Hst.2.2 _ hty
      · intro ii hii
        cases hii
        refine ⟨fun h => ?_, fun h => h⟩
        injection h with h
        exact hne_es (hty.symm.trans (congrArg GoInterfaceOk.ty h))
    · iintro !> %ii -; itrivial
  · iintro !> %d #Hd
    icombine Hde Hd gives %hd
    subst hd
    iunfold errors.noMatchTree
    iexists (· = GoInterface.ok e), (fun _ => False)
    isplitl
    · iintro !> %ii %hii
      cases hii
      ihave ⟨-, -, Hm, -⟩ := Hs $$ %e %rfl
      iapply v3rpc.statusNode_noMatch e _ _ Hleaf $$ Hm
      intro tii h
      cases h
      exact hne_de'
    isplitl
    · ipureintro
      refine ⟨rfl, ?_, ?_⟩
      · intro ii hii
        cases hii
        intro h
        exact absurd (hty.symm.trans h) hne_de
      · intro ii hii
        cases hii
        refine ⟨fun h => ?_, fun h => h⟩
        injection h with h
        exact hne_de (hty.symm.trans (congrArg GoInterfaceOk.ty h))
    · iintro !> %ii -; itrivial

end laws

end EtcdGrove
end Perennial
