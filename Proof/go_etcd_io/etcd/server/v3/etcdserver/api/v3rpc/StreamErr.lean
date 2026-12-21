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
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak
public import Proof.errors.NewVar
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqErr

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

section noLeader
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ctx_sem : _root_.Perennial.context.Assumptions]

/-- **etcd's no-leader error is one `togRPCError` takes** (`v3rpc.srvErrIs`, its right disjunct): its value
is a `*status.Error` pointer grpc's `status` accepts (`rpctypesInit`, ledger 2026-12-21 "stream context (4)"),
so it matches no context error (`v3rpc.ctxNoMatch_of_statusPtr`), is a key of the error map
(`errKeyOk_ptr`) and its `Error()` returns (`statusErrOk`'s stable message). -/
theorem v3rpc.srvErrIs_of_noLeader :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      □ ∀ err : GoInterface, noLeaderErr err -∗ v3rpc.srvErrIs err := by
  iintro ⟨#Hpr, #Hpc⟩
  ihave Hri : (go_etcd_io.etcd.cache.v3.rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpr
  icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%e, #He, #Hs, %Ht⟩, -⟩
  iintro !> %err #Hn
  iunfold noLeaderErr at Hn
  icases Hn with ⟨%e', #He', %Heq⟩
  icombine He He' gives %h
  subst Heq
  rw [← h]
  ihave #HN : (v3rpc.ctxNoMatch (GoInterface.ok e) : IProp GF) $$ []
  · iapply v3rpc.ctxNoMatch_of_statusPtr e Ht.1
    isplitr
    · iexact Hpc
    · iexact Hs
  iunfold v3rpc.srvErrIs
  isplitr
  · ipureintro; exact nofun
  isplitr
  · iright; iexact HN
  isplitr
  · ipureintro; exact errKeyOk_ptr e Ht.2
  iexists e
  isplitr
  · ipureintro; rfl
  ihave ⟨%m, #HM⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_msg _ $$ Hs
  iapply errMsgOk_triple
  iapply errMsgOk_of e m
  iapply HM
  ipureintro; rfl

/-- **`fmt` formats etcd's no-leader error by its `Error()`** (`fmtErrorOk`): its value is one grpc's `status`
accepts (`rpctypesInit`), whose type has `Error() string` and no `Format` and whose `Error()` stably returns
its message (`statusErrOk`). What a stream handler's context needs to be a request context
(`mvcc.reqCtx_of_srvCtxWeak`: `rangeKeys`' `fmt.Errorf("...%w", ctx.Err())`). -/
theorem v3rpc.noLeader_fmtErrorOk :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes ⊢
      □ ∀ err : GoInterface, noLeaderErr err -∗ fmtErrorOk err := by
  iintro #Hpr
  ihave Hri : (go_etcd_io.etcd.cache.v3.rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpr
  icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%e, #He, #Hs, -⟩, -⟩
  iintro !> %err #Hn
  iunfold noLeaderErr at Hn
  icases Hn with ⟨%e', #He', %Heq⟩
  icombine He He' gives %h
  subst Heq
  rw [← h]
  iunfold go_etcd_io.etcd.cache.v3.statusErrOk at Hs
  icases Hs $$ %e %rfl with ⟨⟨%m, #HM⟩, -, -, %Hms, -⟩
  unfold fmtErrorOk
  isplitr
  · ipureintro; exact Hms
  rw [_root_.Perennial.fmt.stringMethodSpec_unfold]
  iintro !> %Φ HΦ
  iunfold go_etcd_io.etcd.cache.v3.errorMsgIs at HM
  iapply HM
  inext
  iapply HΦ

end noLeader

section wrap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `%w` wrap of an error that matches nothing at `target` matches nothing there** (`errors.noMatchTree`,
with no node facts): the wrap's node (Go's `*fmt.wrapError`: no `Is`, `Unwrap` gives the wrapped error) added
to the wrapped error's tree, given that the wrap is not the target and the typing `P` survives the new node. -/
theorem v3rpc.noMatchTree_wrap (P : (GoInterface → Prop) → Prop) (ii : GoInterfaceOk)
    (mid t : GoInterface) (pre : GoString) (hne : GoInterface.ok ii ≠ t)
    (hP : ∀ S, P S → P (fun e => e = GoInterface.ok ii ∨ S e)) :
    EtcdGrove.fmt.wrapErrIs (GF := GF) ii mid pre ⊢
      errors.noMatchTree (GF := GF) P (fun _ => iprop(True)) mid t -∗
      errors.noMatchTree (GF := GF) P (fun _ => iprop(True)) (GoInterface.ok ii) t := by
  iintro #Hw #Hn
  iunfold errors.noMatchTree at Hn
  icases Hn with ⟨%S, %M, #Ht, %HS, -⟩
  iunfold EtcdGrove.fmt.wrapErrIs at Hw
  icases Hw with ⟨%Hm, -, #HU⟩
  obtain ⟨-, hUn, -, hIs, -⟩ := Hm
  iunfold errors.noMatchTree
  iexists (fun e => e = GoInterface.ok ii ∨ S e), (fun j => j ≠ ii ∧ M j)
  isplitl
  · iintro !> %j %hj
    by_cases hji : j = ii
    · subst hji
      unfold _root_.Perennial.errors.errorWalkNode
      simp only [hIs, hUn, ↓reduceIte]
      isplitl
      · ipureintro; intro h; cases h
      · iintro !> %Φ - HΦ
        iapply HU
        inext
        iapply HΦ
        ipureintro
        refine ⟨Or.inr HS.1, ?_⟩
        intro e he
        rw [List.mem_singleton] at he
        subst he
        exact Or.inr HS.1
    · have hjS : S (GoInterface.ok j) := by
        rcases hj with h | h
        · cases h; exact absurd rfl hji
        · exact h
      ihave Hn := Ht $$ %j %hjS
      iapply errorWalkNode_mono S _ _ _ _ _ t j (fun e h => Or.inr h)
        (fun b h hb => ⟨hji, h hb⟩) (fun cs h e he => Or.inr (h e he)) $$ Hn
  isplitl
  · ipureintro
    refine ⟨Or.inl rfl, hP S HS.2.1, fun j hj => ?_⟩
    rcases hj with h | h
    · cases h; exact ⟨hne, fun h' => h'.1 rfl⟩
    · exact ⟨(HS.2.2 j h).1, fun h' => (HS.2.2 j h).2 h'.2⟩
  · iintro !> %j -; itrivial

/-- **A leaf error without `Is` that is not the target matches nothing there** (`errors.noMatchTree`, with
no node facts): its one-error tree (`errorIsTree_leaf`). -/
theorem v3rpc.noMatchTree_leaf (P : (GoInterface → Prop) → Prop) (ii : GoInterfaceOk) (t : GoInterface)
    (hne : GoInterface.ok ii ≠ t) (hleaf : _root_.Perennial.errors.isLeafError ii)
    (hIs : methodSet ii.ty !! go!"Is" ≠ some (go.Signature [go.error] false [go.bool]))
    (hP : P (· = GoInterface.ok ii)) [_root_.Perennial.errors.Assumptions] :
    ⊢ errors.noMatchTree (GF := GF) P (fun _ => iprop(True)) (GoInterface.ok ii) t := by
  iunfold errors.noMatchTree
  iexists (· = GoInterface.ok ii), (fun _ => False)
  isplitl
  · iapply _root_.Perennial.errors.errorIsTree_leaf ii _ t hleaf hIs
  isplitl
  · ipureintro
    refine ⟨rfl, hP, fun j hj => ?_⟩
    cases hj
    exact ⟨hne, id⟩
  · iintro !> %j -; itrivial

variable [ctx_sem : _root_.Perennial.context.Assumptions] [err_sem : _root_.Perennial.errors.Assumptions]

omit ctx_sem err_sem in
/-- A pointer type is not `context.deadlineExceededError`'s (a named struct type). -/
theorem v3rpc.ptr_ne_de (T : go.GoType) :
    go.GoType.PointerType T ≠ _root_.Perennial.context.deadlineExceededError.ty := by
  unfold _root_.Perennial.context.deadlineExceededError.ty
  nofun

/-- **A `%w` wrap of an error matching no context error matches none** (`v3rpc.ctxNoMatch`): Go's wrap
(`fmt.wrapErrIs`) has an `Unwrap` method, which `context.Canceled`'s `*errors.errorString` has not
(`ErrorStringLeaf`), and is a pointer, which `context.DeadlineExceeded`'s `deadlineExceededError{}` is not. -/
theorem v3rpc.ctxNoMatch_wrap (ii : GoInterfaceOk) (mid : GoInterface) (pre : GoString) :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢ EtcdGrove.fmt.wrapErrIs (GF := GF) ii mid pre -∗
      v3rpc.ctxNoMatch mid -∗ v3rpc.ctxNoMatch (GoInterface.ok ii) := by
  iintro #Hpc #Hw #Hn
  ihave Hctx : (_root_.Perennial.context.isInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpc
  icases Hctx with ⟨-, -, -, -, -, ⟨%x, #Hcx, -⟩, #Hde, -⟩
  ihave #Hw' := Hw
  iunfold EtcdGrove.fmt.wrapErrIs at Hw'
  icases Hw' with ⟨%Hm, -⟩
  obtain ⟨hptr, hUn, -⟩ := Hm
  iunfold v3rpc.ctxNoMatch at Hn
  icases Hn with ⟨#HnC, #HnD⟩
  iunfold v3rpc.ctxNoMatch
  isplitl
  · iintro !> %c #Hc
    icombine Hcx Hc gives %hc
    subst hc
    ihave #Hm := HnC $$ %_ Hcx
    iapply v3rpc.noMatchTree_wrap _ ii mid _ pre _ _ $$ Hw Hm
    · intro h
      injection h with h
      subst h
      exact (ErrorStringLeaf.leaf (#x)).2.1 hUn
    · intro S hS j tj hj ht hty
      rcases hj with h | h
      · cases h
        obtain ⟨T, l, -, hl⟩ := hptr
        exact ⟨l, hl⟩
      · exact hS j tj h ht hty
  · iintro !> %d #Hd
    icombine Hde Hd gives %hd
    subst hd
    ihave #Hm := HnD $$ %_ Hde
    iapply v3rpc.noMatchTree_wrap _ ii mid _ pre _ _ $$ Hw Hm
    · intro h
      injection h with h
      obtain ⟨T, l, hT, -⟩ := hptr
      exact v3rpc.ptr_ne_de T (hT.symm.trans (congrArg GoInterfaceOk.ty h))
    · intro S hS j hj
      rcases hj with h | h
      · cases h; exact deTypedErr_ptr ii hptr
      · exact hS j h

/-- **The model's `Errorf` error matches no context error, given its message does not start like
`context.Canceled`'s** (`v3rpc.ctxNoMatch`): a fresh `*errors.errorString` (`fmt.modelErrIs`), a leaf without
`Is` (`ErrorStringLeaf`), not `Canceled`'s value (their cells hold `pre ++ s` and `"context canceled"`) and of
no `deadlineExceededError` type. -/
theorem v3rpc.ctxNoMatch_model (ii : GoInterfaceOk) (pre : GoString)
    (hpre : ∀ s : GoString, pre ++ s ≠ go!"context canceled") :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢ EtcdGrove.fmt.modelErrIs (GF := GF) ii pre -∗
      v3rpc.ctxNoMatch (GoInterface.ok ii) := by
  iintro #Hpc #Hm
  ihave Hctx : (_root_.Perennial.context.isInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpc
  icases Hctx with ⟨-, -, -, -, -, ⟨%x, #Hcx, #HxCell⟩, #Hde, -⟩
  iunfold EtcdGrove.fmt.modelErrIs at Hm
  icases Hm with ⟨%y, %Hy, %s, #Hcell, -⟩
  subst Hy
  obtain ⟨hp, hleaf, hIs⟩ := errorString_leaf y
  iunfold v3rpc.ctxNoMatch
  isplitl
  · iintro !> %c #Hc
    icombine Hcx Hc gives %hc
    subst hc
    by_cases hyx : y = x
    · subst hyx
      iunfold errStrCell at Hcell
      icombine Hcell HxCell gives %h
      exfalso
      first | exact hpre s h | exact hpre s h.symm
    · iapply v3rpc.noMatchTree_leaf _ _ _ _ hleaf hIs
      · exact _root_.Perennial.errors.treeTyped_pointer _ _ hp
      · intro h
        injection h with h
        exact hyx (go.intoVal_inj (congrArg GoInterfaceOk.v h))
  · iintro !> %d #Hd
    icombine Hde Hd gives %hd
    subst hd
    iapply v3rpc.noMatchTree_leaf _ _ _ _ hleaf hIs
    · intro j hj
      cases hj
      exact deTypedErr_ptr _ hp
    · intro h
      injection h with h
      exact v3rpc.ptr_ne_de _ (congrArg GoInterfaceOk.ty h)

/-- **A chain of `%w` wraps over an error matching no context error matches none** (`fmt.wrapChain`, each
level Go's wrap, `v3rpc.ctxNoMatch_wrap`, or the model's error, `v3rpc.ctxNoMatch_model`, whose prefix must not
start `"context canceled"`: `rangeKeys`' `"rangeKeys: context cancelled: "` does not). -/
theorem v3rpc.ctxNoMatch_wrapChain (pres : List GoString)
    (hpres : ∀ pre ∈ pres, ∀ s : GoString, pre ++ s ≠ go!"context canceled") (err c : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢ EtcdGrove.fmt.wrapChain (GF := GF) pres err c -∗
      v3rpc.ctxNoMatch c -∗ v3rpc.ctxNoMatch err := by
  induction pres generalizing err with
  | nil =>
    rw [EtcdGrove.fmt.wrapChain_nil]
    iintro - %h #Hc
    subst h
    iexact Hc
  | cons pre ps ih =>
    rw [EtcdGrove.fmt.wrapChain_cons]
    iintro #Hpc ⟨%ii, %Hii, #Hb⟩ #Hc
    subst Hii
    icases Hb with (#Hm | ⟨%mid, #Hw, #Hch⟩)
    · iapply v3rpc.ctxNoMatch_model ii pre (hpres pre (List.mem_cons_self ..)) $$ Hpc Hm
    · ihave #Hmid := ih (fun p hp => hpres p (List.mem_cons_of_mem _ hp)) mid $$ Hpc Hch Hc
      iapply v3rpc.ctxNoMatch_wrap ii mid pre $$ Hpc Hw Hmid

end wrap


section reqErr
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ctx_sem : _root_.Perennial.context.Assumptions] [err_sem : _root_.Perennial.errors.Assumptions]

/-- **etcd's no-leader error matches no context error** (`v3rpc.ctxNoMatch`): its value is a `*status.Error`
pointer grpc's `status` accepts (`rpctypesInit`), `v3rpc.ctxNoMatch_of_statusPtr`. -/
theorem v3rpc.ctxNoMatch_of_noLeader :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      □ ∀ err : GoInterface, noLeaderErr err -∗ v3rpc.ctxNoMatch err := by
  iintro ⟨#Hpr, #Hpc⟩
  ihave Hri : (go_etcd_io.etcd.cache.v3.rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpr
  icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%e, #He, #Hs, %Ht⟩, -⟩
  iintro !> %err #Hn
  iunfold noLeaderErr at Hn
  icases Hn with ⟨%e', #He', %Heq⟩
  icombine He He' gives %h
  subst Heq
  rw [← h]
  iapply v3rpc.ctxNoMatch_of_statusPtr e Ht.1
  isplitr
  · iexact Hpc
  · iexact Hs

/-- `rangeKeys`' prefix is no prefix of `context.Canceled`'s message (their first bytes differ). -/
theorem v3rpc.rangeKeysPre_ne_canceled :
    ∀ s : GoString, go!"rangeKeys: context cancelled: " ++ s ≠ go!"context canceled" := by
  intro s h
  have h1 := congrArg List.head? h
  simp only [List.cons_append, List.head?_cons] at h1
  revert h1; decide

/-- **At a stream handler's context, a non-nil error a request leaves the server with is one `togRPCError`
takes** (`reqErrIs mvcc.weakK` gives `v3rpc.srvErrIs`): an `applyErrIs` error (`srvErrIs_of_applyErrIs`), the
context's error as it is (a context error, `applyErrIs`; etcd's no-leader error, `srvErrIs_of_noLeader`), or
`rangeKeys`' `%w` of one: of a context error, `applyErrIs_ctxWrap`; of the no-leader error, the wrap matches no
context error (`ctxNoMatch_model` at `rangeKeys`' prefix, `ctxNoMatch_wrap`), is a pointer (`errKeyOk_ptr`) and
its `Error()` returns (`rangeKeysErr`'s message). The premises are the server's package facts
(`applyErrIs_of_isCtxErr`, `srvInit`'s `*errors.errorString` method set). -/
theorem v3rpc.srvErrIs_of_reqErrIs_weakK
    (hleaf : ∀ x : Loc, errLeaf ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗
      (□ ∀ c : GoInterface, context.isCtxErr c -∗ applyErrIs (GF := GF) c) ⊢
      □ ∀ err : GoInterface, ⌜err ≠ GoInterface.nil⌝ -∗ reqErrIs (mvcc.weakK (GF := GF)) err -∗
        v3rpc.srvErrIs err := by
  simp only [reqErrIs, mvcc.weakK_errIs, mvcc.rangeKeysErr]
  iintro ⟨#Hpr, #Hpc, #Hctx⟩
  ihave #HnlS := v3rpc.srvErrIs_of_noLeader $$ [$Hpr $Hpc]
  ihave #HnlM := v3rpc.ctxNoMatch_of_noLeader $$ [$Hpr $Hpc]
  iintro !> %err %Hne #H
  icases H with (#Ha | #He | ⟨-, ⟨%ii, %inner, %Hii, #Hw, #Hin⟩, %ii', %s, %Hii', #HE⟩)
  · iapply v3rpc.srvErrIs_of_applyErrIs err Hne $$ Ha
  · icases He with (#Hc | #Hn)
    · iapply v3rpc.srvErrIs_of_applyErrIs err Hne
      iapply Hctx $$ Hc
    · iapply HnlS $$ Hn
  subst Hii
  cases Hii'
  icases Hin with (#Hc | #Hn)
  · ihave #Hwe := mvcc.wrapErrOf_wrap context.isCtxErr ii inner _ $$ Hw Hc
    ihave #Hcf := (mvcc.wrapErrOf_ctxErrorf (GoInterface.ok ii)).1 $$ Hwe
    iunfold mvcc.ctxErrorf at Hcf
    ihave #Ha := applyErrIs_ctxWrap (GoInterface.ok ii) hleaf $$ Hcf Hctx
    iapply v3rpc.srvErrIs_of_applyErrIs _ Hne $$ Ha
  ihave #Hinn := HnlM $$ Hn
  ihave #HM : errMsgOk (GF := GF) ii $$ []
  · iunfold errMsgOk
    iexists _
    iexact HE
  iunfold v3rpc.srvErrIs
  isplitr
  · ipureintro; exact Hne
  iunfold EtcdGrove.fmt.errorfWrapIs at Hw
  icases Hw with (#Hm | #Hw)
  · ihave #HN := v3rpc.ctxNoMatch_model ii _ v3rpc.rangeKeysPre_ne_canceled $$ Hpc Hm
    iunfold EtcdGrove.fmt.modelErrIs at Hm
    icases Hm with ⟨%x, %Hx, -⟩
    isplitr
    · iright; iexact HN
    isplitr
    · ipureintro; subst Hx; exact errKeyOk_ptr _ ⟨_, x, rfl, rfl⟩
    iexists ii
    isplitr
    · ipureintro; rfl
    iapply errMsgOk_triple $$ HM
  · ihave #HN := v3rpc.ctxNoMatch_wrap ii inner _ $$ Hpc Hw Hinn
    iunfold EtcdGrove.fmt.wrapErrIs at Hw
    icases Hw with ⟨%Hm, -⟩
    isplitr
    · iright; iexact HN
    isplitr
    · ipureintro; exact errKeyOk_ptr ii Hm.1
    iexists ii
    isplitr
    · ipureintro; rfl
    iapply errMsgOk_triple $$ HM

end reqErr

end EtcdGrove
end Perennial
