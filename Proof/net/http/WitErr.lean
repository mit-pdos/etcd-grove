/-
**The witnesses of the net/http error laws** (etcd-grove#94 pinH H1v, 2026-12-16; consistency-only, `Interp.lean`):
`rafthttp.netErrNotRemoved_okP` and `leasehttp.transportErr_notLeaseNotFoundP`, each stated at the interpreted record
`httpPredsInterp` (`InterpAll.lean`). Under the shared reading an error net/http makes is of dynamic type
`context.deadlineExceededError` (`modelErr`, `InterpErr.lean`), a leaf without an `Is` method; the sentinels the laws
compare it with are `*errorString` pointers (the strengthened premises: their package initializers' values), so
`errors.Is` compares two errors of different dynamic types, which Go's `==` tells apart (go1.27.3
`errors/wrap.go:44-62`, `Is`/`is`: `err == target`, then `Is` and `Unwrap` methods, of which the leaf has none).
Untrusted; the witnesses use Perennial's `errors.wp_Is_leaf` (the translated `errors.Is`, proved over its body).
-/
module

public import Proof.net.http.InterpAll
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.NetErr
public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.RenewErr
public import Perennial.Proof.errors.Results

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode
open scoped http

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- An interpreted `netErr` is of `deadlineExceededError`'s type. -/
theorem http.netErrP_interp_ty (e : GoInterface) :
    http.netErrP (httpPredsInterp : http.HttpPreds GF) e ⊢
      ⌜∃ ii : GoInterfaceOk, e = GoInterface.ok ii ∧ ii.ty = _root_.Perennial.context.deadlineExceededError.ty⌝ := by
  unfold http.netErrP
  dsimp only
  unfold http.netErrRaw.interp
  iintro #H
  iapply http.modelErr_ty
  iexact H

/-- An interpreted `transportErr` is of `deadlineExceededError`'s type. -/
theorem http.transportErrP_interp_ty (ctx : GoInterfaceOk) (e : GoInterface) :
    http.transportErrP (httpPredsInterp : http.HttpPreds GF) ctx e ⊢
      ⌜∃ ii : GoInterfaceOk, e = GoInterface.ok ii ∧ ii.ty = _root_.Perennial.context.deadlineExceededError.ty⌝ := by
  unfold http.transportErrP
  dsimp only
  unfold http.transportErrRaw.interp
  iintro #H
  iapply http.modelErr_ty
  iexact H

omit [GooseSemantics] [GooseInterp] in
/-- An error of `deadlineExceededError`'s type is no `*errorString` sentinel. -/
theorem deErr_ne_errorString (ii : GoInterfaceOk) (x : Loc)
    (hty : ii.ty = _root_.Perennial.context.deadlineExceededError.ty) :
    GoInterface.ok ii ≠ interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x := by
  intro h
  simp only [interface.mkOk] at h
  injection h with h
  subst h
  simp only at hty
  exact http.deadlineExceededError_ty_ne_ptr _ hty.symm

omit [GooseSemantics] [GooseInterp] in
/-- A one-error tree of `deadlineExceededError`'s type is `TreeTyped` at an `*errorString` target (their types
differ). -/
theorem deErr_treeTyped (ii : GoInterfaceOk) (x : Loc)
    (hty : ii.ty = _root_.Perennial.context.deadlineExceededError.ty) :
    _root_.Perennial.errors.TreeTyped (· = GoInterface.ok ii)
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) := by
  intro ii' tii hS ht hty'
  cases hS
  simp only [interface.mkOk] at ht
  cases ht
  rw [hty] at hty'
  exact absurd hty' (http.deadlineExceededError_ty_ne_ptr _)

end lemmas

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`rafthttp.netErrNotRemoved_okP` under the shared reading**: `errors.Is` of the model error (a
`deadlineExceededError`, a leaf without `Is`) against `errMemberRemoved`'s `*errorString` is `err == target`, `false`
(Perennial's `errors.wp_Is_leaf`). -/
theorem rafthttp.netErrNotRemoved_okP_witness [_root_.Perennial.errors.Assumptions]
    [_root_.Perennial.context.Assumptions] :
    netErrNotRemoved_specP (httpPredsInterp : http.HttpPreds GF) := by
  intro e xR
  iintro %Φ !> ⟨#Hpkg, #HN, -⟩ HΦ
  ihave %Hty := http.netErrP_interp_ty e $$ HN
  obtain ⟨ii, rfl, hty⟩ := Hty
  have hl : _root_.Perennial.errors.isLeafError ii ∧
      methodSet ii.ty !! go!"Is" ≠ some (go.Signature [go.error] false [go.bool]) := by
    obtain ⟨t, v⟩ := ii
    simp only at hty
    subst hty
    exact deadlineExceededError_leaf v
  have hne := deErr_ne_errorString ii xR hty
  wp_apply (_root_.Perennial.errors.wp_Is_leaf ii
    (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xR) hl.1 hl.2
    (fun tii h => by simp only [interface.mkOk] at h; cases h; exact ⟨_, _, rfl, rfl⟩)
    (deErr_treeTyped ii xR hty)) $$ [$Hpkg]
  rw [decide_eq_false hne]
  iapply HΦ
  itrivial

/-- **`leasehttp.transportErr_notLeaseNotFoundP` under the shared reading**: the model error (a
`deadlineExceededError`) is a one-error tree, a leaf without `Is`, and `ErrLeaseNotFound`'s value is its
initializer's `*errorString` (`errVarCell`), of another type: `errors.noMatchTree` with `S` the error alone and
`M` empty. -/
theorem leasehttp.transportErr_notLeaseNotFoundP_witness [_root_.Perennial.context.Assumptions]
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (err : GoInterface) :
    EtcdGrove.errVarCell (GF := GF) go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound go!"lease not found" ∗
    v3rpc.ctxDoneErr ctx cd ∗ v3rpc.ctxCauseOk ctx ∗ http.transportErrP (httpPredsInterp : http.HttpPreds GF) ctx err ⊢
      leasehttp.notLeaseNotFound err := by
  iintro ⟨#Hc, -, -, HT⟩
  ihave %Hty := http.transportErrP_interp_ty ctx err $$ HT
  obtain ⟨ii, rfl, hty⟩ := Hty
  have hl : _root_.Perennial.errors.isLeafError ii ∧
      methodSet ii.ty !! go!"Is" ≠ some (go.Signature [go.error] false [go.bool]) := by
    obtain ⟨t, v⟩ := ii
    simp only at hty
    subst hty
    exact deadlineExceededError_leaf v
  unfold leasehttp.notLeaseNotFound
  iunfold EtcdGrove.errVarCell at Hc
  icases Hc with ⟨%x, #Hg, -⟩
  iintro !> %e #He
  icombine He Hg gives %Heq
  rw [Heq]
  unfold errors.noMatchTree
  iexists (· = GoInterface.ok ii), (fun _ => False)
  isplitr
  · iapply _root_.Perennial.errors.errorIsTree_leaf ii _ _ hl.1 hl.2
  isplitr
  · ipureintro
    refine ⟨rfl, deErr_treeTyped ii x hty, fun ii' h => ?_⟩
    cases h
    exact ⟨deErr_ne_errorString ii x hty, id⟩
  iintro !> %ii' -
  itrivial

end witnesses

end EtcdGrove
end Perennial

#print axioms Perennial.EtcdGrove.rafthttp.netErrNotRemoved_okP_witness
#print axioms Perennial.EtcdGrove.leasehttp.transportErr_notLeaseNotFoundP_witness
