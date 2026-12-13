/-
**`leasehttp`'s own `*errors.errorString`s are not `lease.ErrLeaseNotFound`** (moved down out of
`TimeToLiveHTTP.lean`, statement unchanged, #90 R2, 2026-12-12: `RenewHTTP`'s proof uses it too, and a proof module
imports no other proof module). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.RenewErr
public import Proof.errors.NewVarCell
public import Proof.errors.NewVar
public import GeneratedProof.go_etcd_io.etcd.server.v3.lease
public import GeneratedProof.go_etcd_io.etcd.server.v3.lease.leasehttp

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasehttp.Assumptions]

/-- **An `*errors.errorString` of a message other than `"lease not found"` is not
`lease.ErrLeaseNotFound`**, as `errors.Is` sees it: a leaf with no `Is` method, apart from
`ErrLeaseNotFound`'s error (their message cells differ). -/
theorem leasehttp.errStr_notLeaseNotFound (x : Loc) (msg : GoString)
    (hm : msg ≠ go!"lease not found") :
    EtcdGrove.errVarCell (GF := GF) go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound
        go!"lease not found" ⊢
      errStrCell x msg -∗
      leasehttp.notLeaseNotFound
        (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) := by
  iintro #Hc #Hx
  unfold leasehttp.notLeaseNotFound
  iintro !> %e #He
  iunfold EtcdGrove.errVarCell at Hc
  icases Hc with ⟨%y, #Hy, #Hyc⟩
  icombine He Hy gives %heq
  ihave %hne := errStrCell_ne x y msg _ hm $$ Hx Hyc
  have hl := EtcdGrove.errorString_leaf x
  unfold errors.noMatchTree
  iexists (· = interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x),
    (fun _ => False)
  isplitr
  · iapply _root_.Perennial.errors.errorIsTree_leaf _ _ _ hl.2.1 hl.2.2
  isplitr
  · ipureintro
    refine ⟨rfl, _root_.Perennial.errors.treeTyped_pointer _ _ hl.1, ?_⟩
    intro ii hii
    refine ⟨?_, id⟩
    rw [hii, heq]
    intro h
    injection h with h
    injection h with _ hv
    exact hne (go.intoVal_inj (V := Loc) hv)
  · iintro !> %ii %_
    itrivial

end lemmas

end EtcdGrove
end Perennial
