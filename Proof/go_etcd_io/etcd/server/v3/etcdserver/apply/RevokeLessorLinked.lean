/- The installed MVCC backend and the lease cell at the current snapshot
supply the lessor clause used by the actual LeaseRevoke method. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.RevokeCall
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend__LeaseRevoke
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LessorRevokeCloseLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeReg
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyOptsLemmas

@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
noncomputable section

namespace Perennial.EtcdGrove.apply

open Iris Iris.BI Iris.ProofMode
open mvcc.api (MvccName mvccLeases)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
  [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

theorem revokeClauseClose_of_real [HasExt reflectExt] (secured : Bool)
    (E : AEnv GF) (d : mvcc.KBReal) (al ast lp cl : Loc) {u : w64 → Option (List GoString)}
    (htie : E.BkTie = srvBkTie d) (hlp : mvcc.leaseParams d.P)
    (hro : E.RO = srvRestOwnAtH secured E.authMode d.γB cl (srvObjsOn al ast lp cl d.be u)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      lease.lessorInv lp (mvccLeases E.γ) ∗ srvRevokeReg E d ⊢
    ⌜E.PrB = fun _ _ => iprop(True)⌝ ∨
      □ ∀ D, ⌜D = none ∨ E.PrB ≠ fun _ _ => iprop(True)⌝ -∗
      revokeClause ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty, #lp⟩
        E.γ E.Pk E.f E.BkTie E.RO (revokeClose E) D := by
  iintro ⟨#Hpkg, #Hinv, #Hreg⟩
  iunfold srvRevokeReg at Hreg
  icases Hreg with (Hplain | ⟨#Hstamp, #Hbe, %hP⟩)
  · ileft; iexact Hplain
  iright
  iintro !> %D -
  have closeEq : revokeClose E = (fun B => lease.revokeClose (E.PrB B)) := rfl
  rw [closeEq]
  iapply revokeClause_of_lessorInvAt (fun B => lease.revokeCellAt secured (E.PrB B)) _
    D (fun B => lease.lessor.wp_RevokeAt secured (E.PrB B) D)
  iframe Hinv
  isplitr
  · iPkgInit
  isplitr
  · iPkgInit
  iunfold revokeLens
  rw [htie, hro]
  iintro !> %B %rs HBT HRO
  iunfold srvBkTie at HBT
  icases HBT with %hB
  subst hB
  ihave #Hl := srvRestOwnAtH_lens_revoke (GF := GF) (U := u) secured B hlp E.authMode al ast lp cl
  icases Hl $$ %rs HRO with ⟨Hrb, -, Hle, Hcl⟩
  isplitr
  · iunfold srvBkTie; ipureintro; rfl
  isplitl [Hrb]
  · iunfold lease.revokeCellAt
    dsimp only
    iframe Hrb Hbe Hstamp
    isplitr
    · iPkgInit
    isplitr
    · iPkgInit
    ipureintro; exact ⟨hP, hlp⟩
  iframe Hle
  isplitr
  · ipureintro; exact hlp
  iintro %bk %hother %hpresent ⟨Hcell, Hle⟩
  iunfold lease.revokeCellAt at Hcell
  isimp only at Hcell
  icases Hcell with ⟨Hrb, -⟩
  iapply Hcl $$ %bk %hother %hpresent [$Hrb $Hle]

/-- The active backend call, with the ordinary options available to newHeader. -/
theorem revokeCall_backend [HasExt reflectExt] (E : AEnv GF) (Ch : KChan GF) (p : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      backendRevokeIs E Ch p ⊢
    revokeCall E Ch .backend (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend.ty) #p) := by
  iintro ⟨#Hpkg, #Hb⟩
  iunfold revokeCall
  iexists ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %r %rq %id %log %T %rs %Pre %Q %Post %info !> %Φ ⟨Htt, Hrp⟩ HΦ
  iapply (applierV3backend.LeaseRevoke.wp_proofClose
    (applierV3backend.newHeader.wp_proof mvcc.api.mvccApi_shapes_law)
    E Ch p r rq id log T rs Pre Q Post info) $$ [$Hpkg $Hb $Htt $Hrp] HΦ

/-- The options of the installed applier determine which lessor receives
the request. The original read-only field suffices in either window. -/
theorem backendRevokeIs_of_opts (E : AEnv GF) (Ch : KChan GF) (p : Loc)
    (opts : go_etcd_io.etcd.server.v3.etcdserver.apply.ApplierOptions)
    (li : GoInterfaceOk) (hl : opts.Lessor' = GoInterface.ok li) :
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend go!"options" p ↦□ opts ∗
      backendOptsOk E Ch opts ∗
      (⌜E.PrB = fun _ _ => iprop(True)⌝ ∨
        □ ∀ D, ⌜D = none ∨ E.PrB ≠ fun _ _ => iprop(True)⌝ -∗
          revokeClause li E.γ E.Pk E.f E.BkTie E.RO (revokeClose E) D) ⊢
    backendRevokeIs E Ch p := by
  iintro ⟨#Hopts, #Hok, (%h | #Hcl)⟩
  · iapply backendRevokeIs_plain E Ch p h
    iunfold backendIs
    iexists opts; iframe Hopts Hok
  · iunfold backendRevokeIs
    iexists opts; iframe Hopts Hok
    iexists li; iframe Hcl
    ipureintro; exact hl

end Perennial.EtcdGrove.apply

#print axioms Perennial.EtcdGrove.apply.revokeClauseClose_of_real
#print axioms Perennial.EtcdGrove.apply.revokeCall_backend
