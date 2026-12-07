/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__leaseRenewAsPrimary.lean` (lease timing S5
stage B, #90, 2026-12-06; the first slice, safety): the own claim's `Load`, the lessor's `Renew`
(`lessor.Renew.spec`, its errors `leaseRenewErr`), on `ErrLeaseNotFound` (`errors.Is` over the error's
tree, `applyErrIs_tree`) a fresh read and a second `Renew`, then the window's wait. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseRenewAsPrimary
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseFreshRead
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__waitLeaseAckWindow
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Renew
public import Spec.errors.Is
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOpsB

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option hygiene false in
/-- The tail after the (second) `Renew`: `if err != nil { return -1, err }`, then
`if err := s.waitLeaseAckWindow(ctx, claim); err != nil { return -1, lease.ErrNotPrimary }`,
`return ttl, nil` (`Hre : leaseRenewErr rerr`). -/
local macro "renew_tail" : tactic => `(tactic| (
  iunfold leaseRenewErr at Hre
  rcases rerr with rei | _
  · (try wp_auto)
    iapply HΦ
    iframe Hctx Hrrd Htok
    icases Hre with (%Hn | Hnp | Hnf)
    · cases Hn
    · iright; ileft; iexact Hnp
    · iright; iright; iexact Hnf
  (try wp_auto)
  wp_apply (hW s E γr et tm w ctx cd claim) $$ [Hctx] as %werr Hctx
  · iframe #; iframe Hctx
  rcases werr with wei | _
  · (try wp_auto)
    iapply HΦ
    iframe Hctx Hrrd Htok
    iright; ileft; iexists eNP; iframe HNP; ipureintro; rfl
  (try wp_auto)
  iapply HΦ
  iframe Hctx Hrrd Htok
  ileft; ipureintro; rfl))

set_option maxHeartbeats 1600000 in
theorem EtcdServer.leaseRenewAsPrimary.wp_proof
    (hF : EtcdServer.leaseFreshRead.spec (GF := GF) (hG := hG))
    (hW : EtcdServer.waitLeaseAckWindow.spec (GF := GF) (hG := hG))
    (hRen : lease.lessor.Renew.spec (GF := GF) (hG := hG))
    (hIs : errors.Is.spec (GF := GF) (hG := hG)) :
    EtcdServer.leaseRenewAsPrimary.spec (GF := GF) (hG := hG) := by
  intro s E γr γl et tm w ctx cd id
  wp_start as ⟨#Hr, #Het, #Htm, #Hlr, #HpoolB, Htok, Hctx, Hrrd⟩
  icases lease.lessorRdPoolB_elim γl $$ HpoolB with ⟨#Hpool, %Hbound⟩
  ihave ⟨#Hci, -⟩ := isServerReadM_leasePrimary E.authOn s E γr $$ Hr
  ihave #Hlp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave #Hep : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave ⟨⟨%eNP, #HNP, #HNPe, %HNPl⟩, ⟨%eNF, #HNF, #HNFe, %HNFl⟩⟩ := leaseErrsB $$ Hlp
  ihave #Hlr' := Hlr
  iunfold srvLessorRd at Hlr'
  icases Hlr' with ⟨%lp, #Hlf, #Hinv⟩
  (try wp_auto)
  -- `claim := s.leaseClaimMine.Load()`
  wp_apply (srvClaimMine_wp_load s E.γcl) $$ [] as %claim -
  · iframe #
  (try wp_auto)
  wp_if_destruct
  · -- `if claim == 0 { return -1, lease.ErrNotPrimary }`
    (try wp_auto)
    iapply HΦ
    iframe Hctx Hrrd Htok
    iright; ileft; iexists eNP; iframe HNP; ipureintro; rfl
  (try wp_auto)
  -- `ttl, err := s.lessor.Renew(id)`
  wp_apply (hRen lp γl id) $$ [Htok] as %ttl %rerr ⟨Htok, #Hre⟩
  · iframe #; iframe Htok; ipureintro; exact Hbound
  ihave #Hre' : leaseRenewErr (GF := GF) rerr $$ []
  · iunfold leaseRenewErr; iexact Hre
  iclear Hre
  ihave #Hre := Hre'
  iclear Hre'
  (try wp_auto)
  -- `if errorspkg.Is(err, lease.ErrLeaseNotFound)`
  ihave #Hrea := leaseRenewErr_applyErrIs rerr $$ Hlp Hre
  ihave #HT := applyErrIs_tree _ $$ Hrea
  ihave ⟨%S, %M, #Htree, %HS⟩ := HT $$ %(GoInterface.ok eNF)
  have hpt : ptrTarget (GoInterface.ok eNF) := fun tii h => by cases h; exact HNFl.1
  wp_apply hIs S M _ (GoInterface.ok eNF) hpt (HS.2 hpt) $$ [] as %b -
  · iframe #; ipureintro; exact HS.1
  (try wp_auto)
  cases b with
  | false =>
    (try wp_auto)
    renew_tail
  | true =>
    (try wp_auto)
    -- `if _, rerr := s.leaseFreshRead(ctx); rerr != nil { return -1, lease.ErrNotPrimary }`
    wp_apply (hF s E γr et tm w ctx cd) $$ [Hctx Hrrd] as %t0 %ferr ⟨Hctx, Hrrd, -⟩
    · iframe #; iframe Hctx Hrrd
    rcases ferr with fei | _
    · (try wp_auto)
      iapply HΦ
      iframe Hctx Hrrd Htok
      iright; ileft; iexists eNP; iframe HNP; ipureintro; rfl
    (try wp_auto)
    -- `ttl, err = s.lessor.Renew(id)`
    iclear Hre Hrea HT Htree
    wp_apply (hRen lp γl id) $$ [Htok] as %ttl2 %rerr ⟨Htok, #Hre⟩
    · iframe #; iframe Htok; ipureintro; exact Hbound
    ihave #Hre' : leaseRenewErr (GF := GF) rerr $$ []
    · iunfold leaseRenewErr; iexact Hre
    iclear Hre
    ihave #Hre := Hre'
    iclear Hre'
    (try wp_auto)
    renew_tail

end proof

end EtcdGrove
end Perennial
