/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/Lease__RemainingCond.lean` (#90 lease timing, D1 (a) P3a1): by the
disjunct of `noExpiryCond` that holds, `Remaining.spec` (`leasesNoExpiry`) or `RemainingRun.spec` (the run bound).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__RemainingCond

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease lease

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

theorem lease.Lease.RemainingCond.wp_proof
    (hRem : lease.Lease.Remaining.spec (GF := GF) (hG := hG))
    (hRun : lease.Lease.RemainingRun.spec (GF := GF) (hG := hG)) :
    lease.Lease.RemainingCond.spec (GF := GF) (hG := hG) := by
  intro start cap nx hnx γl l oe oa r T hT
  by_cases hL : leasesNoExpiry
  · iintro %Φ ⟨Hpkg, Hlo, Htt, %Htb, Hfrag, Hanc, Hr, -⟩ HΦ
    wp_apply (hRem nx (fun _ => hL) γl l oe oa r T hT) $$ [$Hpkg $Hlo $Htt $Hfrag $Hanc $Hr] as %d HQ
    · ipureintro; exact Htb
    iapply HΦ; iexact HQ
  · have hnx' : nx = true → ClockStepSat (etcdLeaseRS start) ∧ cap = true := fun h =>
      (hnx h).resolve_left hL
    iintro %Φ ⟨Hpkg, Hlo, Htt, %Htb, Hfrag, Hanc, Hr, Htie⟩ HΦ
    iunfold lease.remCondTie at Htie
    icases Htie with (%hL' | Htie)
    · exact absurd hL' hL
    wp_apply (hRun start cap nx hnx' γl l oe oa r T hT) $$ [$Hpkg $Hlo $Htt $Hfrag $Hanc $Hr $Htie] as %d HQ
    · ipureintro; exact Htb
    iapply HΦ; iexact HQ

end proof

end EtcdGrove
end Perennial
