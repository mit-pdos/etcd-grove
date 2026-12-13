/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/Lease__expired.lean` (S5 stage A, 2026-12-06): over
`Remaining.spec`, with the lessor's share of `l.expiry` lent to it (so the expiry it reads is the
lessor's `e`) and the lease's anchor. Until then the trust boundary `lease.Lease.expired.wp_proof`
(an axiom, prove-ps2-newlessor3, 2026-11-21); what is left of it is
`lease.leasesNoExpiryUntil.wp_proof` (`LeasesNoExpiryUntil.lean`), which `Remaining`'s proof takes.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__expired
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

theorem lease.Lease.expired.wp_proof
    (hRem : lease.Lease.RemainingCond.spec (GF := GF) (hG := hG)) :
    lease.Lease.expired.spec (GF := GF) (hG := hG) := by
  intro start cap nx hnx γl l id q e oa r T hT
  wp_start as ⟨#Hlo, Hml, Htt, %Hb, #Hr0, Htie⟩
  iunfold leaseMetaAt at Hml
  icases Hml with ⟨#HID, #Ht, #Hrc, Hr, ⟨He, #Hanc⟩, #Hg⟩
  wp_auto
  wp_apply (hRem start cap nx hnx γl l (some (DFrac.own q.half, e)) oa r T hT) $$ [$Hpkg $Hlo $Htt He $Hanc $Hr0 $Htie]
    as %d ⟨Htt, He, %e', %Htie, Hrem, #Hlbd, #Hat⟩
  · isplitr
    · ipureintro; exact Hb
    simp only [expiryFrag]; iexact He
  have he : e = e' := Htie _ rfl
  subst he
  simp only [expiryFrag]
  (try wp_auto)
  iapply HΦ
  iframe Htt
  isplitl [Hr He]
  · iunfold leaseMetaAt
    isplitr; · iexact HID
    isplitr; · iexact Ht
    isplitr; · iexact Hrc
    isplitl [Hr]; · iexact Hr
    isplitl [He]; · iframe He; iexact Hanc
    iexact Hg
  iunfold remainingOf at Hrem
  icases Hrem with (%Hpos | ⟨%hNE, %τn, #Hτ, %HE⟩)
  · isplitr
    · ipureintro; intro hb; simp at hb; omega
    · ileft; isplitr
      · ipureintro; simp; omega
      iapply remainingLb_pos Hpos $$ Hlbd
  · by_cases hpos : 0 < sint.Z d
    · isplitr
      · ipureintro; intro hb; simp at hb; omega
      · ileft; isplitr
        · ipureintro; simp; omega
        iapply remainingLb_pos hpos $$ Hlbd
    isplitr
    · ipureintro; intro _; exact hNE
    · iright; iexists τn
      isplitr
      · iexact Hτ
      isplitr
      · ipureintro; exact fun h => HE (xS3.intro h)
      -- (#90 r44) the reading: `remainingAt` at a result `≤ 0`
      iunfold remainingAt at Hat
      icases Hat with (%hN | ⟨%s, %mono, #Hs, #Hm, -, %H62, %Hd, %Hw, #Hrd⟩)
      · exact absurd hN (by rw [hNE]; decide)
      iexists s, mono
      isplitr
      · iexact Hs
      isplitr
      · iexact Hm
      isplitr
      · ipureintro
        intro hS hm
        have h1 := Hd hS hm
        have h2 := (H62 hS hm).2
        have h3 := Int.le_max_left (sint.Z e.ext' + sint.Z s - sint.Z mono) minI64
        exact ⟨by omega, h2⟩
      isplitr
      · ipureintro
        intro hS hm
        exact ⟨fun hw => by have := Hw hS hm (Or.inl hw); omega, fun hz => by have := Hw hS hm (Or.inr hz); omega⟩
      iexact Hrd

end proof

end EtcdGrove
end Perennial
