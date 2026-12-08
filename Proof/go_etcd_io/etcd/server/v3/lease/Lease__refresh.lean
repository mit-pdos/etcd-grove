/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/Lease__refresh.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.time.Time__AddMono
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__refresh
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__getRemainingTTL
public import Spec.go_etcd_io.etcd.server.v3.lease.ttlDuration
public import Spec.go_etcd_io.etcd.server.v3.lease.addDurationSat
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorLemmas
public import Spec.time.NowAtomic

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

theorem lease.Lease.refresh.wp_proof
    (hGRT : lease.Lease.getRemainingTTL.spec (GF := GF) (hG := hG))
    (hTD : lease.ttlDuration.spec (GF := GF) (hG := hG))
    (hADS : lease.addDurationSat.spec (GF := GF) (hG := hG))
    (hNow : time.Now.atomicSpec (GF := GF) (hG := hG))
    (hAdd : time.Time.Add.monoSpec (GF := GF) (hG := hG)) :
    lease.Lease.refresh.spec (GF := GF) (hG := hG) := by
  intro l d r t dq1 dq2 e Q
  wp_start as ⟨Hr, Ht, He, #Hmu, HAU⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_apply wp_with_defer as %defer defer
  wp_apply hGRT $$ [$Hr $Ht] as ⟨Hr, Ht⟩
  (try wp_auto)
  -- (lease-fix10) the remaining TTL in nanoseconds, saturated and added to `extend`, saturated
  wp_apply hTD as %td %Htd
  subst Htd
  (try wp_auto)
  wp_apply hADS as %dd %Hdd
  subst Hdd
  (try wp_auto)
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  -- the clock read: the caller's update, and the reading noted
  imod machineClockLb_min with #Hmin
  wp_apply (hNow clockMinReading
      (fun τ' mono => iprop(Q τ' mono ∗ Clock.bootReading (mono, τ') ∗ realTimeLb τ')))
      $$ [$Htime $Hmin HAU] as %now ⟨%mono, %s, %τ', ⟨HQ, #Hb, #Hτ⟩, #Hlb, -, #Hs, %Hmono⟩
  · iapply Clock.readAU_reading
    iexact HAU
  (try wp_auto)
  wp_apply hAdd as %e' %Hadd
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold leaseExpiry at HR
  icases HR with ⟨%e2, He2⟩
  icases ptsto_halves_combine _ _ _ $$ [$He $He2] with ⟨%Heq, He⟩
  wp_auto
  icases ptsto_halves_split _ _ $$ He with ⟨He, He2⟩
  wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk He2]
  · iframe #
    inext
    iunfold leaseExpiry
    iexists _
    iexact He2
  iapply HΦ
  iframe Hr Ht
  iexists _, ⟨mono, τ', s⟩
  isplitl [He]
  · iexact He
  isplitr
  · iapply leaseAnchor_some_intro
    iframe Hlb Hτ Hs Hb
  iframe HQ
  ipureintro
  intro h
  obtain ⟨h1, h2⟩ := Hadd h
  rw [h2, Hmono h1, sint_W64_ttlDurationZ]

end proof

end EtcdGrove
end Perennial
