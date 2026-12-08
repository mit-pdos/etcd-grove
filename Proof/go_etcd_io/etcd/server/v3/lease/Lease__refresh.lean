/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/Lease__refresh.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.time.Time__AddMono
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__refresh
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__getRemainingTTL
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
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  -- the clock read: the caller's update, and the reading noted
  imod machineClockLb_min with #Hmin
  wp_apply (hNow clockMinReading
      (fun τ' n mono => iprop(Q τ' n mono ∗ machineReadingAt n (mono, τ'))))
      $$ [$Htime $Hmin HAU] as %now ⟨%mono, %s, %τ', %n, ⟨HQ, #Hn⟩, #Hlb, -, #Hs, %Hmono⟩
  · iunfold Clock.readAU
    iintro %mono %τ' %n %Hr #Hn Hprev Ho
    iunfold Clock.readAU at HAU
    imod HAU $$ %mono %τ' %n %Hr Hn Hprev Ho with ⟨Ho, HQ⟩
    imodintro
    dsimp only
    iframe Ho HQ Hn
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
  iexists _, ⟨n, mono, τ', s⟩
  isplitl [He]
  · iexact He
  isplitr
  · iapply leaseAnchor_some_intro
    iframe Hn Hlb Hs
  iframe HQ
  ipureintro
  intro h
  obtain ⟨h1, h2⟩ := Hadd h
  rw [h2, Hmono h1]

end proof

end EtcdGrove
end Perennial
