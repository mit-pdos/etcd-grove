/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/Lease__refreshKeepLater.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.time.Time__AddMono
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__refreshKeepLater
public import Perennial.Spec.time.Time__After
public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__getRemainingTTL
public import Spec.go_etcd_io.etcd.server.v3.lease.ttlDuration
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
variable [time_sem : _root_.Perennial.time.Assumptions]

/-- `(*Time).After` (goose's pointer wrapper: load `*p`, call the value method), from Perennial's exact
spec of the value method, as Perennial's `Time.wp_ptr_Before_of`. -/
theorem refreshKeepLater.wp_ptr_After
    (hAfter : _root_.Perennial.time.Time.After.spec (GF := GF) (hG := hG))
    (p : Loc) (t u : _root_.Perennial.time.Time) (dq : DFrac) :
    {{ (p ↦{dq} t : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType _root_.Perennial.time.Time.ty @!! go!"After")) (Val #u))
    {{ (b : Bool), RET #b; ⌜b = _root_.Perennial.time.Time.after t u⌝ ∗ p ↦{dq} t }} := by
  wp_start as Hp
  wp_auto
  wp_apply hAfter
  iapply HΦ
  iframe Hp
  ipureintro; rfl

theorem lease.Lease.refreshKeepLater.wp_proof
    (hGRT : lease.Lease.getRemainingTTL.spec (GF := GF) (hG := hG))
    (hTD : lease.ttlDuration.spec (GF := GF) (hG := hG))
    (hNow : time.Now.atomicSpec (GF := GF) (hG := hG))
    (hAdd : time.Time.Add.monoSpec (GF := GF) (hG := hG))
    (hAfter : _root_.Perennial.time.Time.After.spec (GF := GF) (hG := hG)) :
    lease.Lease.refreshKeepLater.spec (GF := GF) (hG := hG) := by
  intro l r t dq1 dq2 e Q
  wp_start as ⟨Hr, Ht, He, #Hmu, HAU⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_apply wp_with_defer as %defer defer
  wp_apply hGRT $$ [$Hr $Ht] as ⟨Hr, Ht⟩
  (try wp_auto)
  -- (lease-fix10) the remaining TTL in nanoseconds, saturated
  wp_apply hTD as %td %Htd
  subst Htd
  (try wp_auto)
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  -- the clock read: the caller's update, and the reading noted
  imod machineClockLb_min with #Hmin
  wp_apply (hNow clockMinReading
      (fun τ' mono => iprop(Q τ' mono ∗ Clock.bootReading (mono, τ') ∗ realTimeLb τ')))
      $$ [$Htime $Hmin HAU] as %now ⟨%mono, %s, %τ', ⟨HQ, #Hb, #Hτ⟩, #Hlb, -, #Hs, %Hmono, -⟩
  · iapply Clock.readAU_reading
    iexact HAU
  (try wp_auto)
  wp_apply hAdd as %ne %Hadd
  replace Hadd := Hadd.1
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold leaseExpiry at HR
  icases HR with ⟨%e2, He2⟩
  icases ptsto_halves_combine _ _ _ $$ [$He $He2] with ⟨%Heq, He⟩
  (try wp_auto)
  wp_apply (refreshKeepLater.wp_ptr_After hAfter) $$ [$newExpiry] as %b ⟨%hb, newExpiry⟩
  (try wp_auto)
  try subst hb
  try subst Heq
  cases hlt : _root_.Perennial.time.Time.after ne e
  · (try wp_auto)
    icases ptsto_halves_split _ _ $$ He with ⟨He, He2⟩
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk He2]
    · iframe #
      inext
      iunfold leaseExpiry
      iexists _
      iexact He2
    iapply HΦ
    iframe Hr Ht
    iexists ne, ⟨mono, τ', s⟩
    isplitl [He]
    · rw [if_neg (by simp [hlt])]; iexact He
    isplitr
    · iapply leaseAnchor_some_intro
      iframe Hlb Hτ Hs Hb
    iframe HQ
    ipureintro
    intro h
    obtain ⟨h1, h2, -⟩ := Hadd h
    rw [h2, Hmono h1]

  · (try wp_auto)
    icases ptsto_halves_split _ _ $$ He with ⟨He, He2⟩
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk He2]
    · iframe #
      inext
      iunfold leaseExpiry
      iexists _
      iexact He2
    iapply HΦ
    iframe Hr Ht
    iexists ne, ⟨mono, τ', s⟩
    isplitl [He]
    · rw [if_pos hlt]; iexact He
    isplitr
    · iapply leaseAnchor_some_intro
      iframe Hlb Hτ Hs Hb
    iframe HQ
    ipureintro
    intro h
    obtain ⟨h1, h2, -⟩ := Hadd h
    rw [h2, Hmono h1]
end proof

end EtcdGrove
end Perennial
