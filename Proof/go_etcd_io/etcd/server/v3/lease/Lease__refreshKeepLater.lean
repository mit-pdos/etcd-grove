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
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeTie
public import Proof.go_etcd_io.etcd.server.v3.lease.RefreshArith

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

/-- The caller's read update at the least bound serves a read at any bound (`refresh`'s `readAU_from_min`). -/
theorem refreshKeepLater.readAU_from_min (r : w64) (Q : Nat → w64 → IProp GF) :
    Clock.readAU (GF := GF) (hG := hG) clockMinReading Q ⊢ Clock.readAU r Q := by
  unfold Clock.readAU
  iintro HAU %sec %nsec %mono %τ' %prev %hist %Hr
  iapply HAU
  ipureintro
  exact clockMinReading_le mono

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
  -- `startNano`, from a reading `mono0` of this boot: the read below is at least it (#90 r33, as `refresh`'s)
  ihave ⟨%s0, %mono0, #Hs0, #Hlb0, %Hs0eq⟩ := _root_.Perennial.time.isPkgInit_startNano $$ Htime
  have hs0 : 0 ≤ sint.Z s0 := _root_.Perennial.time.nanoOf_pred_nonneg Hs0eq
  -- the clock read: the caller's update, and the reading noted
  wp_apply (hNow mono0
      (fun τ' mono => iprop(Q τ' mono ∗ Clock.bootReading (mono, τ') ∗ realTimeLb τ')))
      $$ [$Htime $Hlb0 HAU] as %now ⟨%mono, %s, %τ', ⟨HQ, #Hb, #Hτ⟩, #Hlb, %Hrm, #Hs, %Hmono, %sec, %Hwin, %Hws, %HSn⟩
  · iapply Clock.readAU_reading
    iapply refreshKeepLater.readAU_from_min
    iexact HAU
  icombine Hs Hs0 gives %Hss
  subst Hss
  (try wp_auto)
  wp_apply hAdd as %ne %Hadd
  obtain ⟨Hadd, Hkeep, Hpos, Hstrip⟩ := Hadd
  ihave #Han : leaseAnchor (GF := GF) (some ⟨mono, τ', s⟩) $$ []
  · iapply leaseAnchor_some_intro
    iframe Hlb Hτ Hs Hb
  ihave %HS3 := leaseAnchor_mono_lt ⟨mono, τ', s⟩ $$ Han
  -- (#90 r33) `refresh`'s S3 posts at `extend = 0`, over the new reading's time `ne`
  have hTDr : minI64 ≤ ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t)) ∧
      ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t)) ≤ maxI64 := by
    simp only [ttlDurationZ, clampI64, maxI64, minI64]; omega
  have P1 : ClockStepSat Clock.ReadingCond → ne.hasMono = true →
      sint.Z ne.ext' + sint.Z s = sint.Z mono + ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t)) ∧
        ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t)) < maxI64 := by
    intro hS h
    obtain ⟨h1, -, h3⟩ := Hadd h
    obtain ⟨hp, hm⟩ := HS3 hS
    exact refresh_nowrap hTDr h3 (Hmono h1) hs0 (startNano_lt_reading Hs0eq Hrm hp) hm
  have P2 : ClockStepSat Clock.ReadingCond → 0 ≤ sint.Z (if 0 < sint.Z r then r else t) →
      sint.Z (if 0 < sint.Z r then r else t) ≤ 946080000 → ne.hasMono = true := by
    intro hS ht0 ht
    obtain ⟨hwin, hwl, hp, hm⟩ := HSn hS
    have hm0 : mono ≠ W64 0 := by
      intro h0; rw [h0] at hp; exact absurd hp (by decide)
    have hnm : now.hasMono = true := Hwin hm0 hwin
    have hsm := startNano_lt_reading Hs0eq Hrm hp
    have hext : sint.Z now.ext' = sint.Z mono - sint.Z s := by
      rw [Hmono hnm]; word
    have hws := Hws hnm
    have hw0 : -2682288000 ≤ sint.Z sec := hwin.1
    simp only [Clock.wallLimitSec] at hwl
    obtain ⟨hk0, hk1, hk2, hk3⟩ := inclass_keeps_mono (wsec := uint.Z now.wallSec)
      (ext := sint.Z now.ext') (D := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp only [promoteDMax]; omega) ht0 ht
    have hT : ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t)) =
        sint.Z (if 0 < sint.Z r then r else t) * 1000000000 := by
      simp only [ttlDurationZ, clampI64, maxI64, minI64]; omega
    apply Hkeep hnm
    all_goals
      (try rw [sint_W64_ttlDurationZ])
      omega
  have P3 : ClockStepSat Clock.ReadingCond → 0 ≤ sint.Z (if 0 < sint.Z r then r else t) →
      xv ne ≠ xv (zero_val _root_.Perennial.time.Time) := by
    intro hS ht0
    obtain ⟨hwin, -, hp, -⟩ := HSn hS
    have hm0 : mono ≠ W64 0 := by
      intro h0; rw [h0] at hp; exact absurd hp (by decide)
    have hnm : now.hasMono = true := Hwin hm0 hwin
    have hdn : 0 ≤ ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t)) := by
      simp only [ttlDurationZ, clampI64, maxI64, minI64]; omega
    intro hF
    have hw : ne.wall' = W64 0 := congrArg Prod.fst hF
    have hx : ne.ext' = W64 0 := congrArg Prod.snd hF
    cases hc : ne.hasMono
    · have := Hpos hnm (by rw [sint_W64_ttlDurationZ]; exact hdn) hc
      rw [hx] at this; exact absurd this (by decide)
    · simp only [_root_.Perennial.time.Time.hasMono, hw] at hc
      exact absurd hc (by decide)
  have P4 : ClockStepSat Clock.ReadingCond → 0 ≤ sint.Z (if 0 < sint.Z r then r else t) → ne.hasMono = false →
      sint.Z mono - sint.Z s + ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t)) < 2 ^ 63 →
      59453308800 + 2 ^ 33 ≤ sint.Z ne.ext' := by
    intro hS ht0 hnm' hsum
    obtain ⟨hwin, -, hp, hm⟩ := HSn hS
    have hm0 : mono ≠ W64 0 := by
      intro h0; rw [h0] at hp; exact absurd hp (by decide)
    have hnm : now.hasMono = true := Hwin hm0 hwin
    have hsm := startNano_lt_reading Hs0eq Hrm hp
    have hext : sint.Z now.ext' = sint.Z mono - sint.Z s := by
      rw [Hmono hnm]; word
    have hdn : 0 ≤ ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t)) := by
      simp only [ttlDurationZ, clampI64, maxI64, minI64]; omega
    apply Hstrip hnm _ hnm'
    all_goals
      (try rw [sint_W64_ttlDurationZ])
      omega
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
    iframe Han HQ
    isplitr
    · ipureintro
      intro h
      obtain ⟨h1, h2, -⟩ := Hadd h
      rw [h2, Hmono h1]
    isplitr
    · ipureintro; exact P1
    isplitr
    · ipureintro; exact P2
    isplitr
    · ipureintro; exact P3
    ipureintro; exact P4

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
    iframe Han HQ
    isplitr
    · ipureintro
      intro h
      obtain ⟨h1, h2, -⟩ := Hadd h
      rw [h2, Hmono h1]
    isplitr
    · ipureintro; exact P1
    isplitr
    · ipureintro; exact P2
    isplitr
    · ipureintro; exact P3
    ipureintro; exact P4
end proof

end EtcdGrove
end Perennial
