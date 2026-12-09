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
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeTie
public import Proof.ReceiptTactics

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

/-- The caller's read update at the least bound serves a read at any bound. -/
theorem readAU_from_min (r : w64) (Q : Nat → w64 → IProp GF) :
    Clock.readAU (GF := GF) (hG := hG) clockMinReading Q ⊢ Clock.readAU r Q := by
  unfold Clock.readAU
  iintro HAU %sec %nsec %mono %τ' %prev %hist %Hr
  iapply HAU
  ipureintro
  exact clockMinReading_le mono

/-- `startNano` (`runtimeNano() − 1` of a reading `mono0`, `nanoOf`) is below a later positive reading. -/
theorem startNano_lt_reading {s mono0 mono : w64} (h : s + 1 = _root_.Perennial.time.nanoOf mono0)
    (hr : sint.Z mono0 ≤ sint.Z mono) (hp : 0 < sint.Z mono) : sint.Z s < sint.Z mono := by
  unfold _root_.Perennial.time.nanoOf at h
  split at h
  · have : s = W64 0 := by word
    subst this; word
  · word

theorem addDurationSatZ_range (a b : Int) : minI64 ≤ addDurationSatZ a b ∧ addDurationSatZ a b ≤ maxI64 := by
  unfold addDurationSatZ clampI64
  split <;> simp only [maxI64, minI64] <;> omega

theorem sint_W64_range {z : Int} (h : minI64 ≤ z ∧ z ≤ maxI64) : sint.Z (W64 z) = z := by
  simp only [sint.Z, W64, BitVec.toInt_ofInt]
  simp only [maxI64, minI64] at h
  rw [Int.bmod_eq_of_le] <;> omega

/-- **A kept monotonic reading is the reading plus the unsaturated sum** (#90 option (b)): `Add` kept it
without wrapping (`monoSpec`), from `Now()`'s `ext = mono − s`, with `0 ≤ s < mono < 2^62`. -/
theorem refresh_nowrap {e' now mono s : w64} {S : Int} (hS : minI64 ≤ S ∧ S ≤ maxI64)
    (h3 : sint.Z e' = sint.Z now + sint.Z (W64 S)) (hnow : now = mono - s)
    (hs0 : 0 ≤ sint.Z s) (hsm : sint.Z s < sint.Z mono) (hm : sint.Z mono < 2 ^ 62) :
    sint.Z e' + sint.Z s = sint.Z mono + S ∧ S < maxI64 := by
  rw [sint_W64_range hS] at h3
  have hsub : sint.Z (mono - s) = sint.Z mono - sint.Z s := by word
  subst hnow
  rw [hsub] at h3
  have hb : sint.Z e' ≤ 9223372036854775807 := by word
  simp only [maxI64] at *
  omega

theorem lease.Lease.refresh.wp_proof
    (hGRT : lease.Lease.getRemainingTTL.spec (GF := GF) (hG := hG))
    (hTD : lease.ttlDuration.spec (GF := GF) (hG := hG))
    (hADS : lease.addDurationSat.spec (GF := GF) (hG := hG))
    (hNow : time.Now.atomicSpec (GF := GF) (hG := hG))
    (hAdd : time.Time.Add.monoSpec (GF := GF) (hG := hG)) :
    lease.Lease.refresh.spec (GF := GF) (hG := hG) := by
  intro l d r t dq1 dq2 e r0 Q m
  wp_start as ⟨#Hm, Hr, Ht, He, #Hmu, #Hr0lb, HAU⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_apply +noauto wp_with_defer as %defer defer
  -- (#90 r24) a receipt at each counted instruction the proof walks through (20)
  wp_tick_alloc Hm l_ptr l
  wp_tick_alloc Hm extend_ptr extend
  wp_tick_load Hm extend
  wp_tick_load Hm l
  wp_tick Hm
  wp_apply +noauto hGRT $$ [$Hr $Ht] as ⟨Hr, Ht⟩
  -- (lease-fix10) the remaining TTL in nanoseconds, saturated and added to `extend`, saturated
  wp_tick Hm
  wp_apply +noauto hTD as %td %Htd
  subst Htd
  wp_tick Hm
  wp_apply +noauto hADS as %dd %Hdd
  subst Hdd
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  -- `startNano`, from a reading `mono0` of this boot: the read below is at least it
  ihave ⟨%s0, %mono0, #Hs0, #Hlb0, %Hs0eq⟩ := _root_.Perennial.time.isPkgInit_startNano $$ Htime
  have hs0 : 0 ≤ sint.Z s0 := _root_.Perennial.time.nanoOf_pred_nonneg Hs0eq
  -- (#90 r17) the larger of `startNano`'s reading and the caller's bound
  ihave ⟨%rm, #Hlbm0, %hrm0, %hrm1⟩ : ∃ rm : w64, machineClockLb rm ∗
      ⌜sint.Z mono0 ≤ sint.Z rm⌝ ∗ ⌜sint.Z r0 ≤ sint.Z rm⌝ $$ []
  · by_cases hc : sint.Z mono0 ≤ sint.Z r0
    · iexists r0; iframe Hr0lb; ipureintro; omega
    · iexists mono0; iframe Hlb0; ipureintro; omega
  -- the clock read: the caller's update, and the reading noted
  wp_tick Hm
  wp_apply +noauto (hNow rm
      (fun τ' mono => iprop(Q τ' mono ∗ Clock.bootReading (mono, τ') ∗ realTimeLb τ')))
      $$ [$Htime $Hlbm0 HAU] as %now ⟨%mono, %s, %τ', ⟨HQ, #Hb, #Hτ⟩, #Hlb, %Hrm, #Hs, %Hmono, %sec, %Hwin, %Hws, %HSn⟩
  · iapply Clock.readAU_reading
    iapply readAU_from_min
    iexact HAU
  icombine Hs Hs0 gives %Hss
  subst Hss
  have Hr0 : sint.Z mono0 ≤ sint.Z mono := Int.le_trans hrm0 Hrm
  wp_tick Hm
  wp_apply +noauto hAdd as %e' %Hadd
  obtain ⟨Hadd, Hkeep, Hpos, Hstrip⟩ := Hadd
  wp_tick Hm
  wp_alloc_auto
  wp_pures
  wp_store
  wp_tick_load Hm l
  wp_tick Hm
  wp_tick Hm
  wp_apply +noauto sync.RWMutex.wp_Lock_guard $$ [$Hmu] as ⟨Hlk, HR⟩
  wp_tick_load Hm l
  iunfold leaseExpiry at HR
  icases HR with ⟨%e2, He2⟩
  icases ptsto_halves_combine _ _ _ $$ [$He $He2] with ⟨%Heq, He⟩
  wp_tick Hm
  wp_tick Hm
  wp_tick_load Hm defer
  wp_to_instr
  rw [recv_eq_func_mk]
  wp_tick_store Hm defer
  wp_pures
  wp_load
  wp_tick_load Hm l
  wp_tick Hm
  wp_auto
  icases ptsto_halves_split _ _ $$ He with ⟨He, He2⟩
  wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk He2]
  · iframe #
    inext
    iunfold leaseExpiry
    iexists _
    iexact He2
  ihave #Han : leaseAnchor (GF := GF) (some ⟨mono, τ', s⟩) $$ []
  · iapply leaseAnchor_some_intro
    iframe Hlb Hτ Hs Hb
  ihave %HS3 := leaseAnchor_mono_lt ⟨mono, τ', s⟩ $$ Han
  iapply HΦ
  iframe Hr Ht
  isplitr
  · iexact Hm
  iexists _, ⟨mono, τ', s⟩
  isplitl [He]
  · iexact He
  iframe Han HQ
  isplitr
  · ipureintro; exact Int.le_trans hrm1 Hrm
  isplitr
  · ipureintro
    intro h
    obtain ⟨h1, h2, -⟩ := Hadd h
    rw [h2, Hmono h1, sint_W64_ttlDurationZ]
  isplitr
  · ipureintro
    intro hS h
    obtain ⟨h1, -, h3⟩ := Hadd h
    rw [sint_W64_ttlDurationZ] at h3
    obtain ⟨hp, hm⟩ := HS3 hS
    exact refresh_nowrap (addDurationSatZ_range _ _) h3 (Hmono h1) hs0
      (startNano_lt_reading Hs0eq Hr0 hp) hm
  -- (#90, 2026-12-09) an in-class refresh keeps the reading (`inclass_keeps_mono`)
  isplitr
  rotate_left
  isplitr
  -- (#90 r20) the new expiry is not `forever`
  · ipureintro
    intro hS hd0 ht0
    obtain ⟨hwin, -, hp, -⟩ := HSn hS
    have hm0 : mono ≠ W64 0 := by
      intro h0; rw [h0] at hp; exact absurd hp (by decide)
    have hnm : now.hasMono = true := Hwin hm0 hwin
    have hdd := sint_W64_range (addDurationSatZ_range (sint.Z d)
      (ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t))))
    have hdn : 0 ≤ addDurationSatZ (sint.Z d) (ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t))) := by
      generalize sint.Z (if 0 < sint.Z r then r else t) = T at ht0 ⊢
      unfold addDurationSatZ ttlDurationZ clampI64 maxI64 minI64
      split <;> omega
    intro hF
    have hw : e'.wall' = W64 0 := congrArg Prod.fst hF
    have hx : e'.ext' = W64 0 := congrArg Prod.snd hF
    cases hc : e'.hasMono
    · have := Hpos hnm (by (try rw [sint_W64_ttlDurationZ]); (try rw [hdd]); exact hdn) hc
      rw [hx] at this; exact absurd this (by decide)
    · simp only [_root_.Perennial.time.Time.hasMono, hw] at hc
      exact absurd hc (by decide)
  -- (#90 r23) a stripped expiry whose sum did not overflow: its wall past the window (`Add`'s `addSec` strip)
  · ipureintro
    intro hS hd0 ht0 hnm' hsum
    obtain ⟨hwin, -, hp, hm⟩ := HSn hS
    have hm0 : mono ≠ W64 0 := by
      intro h0; rw [h0] at hp; exact absurd hp (by decide)
    have hnm : now.hasMono = true := Hwin hm0 hwin
    have hsm := startNano_lt_reading Hs0eq Hr0 hp
    have hext : sint.Z now.ext' = sint.Z mono - sint.Z s := by
      rw [Hmono hnm]; word
    have hdd := sint_W64_range (addDurationSatZ_range (sint.Z d)
      (ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t))))
    have hdn : 0 ≤ addDurationSatZ (sint.Z d) (ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t))) := by
      generalize sint.Z (if 0 < sint.Z r then r else t) = T at ht0 ⊢
      unfold addDurationSatZ ttlDurationZ clampI64 maxI64 minI64
      split <;> omega
    apply Hstrip hnm _ hnm'
    all_goals
      (try rw [sint_W64_ttlDurationZ])
      (try rw [hdd])
      (try simp only at hsum)
      omega
  ipureintro
  intro hS hd0 hdD ht0 ht
  obtain ⟨hwin, hwl, hp, hm⟩ := HSn hS
  have hm0 : mono ≠ W64 0 := by
    intro h0; rw [h0] at hp; exact absurd hp (by decide)
  have hnm : now.hasMono = true := Hwin hm0 hwin
  have hsm := startNano_lt_reading Hs0eq Hr0 hp
  have hext : sint.Z now.ext' = sint.Z mono - sint.Z s := by
    rw [Hmono hnm]; word
  have hws := Hws hnm
  have hw0 : -2682288000 ≤ sint.Z sec := hwin.1
  simp only [Clock.wallLimitSec] at hwl
  obtain ⟨hk0, hk1, hk2, hk3⟩ := inclass_keeps_mono (wsec := uint.Z now.wallSec)
    (ext := sint.Z now.ext') (by omega) (by omega) (by omega) (by omega) hd0 hdD ht0 ht
  have hdd := sint_W64_range (addDurationSatZ_range (sint.Z d)
    (ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t))))
  apply Hkeep hnm
  all_goals
    (try rw [sint_W64_ttlDurationZ])
    (try rw [hdd])
    omega

end proof

end EtcdGrove
end Perennial
