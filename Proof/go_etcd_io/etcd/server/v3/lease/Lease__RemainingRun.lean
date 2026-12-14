/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/Lease__RemainingRun.lean` (#90 lease timing, D1 (a) P2): the proof of
`Lease.Remaining` (`Lease__Remaining.lean`), whose `nx = true` arm takes `lease.Remaining_pos` (the run bound, the
anchor of `remRunTie`) instead of the axiom `lease.leasesNoExpiryUntil.wp_proof`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__RemainingRun
public import Spec.time.Time__IsZero
public import Proof.go_etcd_io.etcd.server.v3.lease.InvLessor
public import Spec.time.UntilAtomic
public import GooseLang.Ext.Clock.ReadingDrift
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeTie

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

theorem lease.Lease.RemainingRun.wp_proof
    (hIZ : time.Time.IsZero.spec (GF := GF) (hG := hG))
    (hUntil : time.Until.atomicSpec (GF := GF) (hG := hG))
    (hPos : lease.Remaining_pos.spec (GF := GF) (hG := hG)) :
    lease.Lease.RemainingRun.spec (GF := GF) (hG := hG) := by
  intro start cap nx hnx γl l oe oa r T hT
  wp_start as ⟨#Hlo, Htt, %Hb, Hfrag, #Hanc, #Hr0, Hrt⟩
  iunfold isLeaseObj at Hlo
  icases Hlo with ⟨%Hnn, -, -, #HexG, -, #Hpe⟩
  icases Hpe $$ %Hb with ⟨%γe, %γd, #Hpe⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  -- `startNano` (`v + 1 = nanoOf mono` for a reading `mono`), hence non-negative (Perennial `61b3c582c`)
  ihave ⟨%s0, %mono0, #Hs0, #Hlbs, %Hs0eq⟩ := _root_.Perennial.time.isPkgInit_startNano $$ Htime
  have hs0 : 0 ≤ sint.Z s0 := _root_.Perennial.time.nanoOf_pred_nonneg Hs0eq
  iapply fupd_wp
  imod leaseExp_borrow γl γe γd (sync.ownRWMutex (lsF go!"expiryMu" l) (leaseExpiry l)) T hT
    $$ [$Hpe $Htt] with ⟨Hslot, Hloan⟩
  imodintro
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_apply (sync.RWMutex.wp_RLock (lsF go!"expiryMu" l) (leaseExpiry l)) $$ [$Hslot] as ⟨Hlk, HR⟩
  iunfold leaseExpiry at HR
  icases HR with ⟨%e, He⟩
  -- the caller's share of `l.expiry`, if lent, is at the value read
  icases expiryFrag_agree l oe _ e $$ [$Hfrag $He] with ⟨%Htie, Hfrag, He⟩
  wp_apply hIZ $$ [$He] as %b ⟨%Hbz, He⟩
  subst Hbz
  wp_if_destruct
  · -- the expiry unset: `MaxInt64`
    iapply wp_fupd
    wp_apply (sync.RWMutex.wp_RUnlock (lsF go!"expiryMu" l) (leaseExpiry l)) $$ [$Hlk He] as Hslot
    · inext; iunfold leaseExpiry; iexists e; iexact He
    imod Hloan $$ Hslot with Htt
    imodintro
    (try wp_auto)
    iapply HΦ
    iframe Htt Hfrag
    iexists e
    isplitr
    · ipureintro; exact Htie
    isplitr
    · iunfold remainingOf; ileft; ipureintro; decide
    have hw : e.wall' = W64 0 := by simp_all
    have hnm : e.hasMono = false := by simp [_root_.Perennial.time.Time.hasMono, hw]
    isplitr
    · iunfold remainingLb; iright; iexists s0; iframe Hs0; ipureintro
      intro _ hm
      rw [hnm] at hm; cases hm
    iunfold remainingAt; iright; iexists s0, r; iframe Hs0 Hr0
    isplitr
    · ipureintro; exact Int.le_refl _
    isplitr
    · ipureintro; intro _ hm; rw [hnm] at hm; cases hm
    isplitr
    · ipureintro; intro _ hm; rw [hnm] at hm; cases hm
    isplitr
    · ipureintro; intro _ _ _; decide
    ileft; ipureintro; exact hnm
  · -- the expiry set: the time until it, a clock read
    cases hNE : nx
    case true =>
      -- under the run bound: positive (`Remaining_pos`, at the anchor of `remRunTie`)
      obtain ⟨hS, hcap⟩ := hnx hNE
      iunfold remRunTie at Hrt
      icases Hrt with (%Hf | ⟨%dq0, %e0, %Hoe, Hrt⟩)
      · cases Hf
      have He0 : e = e0 := (Htie _ Hoe).symm
      subst He0
      icases Hrt with (%Hz | ⟨%b, %s, %t, %m, #Hxa, #Hsn, %Ht, %Hbm, %Htm⟩)
      · exact absurd Hz Hif
      wp_apply (hPos start hS l _ e b s t m (Ht hcap) Hbm Htm) $$ [$Htime $He $Hxa $Hsn] as %d ⟨He, %Hd⟩
      · ipureintro; exact Hif
      iapply wp_fupd
      wp_apply (sync.RWMutex.wp_RUnlock (lsF go!"expiryMu" l) (leaseExpiry l)) $$ [$Hlk He] as Hslot
      · inext; iunfold leaseExpiry; iexists e; iexact He
      imod Hloan $$ Hslot with Htt
      imodintro
      (try wp_auto)
      iapply HΦ
      iframe Htt Hfrag
      iexists e
      isplitr
      · ipureintro; exact Htie
      isplitr
      · iunfold remainingOf; ileft; ipureintro; exact Hd
      isplitr
      · iunfold remainingLb; ileft; ipureintro; first | exact hNE | rfl
      iunfold remainingAt; ileft; ipureintro; first | exact hNE | rfl
    case false =>
      -- otherwise: the read, within the drift bound of the anchor
      imod leaseAnchor_bound oa $$ Hanc with #Hlb0
      -- the larger of the anchor's bound and the caller's
      ihave ⟨%rm1, #Hlb1, %hmx1, %hmx2⟩ : ∃ rm : w64, machineClockLb rm ∗
          ⌜sint.Z (anchorBound oa) ≤ sint.Z rm⌝ ∗ ⌜sint.Z r ≤ sint.Z rm⌝ $$ []
      · by_cases hc : sint.Z (anchorBound oa) ≤ sint.Z r
        · iexists r; iframe Hr0; ipureintro; omega
        · iexists (anchorBound oa); iframe Hlb0; ipureintro; omega
      -- and `startNano`'s reading (`remainingAt`: the read is after it)
      ihave ⟨%rm, #Hlb, %hmx3, %hmx4⟩ : ∃ rm : w64, machineClockLb rm ∗
          ⌜sint.Z rm1 ≤ sint.Z rm⌝ ∗ ⌜sint.Z mono0 ≤ sint.Z rm⌝ $$ []
      · by_cases hc : sint.Z rm1 ≤ sint.Z mono0
        · iexists mono0; iframe Hlbs; ipureintro; omega
        · iexists rm1; iframe Hlb1; ipureintro; omega
      wp_apply (hUntil rm e
          (fun τ' mono => iprop(True ∗ Clock.bootReading (mono, τ') ∗ realTimeLb τ')))
          $$ [$Htime $Hlb] as %d ⟨%mono, %s, %τ', ⟨-, #Hb, #Hτ⟩, #Hlbm, %Hr, #Hs, %Hd, %Hdw⟩
      · iapply Clock.readAU_reading
        iapply Clock.readAU_true
      -- the read, within the drift bound of the anchor under the clock's restriction (S3's `ReadingCond`):
      -- both are readings of this boot in S2's history (`Clock.readingDrift`)
      ihave %Hp : ⌜ClockStepSat Clock.ReadingCond →
          ∀ a, oa = some a → Clock.clockPairOk (a.mono, a.τ) (mono, τ')⌝ $$ []
      · rcases oa with _ | a
        · ipureintro; intro _ a h; cases h
        · ihave #Ha := leaseAnchor_some_reading a $$ Hanc
          ihave %Hd := Clock.readingDrift (a.mono, a.τ) (mono, τ') $$ [Ha Hb]
          · isplitl [Ha]
            · iexact Ha
            · iexact Hb
          ipureintro; intro hS a' h; cases h; exact Hd hS
      -- the anchor's `startNano` is the one `Until` read
      ihave %Hsa : ⌜∀ a, oa = some a → s = a.s⌝ $$ []
      · rcases oa with _ | a
        · ipureintro; intro a h; cases h
        · icases leaseAnchor_some_elim a $$ Hanc with ⟨-, -, #Ha⟩
          icombine Hs Ha gives %Heq
          ipureintro; intro a' h; cases h; exact Heq
      ihave #Hlbd : remainingLb false e r d $$ []
      · iunfold remainingLb; iright; iexists s; iframe Hs
        icombine Hs Hs0 gives %Hss
        ipureintro
        intro hp hm
        subst Hss
        exact until_pos_lt (Hd hm) hp hs0 (by omega)
      ihave #Hat : remainingAt false e r d $$ []
      · iunfold remainingAt; iright; iexists s, mono; iframe Hs Hlbm
        icombine Hs Hs0 gives %Hss
        ihave #Han : leaseAnchor (GF := GF) (some ⟨mono, τ', s⟩) $$ []
        · iapply leaseAnchor_some_intro
          iframe Hlbm Hτ Hs Hb
        ihave %HS3 := leaseAnchor_mono_lt ⟨mono, τ', s⟩ $$ Han
        isplitr
        · ipureintro; omega
        isplitr
        · ipureintro; exact fun hS _ => HS3 (show ClockStepSat Clock.ReadingCond from hS _)
        isplitr
        · ipureintro
          intro hS hm
          subst Hss
          obtain ⟨hp, -⟩ := HS3 (show ClockStepSat Clock.ReadingCond from hS _)
          obtain ⟨hs, hlt⟩ := startNano_lt_nanoOf Hs0eq (show sint.Z mono0 ≤ sint.Z mono by omega)
          rw [Hd hm, until_exact hs hlt, Clock.nanoOf_pos hp]
        isplitr
        · ipureintro
          intro hS hm hw
          rcases hw with hw | hz
          · exact Hdw hm (show ClockStepSat Clock.ReadingCond from hS _) hw.1 hw.2
          · exfalso; simp [hz.1, hz.2] at Hif
        iright; iexists τ'; iframe Hτ Hb
      iapply wp_fupd
      wp_apply (sync.RWMutex.wp_RUnlock (lsF go!"expiryMu" l) (leaseExpiry l)) $$ [$Hlk He] as Hslot
      · inext; iunfold leaseExpiry; iexists e; iexact He
      imod Hloan $$ Hslot with Htt
      imodintro
      (try wp_auto)
      iapply HΦ
      iframe Htt Hfrag
      iexists e
      isplitr
      · ipureintro; exact Htie
      iframe Hlbd Hat
      iunfold remainingOf
      by_cases hpos : 0 < sint.Z d
      · ileft; ipureintro; exact hpos
      · iright
        isplitr
        · ipureintro; first | exact hNE | rfl
        iexists τ'
        iframe Hτ
        ipureintro
        intro hS
        exact realExpiry_le (fun a h => ⟨Hp (show ClockStepSat Clock.ReadingCond from hS _) a h, by subst h; simp only [anchorBound] at hmx1; omega,
          Hsa a h⟩) Hd (by omega)

end proof

#print axioms lease.Lease.RemainingRun.wp_proof

end EtcdGrove
end Perennial
