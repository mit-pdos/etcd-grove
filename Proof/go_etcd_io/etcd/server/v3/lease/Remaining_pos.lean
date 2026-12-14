/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/Remaining_pos.lean` (#90 lease timing, D1 (a) P2): `time.Until` as a
clock read (`time.Until.atomicSpec`), its reading `r` and the expiry's anchor `b` both readings of this boot, so
within the drift bound (`Clock.readingDrift`, S3's `ReadingCond` from `etcdLeaseRS start`); `start ≤ b.τ`
(`bootReading_startLb`), `r.τ < start + leaseRunSpan` (`bootReading_runBound`); `lease.remaining_pos_pair` (with
`extend = 0`, the anchor's `extend` folded into `b.mono + t·10⁹ ≤ m`) concludes; an expiry without a monotonic
reading, its wall past 2157 (`xWall`), by `Until`'s wall branch (`xWallT_of_xWall`). No axiom of this repository.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.Remaining_pos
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
variable [package_sem : time.Assumptions]

theorem lease.Remaining_pos.wp_proof
    (hUntil : time.Until.atomicSpec (GF := GF) (hG := hG)) :
    lease.Remaining_pos.spec (GF := GF) (hG := hG) := by
  intro start hS l dq e b s t m ht hbm hme
  have hL : ClockStepSat (etcdLeaseR start) := etcdLeaseRS_lease hS
  have hRC : ClockStepSat Clock.ReadingCond := etcdLeaseR_reading hL
  iintro %Φ ⟨#Htime, He, %Hnz, #Hxa, #Hs⟩ HΦ
  -- the anchor, a reading of this boot at the ambient clock semantics (`xAnchor_reading`, inlined: that lemma's
  -- section takes the lease package's `Assumptions`)
  ihave #Hba : Clock.bootReading (GF := GF) (hG := hG) b $$ [Hxa]
  · have hXl : HasExt clockExt := inferInstance
    iunfold xAnchor at Hxa
    icases Hxa with ⟨%S', %hok', %hX', H, -⟩
    have e' : S' = _ := hX'.sem_eq.symm.trans hXl.sem_eq
    subst e'
    iexact H
  ihave %Ha0 := bootReading_startLb start b $$ Hba
  -- `startNano` (`v + 1 = nanoOf mono0` for a reading `mono0`)
  ihave ⟨%s0, %mono0, #Hs0, #Hlbs, %Hs0eq⟩ := _root_.Perennial.time.isPkgInit_startNano $$ Htime
  wp_apply (hUntil mono0 e
      (fun τ' mono => iprop(True ∗ Clock.bootReading (mono, τ') ∗ realTimeLb τ')))
      $$ [$Htime $Hlbs] as %d ⟨%mono, %s', %τ', ⟨-, #Hb, #Hτ⟩, #Hlbm, %Hr, #Hs', %Hd, %Hdw⟩
  · iapply Clock.readAU_reading
    iapply Clock.readAU_true
  ihave %Hp := Clock.readingDrift b (mono, τ') $$ [Hba Hb]
  · isplitl [Hba]
    · iexact Hba
    · iexact Hb
  ihave %Hrb := bootReading_runBound start (mono, τ') $$ Hb
  icombine Hs Hs' gives %Hss
  icombine Hs0 Hs' gives %Hss0
  -- the reading's monotonic value is positive under S3 (as `leaseAnchor_mono_lt`, inlined: that lemma's section
  -- takes the lease package's `Assumptions`)
  ihave %HS3 : ⌜ClockStepSat Clock.ReadingCond → 0 < sint.Z mono ∧ sint.Z mono < 2 ^ 62⌝ $$ [Hb]
  · iunfold Clock.bootReading at Hb
    icases Hb with ⟨%l', -, %hl, %hc⟩
    ipureintro
    intro hS'
    cases hx : l'.getLast? with
    | none => rw [hx] at hl; cases hl
    | some x =>
      rw [hx] at hl
      have hkey : x.key = (mono, τ') := Option.some.inj hl
      obtain ⟨q, hq⟩ := clockChain_last (hc _ hS') hx
      have h := Clock.readingCond_mono hq
      have hm' : x.2.2.1 = mono := congrArg Prod.fst hkey
      rw [hm'] at h
      exact h
  iapply HΦ
  iframe He
  ipureintro
  subst Hss Hss0
  obtain ⟨hp, -⟩ := HS3 hRC
  rcases hme with ⟨hmono, hm⟩ | ⟨hnm, hw⟩
  rotate_left
  · -- no monotonic reading: `Until`'s wall branch, the wall past 2157 against S3's readings before 2125
    have hT := xWallT_of_xWall e hnm hw
    unfold xWallT at hT
    exact Hdw hnm hRC hT.1 hT.2
  obtain ⟨hs, hlt⟩ := startNano_lt_nanoOf Hs0eq (show sint.Z mono0 ≤ sint.Z mono by omega)
  have hpos := lease.remaining_pos_pair (extend := 0) (Hp hRC) (Ha0 hS) (Hrb hL) (Int.le_refl 0) ht
  have h9 : (10 : Int) ^ 9 = 1000000000 := by decide
  rw [h9] at hpos
  simp only at hpos
  subst ht hm
  rw [Hd hmono, until_exact hs hlt, Clock.nanoOf_pos hp]
  simp only [minI64]
  omega

end proof

#print axioms lease.Remaining_pos.wp_proof

end EtcdGrove
end Perennial
