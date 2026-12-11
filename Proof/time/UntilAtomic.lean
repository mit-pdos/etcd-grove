/-
The proof of `time.Until.atomicSpec` (`Spec/time/UntilAtomic.lean`; etcd-grove#90, S5,
`notes/lease-timing-s5.md` §12): S2's proof of `time.Until` (Perennial, `Proof/time/Until.lean`), the
caller's update passed to the one clock read of each path: `runtimeNano()` for a `t` with a monotonic
reading (the model has no `synctest` bubble: `runtimeIsBubbled()` is `false`), `Now()` otherwise.
Until the S2 swap (2026-12-06) the interim axiom `time.Until.interim_atomic_wp_proof`. Lean-first.
-/
module

public import Spec.time.UntilAtomic
public import Spec.time.NowAtomic
public import Spec.time.runtimeNanoAtomic
public import Perennial.Spec.time.runtimeIsBubbled
public import Perennial.Spec.time.subMono
public import Perennial.Spec.time.Time__Sub
public import Perennial.Proof.time.PtrMethods

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Clock

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- `(*Time).Sub` with `Sub`'s post (Perennial's `Time.wp_ptr_Sub_of` drops it). -/
theorem time.Until.wp_ptr_Sub_post (wp_Sub : _root_.Perennial.time.Time.Sub.spec (GF := GF) (hG := hG))
    (l : Loc) (t u : _root_.Perennial.time.Time) :
    {{ (l ↦ t : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType _root_.Perennial.time.Time.ty @!! go!"Sub")) (Val #u))
    {{ (d : w64), RET #d; l ↦ t ∗
        ⌜((t.hasMono && u.hasMono) = true → d = _root_.Perennial.time.subMonoOf t.ext' u.ext') ∧
          ((t.hasMono && u.hasMono) = false → sint.Z t.nsecOf < 1000000000 →
            sint.Z u.nsecOf < 1000000000 → d = _root_.Perennial.time.Time.subWallOf t u)⌝ }} := by
  wp_start as Hl
  wp_auto
  wp_apply wp_Sub as %d %Hd
  iapply HΦ
  iframe Hl
  ipureintro
  exact Hd

/-- (#90 r51) `Now()`'s seconds since year 1 under S3: below 2125's. -/
theorem time.Until.now_secOf_lt (now : _root_.Perennial.time.Time) (sec : w64)
    (hnm : now.hasMono = true) (hws : uint.Z now.wallSec = sint.Z sec + 2682288000)
    (hl : sint.Z sec < wallLimitSec) :
    sint.Z now.secOf < wallLimitSec + 62135596800 := by
  rw [_root_.Perennial.time.Time.secOf_of_hasMono_true hnm]
  have hw := _root_.Perennial.time.Time.wallSec_lt now
  have e : sint.Z (W64 59453308800 + now.wallSec) = 59453308800 + uint.Z now.wallSec := by
    have h0 : 0 ≤ uint.Z now.wallSec := by word
    word
  rw [e]
  omega

theorem time.Until.atomic_wp_proof
    (wp_runtimeIsBubbled : _root_.Perennial.time.runtimeIsBubbled.spec (GF := GF) (hG := hG))
    (wp_runtimeNano : time.runtimeNano.atomicSpec (GF := GF) (hG := hG))
    (wp_subMono : _root_.Perennial.time.subMono.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.atomicSpec (GF := GF) (hG := hG))
    (wp_Time_Sub : _root_.Perennial.time.Time.Sub.spec (GF := GF) (hG := hG)) :
    time.Until.atomicSpec (GF := GF) (hG := hG) := by
  intro r t Q
  wp_start as ⟨#Hclk, HAU⟩
  ihave #Hi := _root_.Perennial.time.isInit_access $$ Hpkg
  icases Hi with ⟨⟨%sn, #Hsn⟩, ⟨%loc, #Hloc⟩, -⟩
  wp_auto
  repeat' (first | wp_if_destruct |
    wp_apply wp_runtimeIsBubbled |
    wp_apply (wp_runtimeNano r Q) $$ [$Hclk $HAU] as %x ⟨%Hx, ⟨%mono, %τ', #Hlb, %Hmono, HQ⟩⟩ |
    wp_apply wp_subMono as %d %Hd |
    wp_apply (wp_Now r Q) $$ [$Hpkg $Hclk $HAU] as %now ⟨%mono, %s, %τ', HQ, #Hlb, %Hmono, #Hs, %-,
      %sec, %Hwin, %Hws, %HS, %Hns⟩ |
    wp_apply wp_Time_Sub as %d - |
    wp_apply time.Until.wp_ptr_Sub_post wp_Time_Sub $$ [$t] as %d ⟨t, %Hsub⟩)
  all_goals wp_end
  · iexists mono, s, τ'
    iframe HQ Hlb Hs
    ipureintro
    refine ⟨Hmono, fun h => ?_, fun htm hS htn hts => ?_⟩
    · exact absurd Hif (of_decide_eq_true h)
    · obtain ⟨hw, hl, hp, -⟩ := HS hS
      have hm0 : mono ≠ W64 0 := by
        intro h; rw [h] at hp; revert hp; first | word | decide | simp
      have hnm : now.hasMono = true := Hwin hm0 hw
      have hd := Hsub.2 (by simp [htm]) htn Hns
      rw [hd]
      apply _root_.Perennial.time.Time.subWallOf_pos
      apply _root_.Perennial.time.Time.wallDiff_pos_of_secOf Hns
      have := time.Until.now_secOf_lt now sec hnm (Hws hnm) hl
      omega
  · iexists mono, sn, τ'
    iframe HQ Hlb Hsn
    ipureintro
    exact ⟨Hmono.1, fun _ => by rw [← Hmono.2]; exact Hd, fun htm => by
      exfalso; first | exact (of_decide_eq_false htm) (by assumption) | simp_all⟩

end proof

end EtcdGrove
end Perennial
