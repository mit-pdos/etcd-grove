/-
`time.Time.Add` keeps a monotonic reading only as `t.ext + d` (etcd-grove#90, S5 stage B): proved over
Perennial's translation (`Time.Add`'s body, Perennial's specs of `nsec`, `addSec` and `stripMono`, whose
`addSec` sets no flag and `stripMono` clears it: `time.Time.hasMono_stripMonoOf`). The proof follows
Perennial's `time.Time.Add.wp_proof` (`Perennial/Proof/time/Time__Add.lean`, pin `8386854bd`), with the
other direction of the flag. An axiom until 2026-12-08 (the name kept: `Lease.refresh`'s links use it);
Perennial's own `time.Time.Add.spec` could state it (`notes/perennial-changes.md`, 2026-12-06).
-/
module

public import Spec.time.Time__AddMono
public import Perennial.Proof.time.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- A `Time` with a monotonic reading has its seconds since year 1 at `wallToInternal` plus the seconds field. -/
theorem time.Time.secOf_mono_pos (t : time.Time) (h : t.hasMono = true) :
    sint.Z t.secOf = 59453308800 + uint.Z t.wallSec ∧ 0 < sint.Z t.secOf := by
  have hs : t.secOf = W64 59453308800 + t.wallSec := by
    simp only [time.Time.secOf, h, ↓reduceIte, time.Time.wallSec]
  have hw := time.Time.wallSec_lt t
  rw [hs]
  constructor <;> word

theorem time.Time.stripMonoOf_ext_mono (t : time.Time) (h : t.hasMono = true) :
    (time.Time.stripMonoOf t).ext' = t.secOf := by
  simp only [time.Time.stripMonoOf, h, ↓reduceIte]

/-- A signed sum with a non-negative addend that grew did not wrap. -/
theorem time.sint_add_nowrap (a b : w64) (hb : 0 ≤ sint.Z b) (h : sint.Z a < sint.Z (a + b)) :
    sint.Z (a + b) = sint.Z a + sint.Z b := by
  word

/-- **`addSec`, with what a stripped reading leaves** (#90 r20; Perennial's `time.Time.addSec.spec` and its proof,
`Perennial/Proof/time/Time__addSec.lean`, with one more post): from a `Time` with a monotonic reading and `d ≥ 0`,
a result without one has positive seconds since year 1 (`stripMono`'s `t.sec()` plus `d`, saturated); (#90 r43) so
does a negative `d` above `-wallToInternal`. -/
theorem time.Time.addSec.wp_proofStrong (l : Loc) (tv : time.Time) (d : w64) :
    {{ (l ↦ tv : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType time.Time.ty @!! go!"addSec")) (Val #d))
    {{ (tv' : time.Time), RET #(); l ↦ tv' ∗
        ⌜tv'.hasMono = true → tv.hasMono = true ∧ tv'.ext' = tv.ext'⌝ ∗
        ⌜tv.hasMono = true → 0 ≤ uint.Z tv.wallSec + sint.Z d →
          uint.Z tv.wallSec + sint.Z d ≤ 2 ^ 33 - 1 → tv'.hasMono = true⌝ ∗
        ⌜tv.hasMono = true → -59453308800 < sint.Z d → tv'.hasMono = false → 0 < sint.Z tv'.ext'⌝ ∗
        ⌜tv.hasMono = true → 0 ≤ uint.Z tv.wallSec + sint.Z d → tv'.hasMono = false →
          59453308800 + 2 ^ 33 ≤ sint.Z tv'.ext'⌝ ∗
        ⌜tv'.nsecOf = tv.nsecOf⌝ }} := by
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · have Hnm := Hif
    have h0 : tv.hasMono = false := by simp only [time.Time.hasMono, Hnm]; decide
    wp_if_destruct <;> (try wp_if_destruct) <;>
      (iapply HΦ; isplitl [Hl]; iexact Hl; ipureintro
       refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, (by first | (rw [time.Time.nsecOf_setExt, time.Time.nsecOf_stripMonoOf]) | rw [time.Time.nsecOf_setExt])⟩
       · simp only [time.Time.hasMono] at h h0; rw [h0] at h; cases h
       · rw [h0] at h; cases h
       · rw [h0] at h; cases h
       · rw [h0] at h; cases h)
  · have Hm := Hif
    have h1 : tv.hasMono = true := by
      simp only [time.Time.hasMono, ne_eq, Hm, not_false_eq_true, decide_true]
    have hsp := time.Time.secOf_mono_pos tv h1
    have hse := time.Time.stripMonoOf_ext_mono tv h1
    wp_if_destruct
    · wp_if_destruct
      · iapply HΦ; isplitl [Hl]; iexact Hl; ipureintro
        refine ⟨fun _ => ⟨h1, rfl⟩, fun _ _ _ => ?_, fun _ _ hnm => ?_, fun _ _ hnm => ?_, (by unfold time.Time.nsecOf; rw [time.wall_addSec_nsec])⟩
        · exact time.Time.hasMono_or_flag' _ _ _
        · exact absurd (time.Time.hasMono_or_flag' _ _ _) (by rw [hnm]; decide)
        · exact absurd (time.Time.hasMono_or_flag' _ _ _) (by rw [hnm]; decide)
      · wp_apply time.Time.wp_stripMono $$ [$Hl] as Hl
        wp_if_destruct <;> (try wp_if_destruct) <;>
          (iapply HΦ; isplitl [Hl]; iexact Hl; ipureintro
           refine ⟨fun h => ?_, fun _ ha hb => ?_, fun _ hd _ => ?_, fun _ hd _ => ?_, (by first | (rw [time.Time.nsecOf_setExt, time.Time.nsecOf_stripMonoOf]) | rw [time.Time.nsecOf_setExt])⟩
           · have hs := time.Time.hasMono_stripMonoOf tv
             simp only [time.Time.hasMono] at h hs; rw [hs] at h; cases h
           · exfalso
             have e := time.Time.sint_wallSec_add tv d ha hb
             have : sint.Z (W64 8589934591 : w64) = 8589934591 := by decide
             have : sint.Z (W64 0 : w64) = 0 := by decide
             omega
           · simp only [hse] at *
             have h00 : sint.Z (W64 0 : w64) = 0 := by decide
             have hsp2 := hsp.2
             have hsp1 := hsp.1
             have hwl := time.Time.wallSec_lt tv
             have hws0 : 0 ≤ uint.Z tv.wallSec := by simp only [uint.Z]; omega
             by_cases hdp : 0 < sint.Z d
             · first
               | (have hiff := decide_eq_decide.mp Hif; rw [h00] at hiff; have := hiff.mpr hdp; omega)
               | decide
               | word
               | (exfalso; simp_all)
             · -- (#90 r43) `d ∈ (-wallToInternal, 0]`: `t.sec() + d` does not wrap and stays positive
               have hns : sint.Z (tv.secOf + d) = sint.Z tv.secOf + sint.Z d := by word
               first
               | (rw [hns]; omega)
               | decide
               | (exfalso; have hiff := decide_eq_decide.mp Hif; rw [h00, hns] at hiff; omega)
               | (exfalso; simp only [hns, h00, decide_eq_decide] at *; omega)
               | (exfalso; simp_all [hns]; omega)
               | (exfalso; simp_all)
               | word
           · simp only [hse] at *
             have h00 : sint.Z (W64 0 : w64) = 0 := by decide
             have h33 : sint.Z (W64 8589934591 : w64) = 8589934591 := by decide
             have hsp1 := hsp.1
             have hwl := time.Time.wallSec_lt tv
             have hws0 : 0 ≤ uint.Z tv.wallSec := by simp only [uint.Z]; omega
             have hF1 : 2 ^ 33 ≤ uint.Z tv.wallSec + sint.Z d := by
               by_cases hc : 2 ^ 33 ≤ uint.Z tv.wallSec + sint.Z d
               · exact hc
               · exfalso
                 have e := time.Time.sint_wallSec_add tv d (by omega) (by omega)
                 omega
             first
             | (have hiff := decide_eq_decide.mp Hif; rw [h00] at hiff
                have hdp : 0 < sint.Z d := by omega
                have := hiff.mpr hdp
                have hns := time.sint_add_nowrap tv.secOf d (by omega) this
                omega)
             | (have hmx : sint.Z (W64 9223372036854775807 : w64) = 9223372036854775807 := by decide
                omega)
             | decide
             | (exfalso; have hiff := decide_eq_decide.mp Hif; rw [h00] at hiff; omega)
             | word)
    · wp_apply time.Time.wp_stripMono $$ [$Hl] as Hl
      wp_if_destruct <;> (try wp_if_destruct) <;>
        (iapply HΦ; isplitl [Hl]; iexact Hl; ipureintro
         refine ⟨fun h => ?_, fun _ ha hb => ?_, fun _ hd _ => ?_, fun _ hd _ => ?_, (by first | (rw [time.Time.nsecOf_setExt, time.Time.nsecOf_stripMonoOf]) | rw [time.Time.nsecOf_setExt])⟩
         · have hs := time.Time.hasMono_stripMonoOf tv
           simp only [time.Time.hasMono] at h hs; rw [hs] at h; cases h
         · exfalso
           have e := time.Time.sint_wallSec_add tv d ha hb
           have : sint.Z (W64 0 : w64) = 0 := by decide
           omega
         · simp only [hse] at *
           have h00 : sint.Z (W64 0 : w64) = 0 := by decide
           have hsp2 := hsp.2
           have hsp1 := hsp.1
           have hwl := time.Time.wallSec_lt tv
           have hws0 : 0 ≤ uint.Z tv.wallSec := by simp only [uint.Z]; omega
           by_cases hdp : 0 < sint.Z d
           · first
             | (have hiff := decide_eq_decide.mp Hif; rw [h00] at hiff; have := hiff.mpr hdp; omega)
             | decide
             | word
             | (exfalso; simp_all)
           · -- (#90 r43) `d ∈ (-wallToInternal, 0]`: `t.sec() + d` does not wrap and stays positive
             have hns : sint.Z (tv.secOf + d) = sint.Z tv.secOf + sint.Z d := by word
             first
             | (rw [hns]; omega)
             | decide
             | (exfalso; have hiff := decide_eq_decide.mp Hif; rw [h00, hns] at hiff; omega)
             | (exfalso; simp only [hns, h00, decide_eq_decide] at *; omega)
             | (exfalso; simp_all [hns]; omega)
             | (exfalso; simp_all)
             | word
         · simp only [hse] at *
           have h00 : sint.Z (W64 0 : w64) = 0 := by decide
           have h33 : sint.Z (W64 8589934591 : w64) = 8589934591 := by decide
           have hsp1 := hsp.1
           have hwl := time.Time.wallSec_lt tv
           have hws0 : 0 ≤ uint.Z tv.wallSec := by simp only [uint.Z]; omega
           have hF1 : 2 ^ 33 ≤ uint.Z tv.wallSec + sint.Z d := by
             by_cases hc : 2 ^ 33 ≤ uint.Z tv.wallSec + sint.Z d
             · exact hc
             · exfalso
               have e := time.Time.sint_wallSec_add tv d (by omega) (by omega)
               omega
           first
           | (have hiff := decide_eq_decide.mp Hif; rw [h00] at hiff
              have hdp : 0 < sint.Z d := by omega
              have := hiff.mpr hdp
              have hns := time.sint_add_nowrap tv.secOf d (by omega) this
              omega)
           | (have hmx : sint.Z (W64 9223372036854775807 : w64) = 9223372036854775807 := by decide
              omega)
           | decide
           | (exfalso; have hiff := decide_eq_decide.mp Hif; rw [h00] at hiff; omega)
           | word)

/-- (#90 r57) **Go's `d / 1e9` (truncated) times `1e9` is above `d − 1e9`**: what bounds `addSec`'s argument below
for a negative `d` (`Add.monoSpec`'s strip post). -/
theorem time.sdiv_second_lb (d : w64) :
    sint.Z d < (BitVec.sdiv d (W64 1000000000)).toInt * 1000000000 + 1000000000 := by
  rw [BitVec.toInt_sdiv]
  have h1 : (W64 1000000000 : w64).toInt = 1000000000 := by decide
  rw [h1]
  have hb := BitVec.le_toInt d
  have hb2 := BitVec.toInt_lt (x := d)
  have e := Int.tmod_add_tdiv_mul d.toInt 1000000000
  have hr := Int.tmod_lt_of_pos d.toInt (b := 1000000000) (by decide)
  have hr2 := Int.lt_tmod_of_pos d.toInt (b := 1000000000) (by decide)
  simp only [sint.Z] at *
  have hq : -9223372037 ≤ d.toInt.tdiv 1000000000 ∧ d.toInt.tdiv 1000000000 ≤ 9223372037 := by omega
  rw [Int.bmod_eq_of_le] <;> omega

set_option maxHeartbeats 1600000 in
/-- `time.Time.Add.monoSpec`, proved (it was an interim axiom). -/
theorem time.Time.Add.wp_proofInterimMono : time.Time.Add.monoSpec (GF := GF) (hG := hG) := by
  intro t d
  wp_start
  wp_auto
  wp_apply time.Time.wp_nsec $$ [$t] as t
  have hns := time.Time.nsecOf_range t
  have hsr := time.srem_second_bound d
  have hsr0 : 0 ≤ sint.Z d → 0 ≤ sint.Z (BitVec.srem d (W64 1000000000)) := by
    intro h
    simp only [sint.Z] at h ⊢
    rw [BitVec.toInt_srem]
    exact Int.tmod_nonneg _ h
  wp_if_destruct
  · have hn : 0 ≤ sint.Z (t.nsecOf + W32 (sint.Z (BitVec.srem d (W64 1000000000))) - W32 1000000000) ∧ sint.Z (t.nsecOf + W32 (sint.Z (BitVec.srem d (W64 1000000000))) - W32 1000000000) < 2 ^ 30 := by word
    wp_apply time.Time.addSec.wp_proofStrong $$ [$t] as %tv' ⟨t, %Ha1, %Ha2, %Ha3, %Ha4, %Ha5⟩
    rw [time.Time.hasMono_setNsec t _ hn.1 hn.2] at Ha1 Ha2 Ha3 Ha4
    rw [time.Time.nsecOf_setNsec t _ hn.1 hn.2] at Ha5
    rw [time.Time.wallSec_setNsec t _ hn.1 hn.2] at Ha2 Ha4
    simp only at Ha1
    repeat' (first | wp_if_destruct | wp_apply time.Time.wp_stripMono $$ [$t] as t)
    all_goals
      iapply HΦ; ipureintro
      have hw := time.Time.wallSec_lt t
      refine ⟨fun h => ?_, fun hm hd0 hok hext => ?_, fun hm hnm => ?_, fun hm hd0 hnm hsum hlo => ?_,
        fun hn0 => by
          first
          | (rw [Ha5]; word)
          | (simp only [time.Time.nsecOf_stripMonoOf, time.Time.nsecOf_setExt, Ha5]; word)⟩
      · first
        | (rw [time.Time.hasMono_stripMonoOf] at h; cases h)
        | (simp only [time.Time.hasMono, Hif, ne_eq, not_true_eq_false, decide_false,
            Bool.false_eq_true] at h; done)
        | (have h' : tv'.hasMono = true := h
           obtain ⟨hm, he⟩ := Ha1 h'
           refine ⟨hm, ?_, ?_⟩
           · show tv'.ext' + d = t.ext' + d
             rw [he]
           · show sint.Z (tv'.ext' + d) = sint.Z t.ext' + sint.Z d
             rw [← he]; word)
      · have hs0 := hsr0 hd0
        have hm' : tv'.hasMono = true := Ha2 hm (by word) (by word)
        first
        | exact hm'
        | (simp only [time.Time.hasMono] at hm'; done)
        | (exfalso
           obtain ⟨-, he⟩ := Ha1 hm'
           simp only [he] at *
           word)
      · first
        | exact Ha3 hm (by word) hnm
        | (cases hc : tv'.hasMono
           · have e : time.Time.stripMonoOf tv' = tv' := by
               simp only [time.Time.stripMonoOf, hc, Bool.false_eq_true, ↓reduceIte]
             rw [e]; exact Ha3 hm (by word) hc
           · rw [time.Time.stripMonoOf_ext_mono tv' hc]; exact (time.Time.secOf_mono_pos tv' hc).2)
        | (simp only [time.Time.hasMono] at hnm; simp_all)
        | (exfalso; word)
      · have hq := time.sdiv_second_lb d
        first
        | exact Ha4 hm (by word) hnm
        | (cases hc : tv'.hasMono
           · have e : time.Time.stripMonoOf tv' = tv' := by
               simp only [time.Time.stripMonoOf, hc, Bool.false_eq_true, ↓reduceIte]
             rw [e]; exact Ha4 hm (by word) hc
           · exfalso
             obtain ⟨-, he⟩ := Ha1 hc
             simp only [he] at *
             first | omega | word)
        | (simp only [time.Time.hasMono] at hnm; simp_all)
        | (exfalso; obtain ⟨-, he⟩ := Ha1 (by simp_all); simp only [he] at *; word)
        | (exfalso; word)
  · wp_if_destruct
    · have hn : 0 ≤ sint.Z (t.nsecOf + W32 (sint.Z (BitVec.srem d (W64 1000000000))) + W32 1000000000) ∧ sint.Z (t.nsecOf + W32 (sint.Z (BitVec.srem d (W64 1000000000))) + W32 1000000000) < 2 ^ 30 := by word
      wp_apply time.Time.addSec.wp_proofStrong $$ [$t] as %tv' ⟨t, %Ha1, %Ha2, %Ha3, %Ha4, %Ha5⟩
      rw [time.Time.hasMono_setNsec t _ hn.1 hn.2] at Ha1 Ha2 Ha3 Ha4
      rw [time.Time.nsecOf_setNsec t _ hn.1 hn.2] at Ha5
      rw [time.Time.wallSec_setNsec t _ hn.1 hn.2] at Ha2 Ha4
      simp only at Ha1
      repeat' (first | wp_if_destruct | wp_apply time.Time.wp_stripMono $$ [$t] as t)
      all_goals
        iapply HΦ; ipureintro
        have hw := time.Time.wallSec_lt t
        refine ⟨fun h => ?_, fun hm hd0 hok hext => ?_, fun hm hnm => ?_, fun hm hd0 hnm hsum hlo => ?_,
          fun hn0 => by
            first
            | (rw [Ha5]; word)
            | (simp only [time.Time.nsecOf_stripMonoOf, time.Time.nsecOf_setExt, Ha5]; word)⟩
        · first
          | (rw [time.Time.hasMono_stripMonoOf] at h; cases h)
          | (simp only [time.Time.hasMono, Hif, ne_eq, not_true_eq_false, decide_false,
              Bool.false_eq_true] at h; done)
          | (have h' : tv'.hasMono = true := h
             obtain ⟨hm, he⟩ := Ha1 h'
             refine ⟨hm, ?_, ?_⟩
             · show tv'.ext' + d = t.ext' + d
               rw [he]
             · show sint.Z (tv'.ext' + d) = sint.Z t.ext' + sint.Z d
               rw [← he]; word)
        · have hs0 := hsr0 hd0
          have hm' : tv'.hasMono = true := Ha2 hm (by word) (by word)
          first
          | exact hm'
          | (simp only [time.Time.hasMono] at hm'; done)
          | (exfalso
             obtain ⟨-, he⟩ := Ha1 hm'
             simp only [he] at *
             word)
        · first
          | exact Ha3 hm (by word) hnm
          | (cases hc : tv'.hasMono
             · have e : time.Time.stripMonoOf tv' = tv' := by
                 simp only [time.Time.stripMonoOf, hc, Bool.false_eq_true, ↓reduceIte]
               rw [e]; exact Ha3 hm (by word) hc
             · rw [time.Time.stripMonoOf_ext_mono tv' hc]; exact (time.Time.secOf_mono_pos tv' hc).2)
          | (simp only [time.Time.hasMono] at hnm; simp_all)
          | (exfalso; word)
        · have hq := time.sdiv_second_lb d
          first
          | exact Ha4 hm (by word) hnm
          | (cases hc : tv'.hasMono
             · have e : time.Time.stripMonoOf tv' = tv' := by
                 simp only [time.Time.stripMonoOf, hc, Bool.false_eq_true, ↓reduceIte]
               rw [e]; exact Ha4 hm (by word) hc
             · exfalso
               obtain ⟨-, he⟩ := Ha1 hc
               simp only [he] at *
               first | omega | word)
          | (simp only [time.Time.hasMono] at hnm; simp_all)
          | (exfalso; obtain ⟨-, he⟩ := Ha1 (by simp_all); simp only [he] at *; word)
          | (exfalso; word)
    · have hn : 0 ≤ sint.Z (t.nsecOf + W32 (sint.Z (BitVec.srem d (W64 1000000000)))) ∧ sint.Z (t.nsecOf + W32 (sint.Z (BitVec.srem d (W64 1000000000)))) < 2 ^ 30 := by word
      wp_apply time.Time.addSec.wp_proofStrong $$ [$t] as %tv' ⟨t, %Ha1, %Ha2, %Ha3, %Ha4, %Ha5⟩
      rw [time.Time.hasMono_setNsec t _ hn.1 hn.2] at Ha1 Ha2 Ha3 Ha4
      rw [time.Time.nsecOf_setNsec t _ hn.1 hn.2] at Ha5
      rw [time.Time.wallSec_setNsec t _ hn.1 hn.2] at Ha2 Ha4
      simp only at Ha1
      repeat' (first | wp_if_destruct | wp_apply time.Time.wp_stripMono $$ [$t] as t)
      all_goals
        iapply HΦ; ipureintro
        have hw := time.Time.wallSec_lt t
        refine ⟨fun h => ?_, fun hm hd0 hok hext => ?_, fun hm hnm => ?_, fun hm hd0 hnm hsum hlo => ?_,
          fun hn0 => by
            first
            | (rw [Ha5]; word)
            | (simp only [time.Time.nsecOf_stripMonoOf, time.Time.nsecOf_setExt, Ha5]; word)⟩
        · first
          | (rw [time.Time.hasMono_stripMonoOf] at h; cases h)
          | (simp only [time.Time.hasMono, Hif, ne_eq, not_true_eq_false, decide_false,
              Bool.false_eq_true] at h; done)
          | (have h' : tv'.hasMono = true := h
             obtain ⟨hm, he⟩ := Ha1 h'
             refine ⟨hm, ?_, ?_⟩
             · show tv'.ext' + d = t.ext' + d
               rw [he]
             · show sint.Z (tv'.ext' + d) = sint.Z t.ext' + sint.Z d
               rw [← he]; word)
        · have hs0 := hsr0 hd0
          have hm' : tv'.hasMono = true := Ha2 hm (by word) (by word)
          first
          | exact hm'
          | (simp only [time.Time.hasMono] at hm'; done)
          | (exfalso
             obtain ⟨-, he⟩ := Ha1 hm'
             simp only [he] at *
             word)
        · first
          | exact Ha3 hm (by word) hnm
          | (cases hc : tv'.hasMono
             · have e : time.Time.stripMonoOf tv' = tv' := by
                 simp only [time.Time.stripMonoOf, hc, Bool.false_eq_true, ↓reduceIte]
               rw [e]; exact Ha3 hm (by word) hc
             · rw [time.Time.stripMonoOf_ext_mono tv' hc]; exact (time.Time.secOf_mono_pos tv' hc).2)
          | (simp only [time.Time.hasMono] at hnm; simp_all)
          | (exfalso; word)
        · have hq := time.sdiv_second_lb d
          first
          | exact Ha4 hm (by word) hnm
          | (cases hc : tv'.hasMono
             · have e : time.Time.stripMonoOf tv' = tv' := by
                 simp only [time.Time.stripMonoOf, hc, Bool.false_eq_true, ↓reduceIte]
               rw [e]; exact Ha4 hm (by word) hc
             · exfalso
               obtain ⟨-, he⟩ := Ha1 hc
               simp only [he] at *
               first | omega | word)
          | (simp only [time.Time.hasMono] at hnm; simp_all)
          | (exfalso; obtain ⟨-, he⟩ := Ha1 (by simp_all); simp only [he] at *; word)
          | (exfalso; word)

end proof

end EtcdGrove
end Perennial
