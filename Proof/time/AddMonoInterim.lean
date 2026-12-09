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

set_option maxHeartbeats 1600000 in
/-- `time.Time.Add.monoSpec`, proved (it was an interim axiom). -/
theorem time.Time.Add.interim_mono_wp_proof : time.Time.Add.monoSpec (GF := GF) (hG := hG) := by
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
    wp_apply time.Time.wp_addSec $$ [$t] as %tv' ⟨t, %Ha1, %Ha2⟩
    rw [time.Time.hasMono_setNsec t _ hn.1 hn.2] at Ha1 Ha2
    rw [time.Time.wallSec_setNsec t _ hn.1 hn.2] at Ha2
    simp only at Ha1
    repeat' (first | wp_if_destruct | wp_apply time.Time.wp_stripMono $$ [$t] as t)
    all_goals
      iapply HΦ; ipureintro
      have hw := time.Time.wallSec_lt t
      refine ⟨fun h => ?_, fun hm hd0 hok hext => ?_⟩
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
  · wp_if_destruct
    · have hn : 0 ≤ sint.Z (t.nsecOf + W32 (sint.Z (BitVec.srem d (W64 1000000000))) + W32 1000000000) ∧ sint.Z (t.nsecOf + W32 (sint.Z (BitVec.srem d (W64 1000000000))) + W32 1000000000) < 2 ^ 30 := by word
      wp_apply time.Time.wp_addSec $$ [$t] as %tv' ⟨t, %Ha1, %Ha2⟩
      rw [time.Time.hasMono_setNsec t _ hn.1 hn.2] at Ha1 Ha2
      rw [time.Time.wallSec_setNsec t _ hn.1 hn.2] at Ha2
      simp only at Ha1
      repeat' (first | wp_if_destruct | wp_apply time.Time.wp_stripMono $$ [$t] as t)
      all_goals
        iapply HΦ; ipureintro
        have hw := time.Time.wallSec_lt t
        refine ⟨fun h => ?_, fun hm hd0 hok hext => ?_⟩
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
    · have hn : 0 ≤ sint.Z (t.nsecOf + W32 (sint.Z (BitVec.srem d (W64 1000000000)))) ∧ sint.Z (t.nsecOf + W32 (sint.Z (BitVec.srem d (W64 1000000000)))) < 2 ^ 30 := by word
      wp_apply time.Time.wp_addSec $$ [$t] as %tv' ⟨t, %Ha1, %Ha2⟩
      rw [time.Time.hasMono_setNsec t _ hn.1 hn.2] at Ha1 Ha2
      rw [time.Time.wallSec_setNsec t _ hn.1 hn.2] at Ha2
      simp only at Ha1
      repeat' (first | wp_if_destruct | wp_apply time.Time.wp_stripMono $$ [$t] as t)
      all_goals
        iapply HΦ; ipureintro
        have hw := time.Time.wallSec_lt t
        refine ⟨fun h => ?_, fun hm hd0 hok hext => ?_⟩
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

end proof

end EtcdGrove
end Perennial
