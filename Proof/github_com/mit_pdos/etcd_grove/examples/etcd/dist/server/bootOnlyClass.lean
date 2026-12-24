/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/server/bootOnlyClass.lean`. Lean-first (no Rocq
counterpart); #92 M3. The configuration's two fields from `deploymentRepr` (`Cfg` is `d.cfg`'s value); then the range
over the workloads (read-only) with the whole context as its invariant, the counter `j` and the copy `w` existential,
and the fact that none of the first `j` has kind `6`, `8`, `9`, `13`, `19` or `21`. A lease-granting workload causes an early
`return false`. After the loop, `lmOf_none` gives `lmOf d = .none` for the `true` result.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.bootOnlyClass

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

attribute [-instance] pure_wp_slice_for_range

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]

private theorem bootOnlyClass_w64_succ (j : Nat) : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word

theorem bootOnlyClass.wp_proof : bootOnlyClass.spec (GF := GF) (hG := hG) := by
  intro v d
  wp_start as Hrepr
  iunfold deploymentRepr at Hrepr
  icases Hrepr with ⟨-, -, %Hcfg, #Hwl, -⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hwl
  simp only [List.length_map] at Hlen
  (try wp_auto)
  simp only [Hcfg, ServerCfg.val]
  cases ha : d.cfg.auth
  rotate_left
  · (try wp_auto)
    iapply HΦ
    ipureintro
    intro h; cases h
  (try wp_auto)
  by_cases hr : d.cfg.retention = W64 0
  rotate_left
  · simp only [Hcfg, ServerCfg.val, decide_eq_false hr, Bool.not_false, ↓reduceIte]
    (try wp_auto)
    iapply HΦ
    ipureintro
    intro h; cases h
  simp only [Hcfg, ServerCfg.val, decide_eq_true hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  (try wp_auto)
  unfold slice.forRange
  (try wp_auto)
  ihave HI : (∃ (j : Nat) (wv : deployment.Workload),
      "i" ∷ i_ptr ↦ W64 j ∗ "w" ∷ w_ptr ↦ wv ∗ "%Hj" ∷ ⌜j ≤ d.workloads.length⌝ ∗
      "%Hk" ∷ ⌜∀ w ∈ d.workloads.take j,
        w.kind ≠ W64 8 ∧ w.kind ≠ W64 9 ∧ w.kind ≠ W64 6 ∧ w.kind ≠ W64 13 ∧ w.kind ≠ W64 19 ∧ w.kind ≠ W64 21⌝ : IProp GF) $$ [i w]
  · iexists 0, _
    iframe
    ipureintro
    exact ⟨by omega, by simp⟩
  wp_for HI
  by_cases hj : j < d.workloads.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z v.Workloads'.len := by word
    simp only [decide_eq_true hc, eq_self_iff_true, _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨ww, hww⟩ : ∃ x, d.workloads[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    have hx : (d.workloads.map Workload.val)[j]? = some (Workload.val ww) := by simp [hww]
    wp_apply (wp_load_slice_index v.Workloads' (sint.Z (W64 (j : Int))) (d.workloads.map Workload.val)
      DFrac.discard (Workload.val ww) h0) $$ [] as -
    · iframe #; ipureintro; rw [hsj]; exact hx
    (try wp_auto)
    simp only [Workload.val]
    by_cases hbad : ww.kind = W64 6 ∨ ww.kind = W64 8 ∨ ww.kind = W64 9 ∨ ww.kind = W64 13 ∨ ww.kind = W64 19 ∨ ww.kind = W64 21
    · rcases hbad with h | h | h | h | h | h <;>
        simp only [h, _root_.decide_true, Bool.true_or, Bool.or_true, ↓reduceIte] <;>
        (try simp only [decide_eq_false (show (W64 8 : w64) ≠ W64 6 by decide),
          decide_eq_false (show (W64 9 : w64) ≠ W64 6 by decide), decide_eq_false (show (W64 9 : w64) ≠ W64 8 by decide),
          decide_eq_false (show (W64 13 : w64) ≠ W64 6 by decide), decide_eq_false (show (W64 13 : w64) ≠ W64 8 by decide),
          decide_eq_false (show (W64 13 : w64) ≠ W64 9 by decide),
          decide_eq_false (show (W64 19 : w64) ≠ W64 6 by decide), decide_eq_false (show (W64 19 : w64) ≠ W64 8 by decide),
          decide_eq_false (show (W64 19 : w64) ≠ W64 9 by decide), decide_eq_false (show (W64 19 : w64) ≠ W64 13 by decide),
          decide_eq_false (show (W64 21 : w64) ≠ W64 6 by decide), decide_eq_false (show (W64 21 : w64) ≠ W64 8 by decide),
          decide_eq_false (show (W64 21 : w64) ≠ W64 9 by decide), decide_eq_false (show (W64 21 : w64) ≠ W64 13 by decide),
          decide_eq_false (show (W64 21 : w64) ≠ W64 19 by decide),
          decide_false, Bool.false_or, Bool.or_false, _root_.decide_true, ↓reduceIte]) <;>
        (try wp_auto) <;>
        wp_for_post <;>
        iapply HΦ <;>
        ipureintro <;>
        (intro h'; cases h')
    · have h6 : ww.kind ≠ W64 6 := fun h => hbad (.inl h)
      have h8 : ww.kind ≠ W64 8 := fun h => hbad (.inr (.inl h))
      have h9 : ww.kind ≠ W64 9 := fun h => hbad (.inr (.inr (.inl h)))
      have h13 : ww.kind ≠ W64 13 := fun h => hbad (.inr (.inr (.inr (.inl h))))
      have h19 : ww.kind ≠ W64 19 := fun h => hbad (.inr (.inr (.inr (.inr (.inl h)))))
      have h21 : ww.kind ≠ W64 21 := fun h => hbad (.inr (.inr (.inr (.inr (.inr h)))))
      repeat (first
        | (simp only [decide_eq_false h6, decide_eq_false h8, decide_eq_false h9, decide_eq_false h13, decide_eq_false h19, decide_eq_false h21, ↓reduceIte];
           (try wp_auto))
        | done)
      try simp only [decide_eq_false h6, decide_eq_false h8, decide_eq_false h9, decide_eq_false h13, decide_eq_false h19, decide_eq_false h21,
        Bool.false_eq_true, ↓reduceIte]
      (try wp_auto)
      wp_for_post
      iframe
      iexists (j + 1), (Workload.val ww)
      rw [bootOnlyClass_w64_succ j]
      iframe
      ipureintro
      refine ⟨by omega, ?_⟩
      intro w hw'
      rw [List.take_add_one, hww] at hw'
      simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hw'
      rcases hw' with hw' | rfl
      · exact Hk w hw'
      · exact ⟨h8, h9, h6, h13, h19, h21⟩
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z v.Workloads'.len := by word
    simp only [decide_eq_false hc, false_neq_true, decide_false, _root_.decide_true, Bool.false_eq_true,
      ↓reduceIte]
    have hjl : j = d.workloads.length := by omega
    subst hjl
    rw [List.take_of_length_le (Nat.le_refl _)] at Hk
    (try wp_auto)
    iapply HΦ
    ipureintro
    intro _
    refine ⟨trivial, lmOf_none Hk, ?_⟩
    rw [hr]; rfl

end proof

end server
end etcd_dist
end EtcdGrove
end Perennial
