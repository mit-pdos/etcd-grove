/-
Lean-first (no Rocq counterpart).

The proof of `guaranteed`: the range check, then `(*Time).Add` at its monotonic spec (`Time.wp_ptr_Add_mono`, the
value method on `*l`, as Perennial's `time.Time.wp_ptr_Add_of`): the duration `ttl·10⁹ − ttl·10⁹/10⁶·222223` is
`ttl·777777000` without overflow (`ttl ≤ MaxLeaseTTL`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.guaranteed
public import Perennial.Proof.time.PtrMethods
public import Spec.time.Time__AddMono
public import GooseLang.Ext.Clock.RealTime

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [time_sem : time.Assumptions]

/-- `(*Time).Add` at `Time.Add`'s monotonic spec: the value method on `*l` (as `time.Time.wp_ptr_Add_of`). -/
theorem Time.wp_ptr_Add_mono (wp_Add : time.Time.Add.monoSpec (GF := GF) (hG := hG))
    (l : Loc) (t : time.Time) (d : time.Duration) :
    {{ (l ↦ t : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType time.Time.ty @!! go!"Add")) (Val #d))
    {{ (t' : time.Time), RET #t'; l ↦ t ∗
        ⌜(t'.hasMono = true → t.hasMono = true ∧ t'.ext' = t.ext' + d ∧
            sint.Z t'.ext' = sint.Z t.ext' + sint.Z d) ∧
          (t.hasMono = true → 0 ≤ sint.Z d →
            uint.Z t.wallSec + sint.Z d / 1000000000 + 1 ≤ 2 ^ 33 - 1 →
            sint.Z t.ext' + sint.Z d < 2 ^ 63 → t'.hasMono = true)⌝ }} := by
  wp_start as Hl
  wp_auto
  wp_apply wp_Add as %t' %Ht'
  iapply HΦ
  iframe Hl
  ipureintro
  exact ⟨Ht'.1, Ht'.2.1⟩

/-- `sdiv` by a positive divisor of a non-negative dividend is `Int` division (as the lessor's `sint_sdiv_nonneg`). -/
theorem guaranteed_sdiv (x y : w64) (hx : 0 ≤ sint.Z x) (hy : 0 < sint.Z y) :
    sint.Z (BitVec.sdiv x y) = sint.Z x / sint.Z y := by
  have hb := Clock.sint_bounds x
  simp only [sint.Z] at *
  rw [BitVec.toInt_sdiv, Int.tdiv_eq_ediv_of_nonneg hx]
  have h1 := Int.ediv_le_self y.toInt hx
  have h2 := Int.ediv_nonneg hx (Int.le_of_lt hy)
  rw [Int.bmod_eq_of_le] <;> omega

/-- A product of `int64`s that fits is the mathematical one. -/
theorem guaranteed_mul (a b : w64) (h0 : -2 ^ 63 ≤ sint.Z a * sint.Z b) (h1 : sint.Z a * sint.Z b < 2 ^ 63) :
    sint.Z (a * b) = sint.Z a * sint.Z b := by
  simp only [sint.Z] at *
  rw [BitVec.toInt_mul]
  generalize a.toInt * b.toInt = p at *
  rw [Int.bmod_eq_of_le] <;> omega

/-- The duration `guaranteed` adds: `ttl·10⁹ − ttl·10⁹/10⁶·222223` is `ttl·777777000`, for `0 < ttl ≤ MaxLeaseTTL`. -/
theorem guaranteed_dur (ttl : w64) (h0 : 0 < sint.Z ttl) (h1 : sint.Z ttl ≤ 946080000) :
    sint.Z (ttl * W64 1000000000 - BitVec.sdiv (ttl * W64 1000000000) (W64 1000000) * W64 222223) =
      sint.Z ttl * 777777000 := by
  have e9 : sint.Z (W64 1000000000) = 1000000000 := by decide
  have e6 : sint.Z (W64 1000000) = 1000000 := by decide
  have e2 : sint.Z (W64 222223) = 222223 := by decide
  have hm : sint.Z (ttl * W64 1000000000) = sint.Z ttl * 1000000000 := by
    rw [guaranteed_mul _ _ (by rw [e9]; omega) (by rw [e9]; omega), e9]
  have hd : sint.Z (BitVec.sdiv (ttl * W64 1000000000) (W64 1000000)) = sint.Z ttl * 1000 := by
    rw [guaranteed_sdiv _ _ (by rw [hm]; omega) (by rw [e6]; omega), hm, e6]
    omega
  have hp : sint.Z (BitVec.sdiv (ttl * W64 1000000000) (W64 1000000) * W64 222223) = sint.Z ttl * 222223000 := by
    rw [guaranteed_mul _ _ (by rw [hd, e2]; omega) (by rw [hd, e2]; omega), hd, e2]
    omega
  have hb := Clock.sint_bounds (ttl * W64 1000000000 - BitVec.sdiv (ttl * W64 1000000000) (W64 1000000) * W64 222223)
  rcases Clock.sint_sub (ttl * W64 1000000000) (BitVec.sdiv (ttl * W64 1000000000) (W64 1000000) * W64 222223)
    with h | h | h <;> rw [h, hm, hp] at hb ⊢ <;> omega

theorem guaranteed.wp_proof (wp_Add : time.Time.Add.monoSpec (GF := GF) (hG := hG)) :
    guaranteed.spec (GF := GF) (hG := hG) := by
  intro t0 ttl
  wp_start
  wp_auto
  wp_if_destruct
  · iapply HΦ
    ipureintro
    refine ⟨⟨(fun h => nomatch h), (fun h => ?_)⟩, fun _ => rfl, fun h => nomatch h⟩
    have : sint.Z (W64 0) = 0 := by decide
    omega
  wp_if_destruct
  · iapply HΦ
    ipureintro
    refine ⟨⟨(fun h => nomatch h), (fun h => ?_)⟩, fun _ => rfl, fun h => nomatch h⟩
    have : sint.Z (W64 946080000) = 946080000 := by decide
    omega
  wp_apply Time.wp_ptr_Add_mono wp_Add $$ [$t0] as %d ⟨t0, %Hd⟩
  have h0 : 0 < sint.Z ttl := by
    have : sint.Z (W64 0) = 0 := by decide
    omega
  have h1 : sint.Z ttl ≤ 946080000 := by
    have : sint.Z (W64 946080000) = 946080000 := by decide
    omega
  iapply HΦ
  ipureintro
  refine ⟨⟨(fun _ => ⟨h0, h1⟩), (fun _ => rfl)⟩, (fun h => nomatch h), fun _ hm hw he => ?_⟩
  have hdur := guaranteed_dur ttl h0 h1
  obtain ⟨hmono, hkeep⟩ := Hd
  have hd' := hkeep hm (by rw [hdur]; omega) (by rw [hdur]; exact hw) (by rw [hdur]; exact he)
  refine ⟨hd', ?_⟩
  rw [(hmono hd').2.2, hdur]

end proof

end leasetiming
end EtcdGrove
end Perennial
