/-
Lean-first (no Rocq counterpart).

The proof of `guaranteed`: the range check, then `(*Time).Add` at stage B's monotonic step spec
(`time.Time.Add.monoSpec`; `wp_ptr_AddMono`, the pointer method from it).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.guaranteed
public import Spec.time.Time__AddMono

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

/-- `(*Time).Add` at `Time.Add.monoSpec`: the value method on `*l` (`ptr_Add_unfold`). -/
theorem wp_ptr_AddMono (wp_Add : time.Time.Add.monoSpec (GF := GF) (hG := hG))
    (l : Loc) (t : time.Time) (d : time.Duration) :
    {{ (l ↦ t : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType time.Time.ty @!! go!"Add")) (Val #d))
    {{ (t' : time.Time), RET #t'; l ↦ t ∗ ⌜t'.hasMono = true → t.hasMono = true ∧ t'.ext' = t.ext' + d⌝ }} := by
  wp_start as Hl
  wp_auto
  wp_apply wp_Add as %t' %h
  iapply HΦ
  iframe Hl
  ipureintro
  exact h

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
    have : sint.Z (W64 9000000000) = 9000000000 := by decide
    omega
  wp_apply wp_ptr_AddMono wp_Add $$ [$t0] as %d ⟨t0, %hd⟩
  iapply HΦ
  ipureintro
  rename_i h1 h2
  have e0 : sint.Z (W64 0) = 0 := by decide
  have e9 : sint.Z (W64 9000000000) = 9000000000 := by decide
  refine ⟨⟨(fun _ => ⟨?_, ?_⟩), (fun _ => rfl)⟩, (fun h => nomatch h), fun _ hm => ⟨(hd hm).1, _, (hd hm).2, ?_⟩⟩
  · omega
  · omega
  · have hpos : 0 < sint.Z ttl := by omega
    have hle : sint.Z ttl ≤ 9000000000 := by omega
    have hm1 : sint.Z (ttl * W64 1000000000) = sint.Z ttl * 1000000000 := by
      unfold sint.Z at *
      rw [BitVec.toInt_mul]
      have : (W64 1000000000).toInt = 1000000000 := by decide
      rw [this, Int.bmod_def]
      split <;> omega
    have hdv : sint.Z (BitVec.sdiv (ttl * W64 1000000000) (W64 1000000)) = sint.Z ttl * 1000 := by
      unfold sint.Z at *
      rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ (Or.inr (by decide))]
      have : (W64 1000000).toInt = 1000000 := by decide
      rw [hm1, this, show BitVec.toInt ttl * 1000000000 = (BitVec.toInt ttl * 1000) * 1000000 by omega,
        Int.mul_tdiv_cancel _ (by decide)]
    have hm2 : sint.Z (BitVec.sdiv (ttl * W64 1000000000) (W64 1000000) * W64 222223) = sint.Z ttl * 222223000 := by
      unfold sint.Z at *
      rw [BitVec.toInt_mul, hdv]
      have : (W64 222223).toInt = 222223 := by decide
      rw [this, Int.bmod_def]
      split <;> omega
    unfold sint.Z at *
    rw [BitVec.toInt_sub, hm1, hm2, Int.bmod_def]
    split <;> omega

end proof

end leasetiming
end EtcdGrove
end Perennial
