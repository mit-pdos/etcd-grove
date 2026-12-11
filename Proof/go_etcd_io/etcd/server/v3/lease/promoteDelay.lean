/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/promoteDelay.lean` (lease-fix10, 2026-12-08,
`notes/lease-fix10-int-delay.md`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.promoteDelay

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease lease

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

theorem lease.promoteDelay.wp_proof : lease.promoteDelay.spec (GF := GF) (hG := hG) := by
  intro e t g
  wp_start as -
  wp_auto
  wp_if_destruct
  · -- `t < 1`: the divisor 1, no panic; outside the exact value's premise
    repeat' wp_if_destruct
    all_goals
      iapply HΦ
      ipureintro
      intro _ ht1
      exfalso
      word
  · -- the divisor `t`, never 0; each return's value is `promoteDelayZ`'s case (`promoteDelayZ_code`)
    have hT0 : (sint.Z t = 0) = False := eq_false (by word)
    repeat' (first
      | (simp only [hT0, ↓reduceIte]; (try wp_auto))
      | wp_if_destruct)
    all_goals
      iapply HΦ
      ipureintro
      intro he ⟨ht1, htK⟩
      rw [promoteDelayZ_code e t g he ht1 htK]
      have hb := pd_bounds e t he (by word) htK
      (try simp only [← BitVec.toInt_inj] at *)
      generalize BitVec.sdiv (W64 1000000000 * BitVec.srem e t) t = lo at *
      generalize BitVec.srem (W64 1000000000 * BitVec.srem e t) t = rr at *
      generalize BitVec.sdiv e t = q at *
      unfold maxI64
      split
      · word
      · have hhi := sint_mul_1e9 q hb.1 (by word)
        split <;> word

end proof

end EtcdGrove
end Perennial
