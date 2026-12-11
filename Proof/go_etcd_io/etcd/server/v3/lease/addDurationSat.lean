/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/addDurationSat.lean` (lease-fix10, 2026-12-08,
`notes/lease-fix10-int-delay.md`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.addDurationSat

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

set_option hygiene false in
/-- The closing step of each return: the value's integer as `addDurationSatZ`'s case, from the
branch's conditions. -/
macro "ads_close" : tactic => `(tactic| (
  iapply HΦ
  ipureintro
  apply eq_W64_of_sint
  (try simp only [← BitVec.toInt_inj] at *)
  unfold addDurationSatZ clampI64 maxI64 minI64
  split <;> word))

theorem lease.addDurationSat.wp_proof : lease.addDurationSat.spec (GF := GF) (hG := hG) := by
  intro a b
  wp_start as -
  wp_auto
  repeat' wp_if_destruct
  all_goals ads_close

end proof

end EtcdGrove
end Perennial
