/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/ttlDuration.lean` (lease-fix10, 2026-12-08,
`notes/lease-fix10-int-delay.md`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.ttlDuration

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

theorem lease.ttlDuration.wp_proof : lease.ttlDuration.spec (GF := GF) (hG := hG) := by
  intro r
  wp_start as -
  wp_auto
  repeat' wp_if_destruct
  all_goals
    iapply HΦ
    ipureintro
    apply eq_W64_of_sint
    unfold ttlDurationZ clampI64 maxI64 minI64
    word

end proof

end EtcdGrove
end Perennial
