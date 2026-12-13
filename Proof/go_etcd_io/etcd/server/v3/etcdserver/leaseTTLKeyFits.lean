/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/leaseTTLKeyFits.lean` (lease timing S5 stage B, #90,
2026-12-07): `l <= leaseTTLKeysMaxBytes-16-n`, which does not overflow for `n` in `[0, 2 ^ 40]`.
Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.leaseTTLKeyFits

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem leaseTTLKeyFits.wp_proof : leaseTTLKeyFits.spec (GF := GF) (hG := hG) := by
  intro n l hn0 hn1 hl0
  wp_start
  wp_auto
  iapply HΦ
  ipureintro
  have hsub : sint.Z (W64 1099511627760 - n) = 1099511627760 - sint.Z n := by word
  simp only [decide_eq_true_eq, hsub]
  omega

end proof

end EtcdGrove
end Perennial
