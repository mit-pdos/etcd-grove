/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdmain/config__parseWarningUnaryRequestDuration.lean`. Lean-first (real start-up, 2026-12-24).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdmain.config__parseWarningUnaryRequestDuration

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

theorem etcdmain.config.parseWarningUnaryRequestDuration.wp_proof :
    etcdmain.config.parseWarningUnaryRequestDuration.spec (GF := GF) (hG := hG) := by
  intro p c hc
  wp_start as Hec
  wp_auto
  rw [decide_eq_false hc]
  wp_auto
  iapply HΦ $$ Hec

end proof

end EtcdGrove
end Perennial
