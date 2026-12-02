/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapStorageRestart.lean` (bootstrap restart S4-B,
2026-12-02): the record, then `wal == nil` false. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapStorageRestart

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

theorem bootstrapStorage.wp_proofRestart :
    bootstrapStorage.specRestart (GF := GF) (hG := hG) := by
  intro cfg bkl wl c Hwl
  wp_start
  wp_auto
  try rw [decide_eq_false Hwl]
  try wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
