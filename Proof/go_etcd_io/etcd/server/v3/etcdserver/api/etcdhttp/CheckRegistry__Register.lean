/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/CheckRegistry__Register.lean`. Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry__Register

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

theorem etcdhttp.CheckRegistry.Register.wp_proof :
    etcdhttp.CheckRegistry.Register.spec (GF := GF) (hG := hG) := by
  intro reg mp m name chk dq
  wp_start as ⟨Hf, Hm⟩
  wp_auto
  wp_apply wp_mapInsert $$ Hm as Hm
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
