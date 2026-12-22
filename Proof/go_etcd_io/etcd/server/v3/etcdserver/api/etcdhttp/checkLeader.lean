/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/checkLeader.lean`. Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.checkLeader
public import Spec.go_uber_org.zap.Logger__Warn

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

theorem etcdhttp.checkLeader.wp_proof
    (hLeader : EtcdServer.Leader.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    etcdhttp.checkLeader.spec (GF := GF) (hG := hG) := by
  intro lg s sz
  wp_start as ⟨#Hlg, #Hlead⟩
  wp_auto
  cases sz with
  | true =>
    wp_auto
    iapply HΦ
    ipureintro; exact Or.inl rfl
  | false =>
    wp_auto
    wp_apply hLeader s $$ [] as %l -
    · iframe Hlead
    wp_if_destruct
    · wp_apply hWarn lg _ _ $$ []
      · iframe Hlg
      iapply HΦ
      ipureintro; simp [zero_val]
    · iapply HΦ
      ipureintro; exact Or.inl rfl

end proof

end EtcdGrove
end Perennial
