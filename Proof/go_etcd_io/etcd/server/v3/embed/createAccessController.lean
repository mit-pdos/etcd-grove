/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/createAccessController.lean`. (real start-up P11, 2026-12-25) Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.createAccessController
public import Spec.go_uber_org.zap.NewNop

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open go_etcd_io.etcd.server.v3.embed (serveCtx accessController)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.createAccessController.wp_proof
    (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG)) :
    embed.createAccessController.spec (GF := GF) (hG := hG) := by
  intro lg s mux
  wp_start
  (try wp_auto)
  wp_if_destruct
  · wp_apply wp_NewNop as %l #Hl
    (try wp_auto)
    wp_alloc ac as Hac
    (try wp_auto)
    iapply HΦ
    iframe Hac
    iright; iframe #
  · (try wp_auto)
    wp_alloc ac as Hac
    (try wp_auto)
    iapply HΦ
    iframe Hac
    ileft; ipureintro; exact ⟨by assumption, rfl⟩

end proof

end EtcdGrove
end Perennial
