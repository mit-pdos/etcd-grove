/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/serveCtx__createMux.lean`. (real start-up P11, 2026-12-25) Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.serveCtx__createMux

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

theorem embed.serveCtx.createMux.wp_proof
    (wp_NewServeMux : http.NewServeMux_spec (GF := GF) (hG := hG))
    (wp_Handle : http.Handle_spec (GF := GF) (hG := hG)) :
    embed.serveCtx.createMux.spec (GF := GF) (hG := hG) := by
  unfold http.NewServeMux_spec at wp_NewServeMux
  intro sctx mh dq handler
  wp_start as ⟨Huh, Hmh, %Hh⟩
  (try wp_auto)
  wp_apply wp_NewServeMux as %m Hm
  (try wp_auto)
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_map_for_range (fun (_ : List GoString) (_ : Int) => iprop(http.muxOwn m [] ∗ httpmux_ptr ↦ m))
    _ _ _ mh (∅ : GMap GoString GoInterface) (DFrac.own 1) $$ Hmh
  iintro %keys %Hkeys
  isplitl [Hm httpmux]
  · iframe
  isplitr
  · imodintro
    iintro %i %k %u %Hk
    simp at Hk
  iintro ⟨Hm, httpmux⟩ Hmh
  (try wp_auto)
  cases handler with
  | nil =>
    (try wp_auto)
    iapply HΦ
    iframe
    ipureintro
    exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
  | ok hi =>
    (try wp_auto)
    wp_apply wp_Handle m [] go!"/" (GoInterface.ok hi) $$ [Hm] as Hm
    · iframe; ipureintro
      refine ⟨by unfold http.litPathPat; decide, ?_, by simp⟩
      rcases Hh with h | h
      · cases h
      · exact h
    (try wp_auto)
    iapply HΦ
    iframe
    ipureintro
    exact ⟨fun h => by (cases h), fun _ => rfl⟩

end proof

end EtcdGrove
end Perennial
