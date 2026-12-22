/- Lean-first (no Rocq counterpart). The proof of `checkNoEvent` (#101 item 11): the loop over the
watch channel (`wp_respChan_receive`), each response's `Ok` giving it no event (the caller's `Hno`), so
the length test fails. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.checkNoEvent

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open go_etcd_io.etcd.server.v3.etcdserver etcdstart

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

theorem checkNoEvent.wp_proof : checkNoEvent.spec (GF := GF) (hG := hG) := by
  intro Ok A wch γ c0 hP Hno
  haveI : ∀ (c c' : w64) (v : go_etcd_io.etcd.client.v3.WatchResponse) (r : RespModel),
    Persistent (Ok c c' v r) := hP
  wp_start as ⟨#Hw, Hcons, #HA⟩
  (try wp_auto)
  ihave IH : (∃ (m : Nat) (c : w64) (wv : go_etcd_io.etcd.client.v3.WatchResponse),
      "wresp" ∷ wresp_ptr ↦ wv ∗ "Hcons" ∷ etcdWatchConsumer γ m c : IProp GF) $$ [wresp Hcons]
  · iexists 0, c0, _; iframe
  wp_for IH
  wp_apply (wp_respChan_receive wch γ Ok m c) $$ [Hcons] as %v %ok H
  · iframe #; iframe
  cases ok
  · -- the channel closed
    simp only [Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    wp_for_post
    (try wp_auto)
    iapply HΦ; itrivial
  simp only [↓reduceIte]
  imod H with ⟨%r, %c', #Hr, #Hok, Hcons⟩
  imod (Hno c c' v r) $$ HA Hok with %Hnil
  icases respAt_elim $$ Hr with ⟨#Hevs, -, -⟩
  icases eventsAt_elim $$ Hevs with ⟨%ls, #Hls, %Hlen, -⟩
  ihave %Hlsl := ownSlice_len $$ Hls
  have hl0 : ls.length = 0 := by rw [Hlen, Hnil]; rfl
  (try wp_auto)
  wp_if_destruct
  · (try wp_auto)
    wp_for_post
    iframe
    iexists m + 1, c', _
    iframe
  · exfalso; apply Hif; have := Hlsl.1; word

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
