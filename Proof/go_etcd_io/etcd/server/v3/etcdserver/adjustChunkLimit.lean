/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/adjustChunkLimit.lean`. Lean-first (no Rocq
counterpart); #101 item 7, stage 1 (2026-12-21).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.adjustChunkLimit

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

theorem adjustChunkLimit.wp_proof : adjustChunkLimit.spec (GF := GF) (hG := hG) := by
  intro lastLimit lastSize targetSize
  wp_start as -
  wp_auto
  wp_if_destruct
  · (try wp_auto)
    wp_if_destruct
    · (try wp_auto)
      iapply HΦ; ipureintro
      refine ⟨?_, fun h1 h2 => ?_⟩ <;> word
    · (try wp_auto)
      iapply HΦ; ipureintro
      refine ⟨?_, fun h1 h2 => ?_⟩ <;> word
  · (try wp_auto)
    wp_if_destruct
    · (try wp_auto)
      wp_if_destruct
      · (try wp_auto)
        iapply HΦ; ipureintro
        refine ⟨?_, fun h1 h2 => ?_⟩ <;> word
      · (try wp_auto)
        iapply HΦ; ipureintro
        refine ⟨?_, fun h1 h2 => ?_⟩ <;> word
    · (try wp_auto)
      wp_if_destruct
      · (try wp_auto)
        iapply HΦ; ipureintro
        refine ⟨?_, fun h1 h2 => ?_⟩ <;> word
      · (try wp_auto)
        iapply HΦ; ipureintro
        refine ⟨?_, fun h1 h2 => ?_⟩ <;> word

end proof

end EtcdGrove
end Perennial
