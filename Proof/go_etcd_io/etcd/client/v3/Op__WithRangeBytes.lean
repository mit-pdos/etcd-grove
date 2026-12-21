/-
Proof of `Spec/go_etcd_io/etcd/client/v3/Op__WithRangeBytes.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.Op__WithRangeBytes
public import Proof.go_etcd_io.etcd.client.v3.InvOpLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem Op.WithRangeBytes.wp_proof : Op.WithRangeBytes.spec (GF := GF) (hG := hG) := by
  intro opp op o b k
  wp_start as ⟨Hop, #Hat, #Hb⟩
  wp_auto
  iapply HΦ
  iframe
  unfold opFullAt opAt OpFields
  icases Hat with ⟨⟨%Hf, #He⟩, #Hk, %Ht, #Hv, #Hs⟩
  iframe #
  isplitl []
  · ipureintro; simp_all
  isplitl []
  · ipureintro
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp_all
  · iapply opSortAt_of _ o _ (by simp) (by simp) (by simp) $$ Hs

end proof

end EtcdGrove
end Perennial
