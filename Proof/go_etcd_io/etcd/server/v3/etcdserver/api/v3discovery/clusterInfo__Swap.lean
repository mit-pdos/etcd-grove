/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery/clusterInfo__Swap.lean`. Lean-first (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__Swap

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Assumptions]

theorem clusterInfo.Swap.wp_proof  :
    clusterInfo.Swap.spec (GF := GF) (hG := hG) := by
  intro l tok ms i j a b hi hj ha hb
  wp_start as Hc
  iunfold ownCls at Hc
  icases Hc with ⟨%sl, Htok, Hms, Hsl, Hcap⟩
  ihave %Hl := ownSlice_len $$ Hsl
  have hilt : sint.nat i < ms.length := (List.getElem?_eq_some_iff.1 ha).1
  have hjlt : sint.nat j < ms.length := (List.getElem?_eq_some_iff.1 hb).1
  have Hbi : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z sl.len := ⟨hi, by have := Hl.1; word⟩
  have Hbj : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len := ⟨hj, by have := Hl.1; word⟩
  try wp_auto
  simp only [Hbi, _root_.and_self, ite_true]
  try wp_auto
  simp only [Hbj, _root_.and_self, ite_true]
  try wp_auto
  simp only [Hbj, _root_.and_self, ite_true]
  wp_apply wp_load_slice_index sl (sint.Z j) ms (DFrac.own 1) b hj $$ [Hsl] as Hsl
  · iframe; ipureintro; exact hb
  simp only [Hbi, _root_.and_self, ite_true]
  wp_apply wp_load_slice_index sl (sint.Z i) ms (DFrac.own 1) a hi $$ [Hsl] as Hsl
  · iframe; ipureintro; exact ha
  wp_apply wp_store_slice_index sl (sint.Z i) ms b $$ [Hsl] as Hsl
  · iframe; ipureintro; exact ⟨hi, by have := Hl.1; word⟩
  wp_apply wp_store_slice_index sl (sint.Z j) _ a $$ [Hsl] as Hsl
  · iframe; ipureintro; exact ⟨hj, by simp only [List.length_set]; have := Hl.1; word⟩
  iapply HΦ
  iunfold ownCls
  iexists sl
  iframe
end proof

end v3discovery
end EtcdGrove
end Perennial
