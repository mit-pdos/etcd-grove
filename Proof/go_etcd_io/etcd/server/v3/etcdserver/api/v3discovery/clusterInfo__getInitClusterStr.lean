/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery/clusterInfo__getInitClusterStr.lean`. Lean-first (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__getInitClusterStr
public import Perennial.Spec.strings.Join
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.NewURLsMap
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__getPeerURLs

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

theorem clusterInfo.getInitClusterStr.wp_proof (wp_Join : _root_.Perennial.strings.Join.spec (GF := GF) (hG := hG))
    (wp_NewURLsMap : EtcdGrove.types.NewURLsMap.spec (GF := GF) (hG := hG))
    (wp_urls : clusterInfo.getPeerURLs.spec (GF := GF) (hG := hG)) :
    clusterInfo.getInitClusterStr.spec (GF := GF) (hG := hG) := by
  intro l tok ms size ess hs hms hne hok hlen
  wp_start as Hc
  try wp_auto
  wp_apply wp_urls $$ [$Hc] as %us ⟨Hc, Hus⟩
  try wp_auto
  ihave %Hl := ownSlice_len $$ Hus
  rw [List.length_map] at Hl
  have hts : ((ms.take (sint.nat size)).map (·.peerURLsMap')) = (ess.take (sint.nat size)).map types.clusterStr := by
    rw [List.map_take, hms, List.map_take]
  have hfl : (go!"," : GoString).intercalate ((ms.take (sint.nat size)).map (·.peerURLsMap')) =
      types.clusterStr (ess.take (sint.nat size)).flatten := by
    rw [hts]; exact clusterStr_flatten _ (fun es h => hne es (List.mem_of_mem_take h))
  have hok' : ∀ e ∈ (ess.take (sint.nat size)).flatten, W8 44 ∉ e.1 ∧ W8 61 ∉ e.1 ∧ types.plainPeerURL e.2 := by
    intro e he
    obtain ⟨es, h1, h2⟩ := List.mem_flatten.1 he
    exact hok es (List.mem_of_mem_take h1) e h2
  ihave %Hwf := ownSlice_wf $$ Hus
  by_cases hgt : sint.Z size < sint.Z us.len
  · simp only [hgt, _root_.decide_true, ↓reduceIte]
    try wp_auto
    rw [ite_eq_left (by refine ⟨?_, ?_, ?_⟩ <;> word)]
    try wp_auto
    icases (ownSlice_split_all size us (DFrac.own 1) _ ⟨hs, by omega⟩).1 $$ Hus with ⟨Hus, -⟩
    rw [← List.map_take]
    wp_apply wp_Join _ _ (DFrac.own 1) go!"," $$ [$Hus] as -
    · ipureintro; exact hlen
    try wp_auto
    rw [hfl]
    wp_apply wp_NewURLsMap (ess.take (sint.nat size)).flatten hok' (by rw [← hfl]; omega) as %mp %M -
    try wp_auto
    iapply HΦ $$ Hc
  · simp only [hgt, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    rw [show ms.map (·.peerURLsMap') = (ms.take (sint.nat size)).map (·.peerURLsMap') by
      rw [List.take_of_length_le (by word)]]
    wp_apply wp_Join _ _ (DFrac.own 1) go!"," $$ [$Hus] as -
    · ipureintro; exact hlen
    try wp_auto
    rw [hfl]
    wp_apply wp_NewURLsMap (ess.take (sint.nat size)).flatten hok' (by rw [← hfl]; omega) as %mp %M -
    try wp_auto
    iapply HΦ $$ Hc
end proof

end v3discovery
end EtcdGrove
end Perennial
