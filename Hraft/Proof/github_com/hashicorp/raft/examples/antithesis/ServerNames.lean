/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `antithesis.ServerNames`'s proof.
-/
module

public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.ServerNames
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.ServerID
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Name

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace hraft_ant

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.Assumptions]

set_option goose.wp.extras true

theorem ServerNames.wp_proof (wp_ServerID : hraftnet.ServerID.spec (GF := GF))
    (wp_Name : tracer.Name.spec (GF := GF)) : ServerNames.spec (GF := GF) := by
  intro v D
  wp_start as #Hr
  iunfold hraft_ant.deployRepr at Hr
  icases Hr with ⟨#Hk, -⟩
  iunfold hraft_dist.deployRepr at Hk
  icases Hk with ⟨#Hsv, -⟩
  ihave %Hsl := ownSlice_len $$ Hsv
  simp only [List.length_map] at Hsl
  ihave #Hh : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet $$ []
  · iPkgInit
  ihave #Ht : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer $$ []
  · iPkgInit
  ihave Hnil := ownSlice_nil (V := GoString) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := GoString) (GF := GF)
  wp_auto
  have hlen : (hraft_ant.serverNames D).length = D.cluster.ns := by simp [hraft_ant.serverNames]
  ihave IH : iprop(∃ (i : w64) (osl : GoSlice),
      "i" ∷ i_ptr ↦ i ∗ "ns" ∷ ns_ptr ↦ osl ∗
      "Hns" ∷ osl ↦* (hraft_ant.serverNames D).take (uint.nat i - 1) ∗
      "Hcap" ∷ ownSliceCap GoString osl (DFrac.own 1) ∗
      "%Hi" ∷ ⌜1 ≤ uint.nat i ∧ uint.nat i ≤ D.cluster.ns + 1⌝) $$ [i ns Hnil Hcap]
  · iexists _, _
    iframe
    rw [show uint.nat (W64 1) - 1 = 0 from rfl, List.take_zero]
    isplitl [Hnil]
    · iexact Hnil
    isplitl [Hcap]
    · iexact Hcap
    ipureintro
    constructor <;> word
  wp_for IH
  obtain ⟨hi1, hi2⟩ := Hi
  wp_if_destruct
  · have hlt : uint.nat i - 1 < D.cluster.ns := by
      have : uint.nat i ≤ D.cluster.servers.length := by rw [Hsl.1]; word
      show uint.nat i - 1 < D.cluster.servers.length
      omega
    wp_apply wp_ServerID
    try wp_auto
    wp_apply wp_Name
    try wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    wp_apply wp_slice_append $$ [Hns Hcap Hsl1] as %s1 ⟨Hs1, Hcap1, -⟩
    · iframe
    try wp_auto
    wp_for_post
    iframe
    iexists _, _
    iframe
    have hnext : (hraft_ant.serverNames D).take (uint.nat (i + W64 1) - 1) =
        (hraft_ant.serverNames D).take (uint.nat i - 1) ++
          [EtcdGrove.HraftTrace.nameV (github_com.hashicorp.raft.examples.hraftnet.sidOf i)] := by
      rw [show uint.nat (i + W64 1) - 1 = (uint.nat i - 1) + 1 by word, List.take_add_one]
      congr 1
      have h' : (hraft_ant.serverNames D)[uint.nat i - 1]? =
          some (EtcdGrove.HraftTrace.nameV (github_com.hashicorp.raft.examples.hraftnet.sidOf i)) := by
        simp only [hraft_ant.serverNames, List.getElem?_map, List.getElem?_range hlt, Option.map_some]
        congr 3
        word
      rw [h']; rfl
    rw [hnext]
    iframe
    ipureintro
    constructor <;> word
  · have hni : uint.nat i - 1 = D.cluster.ns := by
      have : ¬ uint.nat i ≤ D.cluster.servers.length := by rw [Hsl.1]; word
      show uint.nat i - 1 = D.cluster.servers.length
      have := hi2; unfold hraft_dist.Deployment.ns at this
      omega
    rw [hni, ← hlen, List.take_length]
    try wp_auto
    iapply HΦ
    iexact Hns

end proof

end github_com.hashicorp.raft.examples.antithesis

end Perennial
