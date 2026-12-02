/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `antithesis.WellFormed`'s proof.
-/
module

public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.WellFormed
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.WellFormed
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.scw.AddrOk
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.Deployment__Addrs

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

theorem WellFormed.wp_proof (wp_WF : hraftnet.WellFormed.spec (GF := GF))
    (wp_AddrOk : github_com.mit_pdos.etcd_grove.examples.lib.scw.AddrOk.spec (GF := GF)) (wp_Addrs : hraftnet.Deployment.Addrs.spec (GF := GF)) :
    WellFormed.spec (GF := GF) := by
  intro v D
  wp_start as #Hr
  iunfold hraft_ant.deployRepr at Hr
  icases Hr with ⟨#Hk, %Hc⟩
  obtain ⟨hc, hp⟩ := Hc
  ihave #Hk0 := Hk
  iunfold hraft_dist.deployRepr at Hk0
  icases Hk0 with ⟨#Hsv, #Hcl⟩
  ihave %Hsl := ownSlice_len $$ Hsv
  ihave #Hh : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_WF v.Cluster' D.cluster $$ [Hk]
  · iexact Hk
  try wp_auto
  by_cases hwf : D.cluster.WF
  · rw [decide_eq_true hwf]
    try wp_auto
    wp_if_destruct
    · rw [decide_eq_false (show ¬ wellFormed D from fun h => by
          have h2 := h.2.1
          simp only [List.length_map] at Hsl
          unfold hraft_dist.Deployment.ns at h2
          word)]
      iapply HΦ; itrivial
    · have hlen3 := Hif
      wp_apply wp_AddrOk
      try wp_auto
      rw [hc]
      cases hok : Net.addrOk D.collector
      · try wp_auto
        rw [decide_eq_false (show ¬ wellFormed D from fun h => by rw [h.2.2.1] at hok; cases hok)]
        iapply HΦ; itrivial
      · try wp_auto
        rw [github_com.hashicorp.raft.examples.hraftnet.Deployment.TypeAssumptions.ptr_Addrs_unfold.method_unfold]
        try wp_auto
        wp_apply wp_Addrs v.Cluster' D.cluster $$ [Hk] as %sl Hsl2
        · iexact Hk
        try wp_auto
        ihave %Hlen := ownSlice_len $$ Hsl2
        ihave IH : iprop(∃ (n : w64) (y : GoString),
            "i" ∷ i_ptr ↦ n ∗ "a" ∷ a_ptr ↦ y ∗ "Hsl2" ∷ sl ↦* D.cluster.addrs ∗
            "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z sl.len ∧ D.collector ∉ D.cluster.addrs.take (sint.nat n)⌝)
            $$ [i a Hsl2]
        · iexists _, _
          iframe
          ipureintro
          refine ⟨by word, by word, by rw [show sint.nat (W64 0) = 0 from rfl]; simp⟩
        wp_for IH
        obtain ⟨hn0, hn1, hnot⟩ := Hn
        wp_if_destruct
        · have Hlt : sint.nat n < D.cluster.addrs.length := by rw [Hlen.1]; word
          obtain ⟨z, Hz⟩ : ∃ z, D.cluster.addrs[sint.nat n]? = some z := ⟨_, List.getElem?_eq_getElem Hlt⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len from ⟨hn0, Hif⟩))]
          wp_apply wp_load_slice_index sl (sint.Z n) D.cluster.addrs (DFrac.own 1) z hn0 $$ [$Hsl2] as Hsl2
          · ipureintro; exact Hz
          try wp_auto
          rw [hc]
          wp_if_destruct
          · wp_for_post
            try wp_auto
            rw [decide_eq_false (show ¬ wellFormed D from fun h => h.2.2.2 (List.mem_of_getElem? Hz))]
            iapply HΦ; itrivial
          · wp_for_post
            iframe
            iexists _, _
            iframe
            ipureintro
            refine ⟨by word, by word, ?_⟩
            rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word, List.take_add_one, Hz]
            simp only [Option.toList_some, List.mem_append, List.mem_singleton, not_or]
            exact ⟨hnot, fun h => Hif h.symm⟩
        · have hnx : sint.nat n = D.cluster.addrs.length := by rw [Hlen.1]; word
          rw [hnx, List.take_length] at hnot
          try wp_auto
          rw [decide_eq_true (show wellFormed D from ⟨hwf, by
              have h2 := hlen3
              simp only [List.length_map] at Hsl
              unfold hraft_dist.Deployment.ns
              word, hok, hnot⟩)]
          iapply HΦ; itrivial
  · rw [decide_eq_false hwf]
    try wp_auto
    rw [decide_eq_false (show ¬ wellFormed D from fun h => hwf h.1)]
    iapply HΦ; itrivial

end proof

end github_com.hashicorp.raft.examples.antithesis

end Perennial
