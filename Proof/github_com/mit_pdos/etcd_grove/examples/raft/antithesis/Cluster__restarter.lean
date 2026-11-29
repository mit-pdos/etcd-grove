/-
Lean-first (no Rocq counterpart). #33 parity B2: the proof of
`Spec/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/Cluster__restarter.lean`, over its callees'
specs: while the run goes on, a kill (`inKill`, an input `inputOkB2` admits with restarts on) to a
node at random, then `restart` on every node, in `c.nodes`' order (each its record `nodeROB2`); the
restarter's resources (`restarterOwn`) and thread token are the loop's invariant.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster__restarter
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster__restart
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster__deliver
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster__pick
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster__running
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessReportB2
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.RangeRo

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]

theorem Cluster.restarter.wp_proof (wp_running : Cluster.running.specB2 (GF := GF) (hG := hG))
    (wp_pick : Cluster.pick.specB2 (GF := GF) (hG := hG))
    (wp_deliver : Cluster.deliver.specB2 (GF := GF) (hG := hG))
    (wp_restart : Cluster.restart.spec (GF := GF) (hG := hG)) :
    Cluster.restarter.spec (GF := GF) (hG := hG) := by
  intro _ c γ Q
  wp_start as ⟨#Hc, Hown, Htok, %Hres⟩
  ihave #Hc' := Hc
  iunfold antClusterB2 at Hc'
  icases Hc' with ⟨%cfg, %r, %ns, %stop, #Hcfg, %Hcok, %Hmode, #Hr, #Hrec, #Hro, #Hnodes, -⟩
  ihave #Hro0 := Hro
  iunfold clusterRO at Hro0
  icases Hro0 with ⟨%nsl, %ivl, #Hns, #Hnsl, %HN, -⟩
  have hN : γ.R.N = ns.length := by rw [Hmode.2.1, HN]
  ihave Hcf := Hcfg
  iStructNamed Hcf
  wp_auto
  ihave IH : iprop("c" ∷ c_ptr ↦ c ∗ "Hown" ∷ restarterOwn c γ Q ∗ "Htok" ∷ threadTok)
    $$ [c Hown Htok]
  · iframe
  wp_for IH
  wp_apply wp_running c γ $$ [$Hpkg $Hc] as %b -
  wp_if_destruct
  · try wp_auto
    wp_apply wp_pick c γ $$ [$Hpkg $Hc] as %n ⟨%j, #Hn⟩
    try wp_auto
    wp_apply wp_deliver c γ n j _ $$ [$Hpkg $Hc $Hn]
    · iunfold inputOkB2
      iright; iright; iright
      ipureintro; exact ⟨rfl, Hres⟩
    try wp_auto
    wp_apply wp_running c γ $$ [$Hpkg $Hc] as %b2 -
    cases b2
    · try wp_auto
      wp_for_post
      iapply HΦ
      iframe
    · try wp_auto
      ihave %Hlen := ownSlice_len _ _ _ $$ Hnsl
      ihave Hinv : (∃ (k : Nat), "i" ∷ i_ptr ↦ W64 k ∗ "Hown" ∷ restarterOwn c γ Q ∗
          "Htok" ∷ threadTok ∗ "n" ∷ (∃ v : Loc, n_ptr ↦ v) ∗ "%Hk" ∷ ⌜k ≤ ns.length⌝ : IProp GF)
          $$ [i Hown Htok n]
      · iexists 0
        iframe
        isplitl [n]
        · iexists _; iframe
        ipureintro; omega
      wp_for Hinv
      by_cases hk : k < ns.length
      · have hc : sint.Z (W64 (k : Int)) < sint.Z nsl.len := by word
        simp only [decide_eq_true hc, ↓reduceIte]
        wp_auto
        have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
        simp only [h0, hc, _root_.and_self, ↓reduceIte]
        have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
        obtain ⟨x, hx⟩ : ∃ x, ns[k]? = some x := ⟨_, List.getElem?_eq_getElem hk⟩
        wp_apply (wp_load_slice_index nsl (sint.Z (W64 (k : Int))) ns DFrac.discard x h0) $$ [Hnsl] as -
        · iframe Hnsl; ipureintro; rw [hsk]; exact hx
        icases n with ⟨%v, n⟩
        try wp_auto
        have hi : k < γ.R.N := by omega
        ihave #Hx := nodeROB2_lookup c γ ns ⟨k, hi⟩ $$ Hnodes
        have hxi : ns[k]! = x := by simp [List.getElem!_eq_getElem?_getD, hx]
        simp only [hxi] at *
        wp_apply wp_restart c γ x ⟨k, hi⟩ ns Q $$ [$Hpkg $Hc $Hx $Hro $Hown $Htok] as ⟨Hown, Htok⟩
        · ipureintro; exact hx
        iapply wp_for_post_do
        wp_auto
        iframe
        iexists (k + 1)
        have hw : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by word
        rw [hw]
        iframe
        isplitl [n]
        · iexists _; iframe
        ipureintro; omega
      · have hc : ¬ sint.Z (W64 (k : Int)) < sint.Z nsl.len := by word
        simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
        try wp_auto
        wp_for_post
        isplitl [HΦ]
        · iexact HΦ
        isplitl [c]
        · iexact c
        iframe
  · wp_if_destruct
    · try wp_auto
      iapply HΦ
      iframe
    · exfalso; cases b <;> simp_all

end proof

end AntHarness
end EtcdGrove
end Perennial
