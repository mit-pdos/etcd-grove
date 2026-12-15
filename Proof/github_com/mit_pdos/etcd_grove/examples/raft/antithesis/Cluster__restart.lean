/-
Lean-first (no Rocq counterpart). #33 parity B2: the proof of
`Spec/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/Cluster__restart.lean`, over its callees'
specs: under the `mu` lock, a node `j` that is down has its state and its old slot's receipt
deposited (`downInvB2`, `slotRcpt`); `nodesWg.Add(1)` makes a slot with the restarter's thread token
(`sync.tokJoin`), which the restarter lends out against the receipt (`sync.tokJoin.lend`); the new
`run` goroutine (`Cluster.run.specB2`) runs on the lent token, with the node's state, half of the
restarter's exit shares (`nodeExitB2`) and the lent slot (`nodeDoneB2`); `go` gives the restarter a
fresh token.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster__restart
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster__run
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessReportB2
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Spec.sync.WaitGroup__Add

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section lemmas
variable {GF : BundledGFunctors}

/-- **A deposit taken out of a `[∗list]` over the nodes guarded by `ds`** (the `down` flags of
`downInvB2`): node `j`'s, its flag cleared. -/
theorem bigSepL_down_take {N : Nat} (P : Fin N → IProp GF) (ds : List Bool) (j : Fin N)
    (hj : ds[j.val]! = true) :
    ([∗list] k ∈ List.finRange N, if ds[k.val]! then P k else iprop(emp)) ⊢
      P j ∗ [∗list] k ∈ List.finRange N, if (ds.set j.val false)[k.val]! then P k else iprop(emp) := by
  refine (BigSepL.bigSepL_lookup_acc_impl (i := j.val) (x := j) (by simp)).trans ?_
  simp only [hj, ↓reduceIte]
  iintro ⟨Hj, Hr⟩
  iframe Hj
  iapply Hr
  · imodintro
    iintro %k %y %hk %hne H
    have hy : y.val = k := by
      rcases List.getElem?_eq_some_iff.1 hk with ⟨hk1, hk2⟩
      rw [← hk2]; simp
    have hne' : j.val ≠ y.val := by omega
    have : (ds.set j.val false)[y.val]! = ds[y.val]! := by
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne hne']
    rw [this]
    iexact H
  · have : (ds.set j.val false)[j.val]! = false := by
      by_cases hl : j.val < ds.length
      · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl]
      · simp [hl] at hj
    simp only [this]
    iempintro

theorem fin_lt_of_le {N m : Nat} (j : Fin N) (h1 : N = m) (h2 : m ≤ 5) : j.val < 5 := by
  have := j.isLt; omega

end lemmas

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]

theorem Cluster.restart.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_Add : sync.WaitGroup.Add.spec (GF := GF) (hG := hG))
    (wp_run : Cluster.run.specB2 (GF := GF) (hG := hG)) :
    Cluster.restart.spec (GF := GF) (hG := hG) := by
  intro _ c γ n j ns Q
  wp_start as ⟨#Hc, #Hn, #Hro, %Hj, Hown, Htok⟩
  ihave %Hdr := antClusterB2_drainB2 c γ $$ Hc
  ihave #Hc' := Hc
  iunfold antClusterB2 at Hc'
  icases Hc' with ⟨%cfg, %r, %ns', %stop, -, -, %Hmode, -, -, #Hro', -, -, -, -, #Hmu, -⟩
  ihave #Hro0 := Hro
  iunfold clusterRO at Hro0 Hro'
  icases Hro0 with ⟨%nsl, %ivl, #Hns, #Hnsl, %HN, #Hmd, -, -⟩
  icases Hro' with ⟨%nsl', %ivl', #Hns', #Hnsl', %HN', -, -, -⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ Hns Hns'
  subst e1
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ Hnsl Hnsl'
  subst e2
  ihave #Hn' := Hn
  iunfold nodeROB2 at Hn'
  icases Hn' with ⟨%ch, %d, #Hnc, #Hid, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock $$ [$Hsync $Hmu] as ⟨Hlocked, Hinv⟩
  iunfold downInvB2 at Hinv
  icases Hinv with ⟨%dsl, %ds, Hdown, Hds, %Hdsl, Hbig⟩
  ihave %Hl := ownSlice_len $$ Hds
  have hjN : j.val < 5 := by
    have h3 : uint.nat γ.mode.Nodes' ≤ 5 := by rcases Hmode.1.1 with h | h <;> rw [h] <;> decide
    exact fin_lt_of_le j Hmode.2.1 h3
  have hidx : sint.Z (AntSim.nodeId j - W64 1) = j.val := by
    unfold AntSim.nodeId; word
  have hjl : j.val < ds.length := by rw [Hdsl.1]; exact j.isLt
  try wp_auto
  rw [hidx]
  have hjz : (j.val : Int) < sint.Z dsl.len := by
    have h1 := Hl.1; have h2 := Hl.2
    have : (ds.length : Int) = sint.Z dsl.len := by rw [h1]; word
    omega
  rw [if_pos ⟨by omega, hjz⟩]
  wp_apply wp_load_slice_index dsl (j.val : Int) ds (DFrac.own 1) ds[j.val]! (by omega) $$ [Hds] as Hds
  · iframe Hds; ipureintro
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjl]
  cases Hif : ds[j.val]!
  rotate_left
  · icases bigSepL_down_take (fun k => iprop((∃ v : AntSim.NodeView, nodeOwnB2 c γ k ns[k.val]! v .down) ∗
        slotRcpt γ)) ds j Hif $$ Hbig with ⟨⟨⟨%v, Hnode⟩, Hrc⟩, Hbig⟩
    try wp_auto
    rw [hidx]
    rw [if_pos ⟨by omega, hjz⟩]
    wp_apply wp_store_slice_index dsl (j.val : Int) ds false $$ [Hds] as Hds
    · iframe Hds; ipureintro; omega
    try wp_auto
    iunfold restarterOwn at Hown
    icases Hown with ⟨%k, %P, %q, %qp, Had, Hw, Hex, %Hq⟩
    icases nodeExitB2_split c γ q.half q.half $$ [Hex] with ⟨Hex1, Hex2⟩
    · rw [Qp.half_add_half]; iexact Hex
    wp_apply (sync.tokJoin.WaitGroup.wp_Add_of wp_Add (nodeExitB2 c γ q.half) antNodesN (slotRcpt γ)
      (c.[H.Cluster, go!"nodesWg"]) k P) $$ [$Hsync $Had $Htok] as ⟨Had, Hdone⟩
    imod sync.tokJoin.lend antNodesN (slotRcpt γ) _ _ ⊤ (fun _ _ => CoPset.mem_full)
      $$ [Hdone Hrc] with ⟨Hdone, Htok2⟩
    · iframe Hdone Hrc
    try wp_auto
    have hn : ns[j.val]! = n := by simp [List.getElem!_eq_getElem?_getD, Hj]
    rw [hn]
    ihave Hdone : nodeDoneB2 (GF := GF) c γ q.half $$ [Hdone]
    · iunfold nodeDoneB2; iexact Hdone
    wp_apply wp_fork_tok_self $$ [Hnode Hex2 Hdone Htok2] as Htok
    · iunfold nodeExitB2 at Hex2
      icases Hex2 with ⟨Hl2, Hn2⟩
      wp_apply wp_run c γ n j ns v q.half $$ [$Hpkg $Hc $Hn $Hro $Hnode $Hn2 $Hl2 $Htok2 $Hdone] as Htok
      · ipureintro; exact ⟨Hj, Hdr⟩
      iframe Htok
      ipureintro; simp [val.isPanic]
    try wp_auto
    wp_apply wp_Unlock _ _ (downInvB2 c γ ns) $$ [$Hsync $Hmu $Hlocked Hdown Hds Hbig]
    · iunfold downInvB2
      iexists dsl, ds.set j.val false
      rw [show ((j.val : Int)).toNat = j.val by omega]
      iframe Hdown Hds Hbig
      ipureintro
      refine ⟨by rw [List.length_set]; exact Hdsl.1, fun hr b hb => ?_⟩
      rcases List.mem_or_eq_of_mem_set hb with hb | hb
      · exact Hdsl.2 hr b hb
      · exact hb
    try wp_auto
    iapply HΦ
    iframe Htok
    iunfold restarterOwn
    iexists k + 1, iprop(P ∗ nodeExitB2 c γ q.half), q.half, qp + q.half
    iframe Had Hex1
    isplitl [Hw]
    · iintro ⟨HP, He⟩
      ihave He0 := Hw $$ HP
      iapply nodeExitB2_join c γ qp q.half
      iframe He0 He
    ipureintro
    rw [← Hq]
    apply Subtype.ext
    simp only [Qp.val_add, Qp.val_half]
    grind
  · try wp_auto
    wp_apply wp_Unlock _ _ (downInvB2 c γ ns) $$ [$Hsync $Hmu $Hlocked Hdown Hds Hbig]
    · iunfold downInvB2
      iexists dsl, ds
      iframe Hdown Hds Hbig
      ipureintro; exact Hdsl
    try wp_auto
    iapply HΦ
    iframe Hown Htok

end proof

end AntHarness
end EtcdGrove
end Perennial
