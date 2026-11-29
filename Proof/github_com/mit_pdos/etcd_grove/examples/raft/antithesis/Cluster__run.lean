/-
Lean-first (no Rocq counterpart). #33 parity B1: the proof of
`Spec/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/Cluster__run.lean`, over its callees'
specs: `n.start()` (the node drained by `boot`, so its cause cell `nil`: idle), the ticker made (the
configuration's tick positive), then a loop whose invariant is node `j` between inputs
(`nodeOwn … .idle`, whose `dead` field is `false`: the loop's condition holds), over a `select` of
three cases:
- the stop channel closed (a broadcast): the ticker stopped, `nodesWg.Done()` with the node's right
  to report and its network adders' share (`nodeExit`), return;
- a tick: `n.tick()` (drained by `tick`: idle again);
- an input from `n.in`'s bag (`inputOk`): `c.handle(n, inp)`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster__run
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster__handle
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__start
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__tick
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessInput
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessPersist
public import Perennial.Spec.time.NewTicker
public import Perennial.Spec.time.Ticker__Stop
public import Perennial.Spec.sync.WaitGroup__Done
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.SpecsB2
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.RunDeathB2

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

/-- A node goroutine's `dead` field, `false` at every phase (no kill in B1's mask), taken out and
put back. -/
theorem nodeOwn_dead (c : Loc) (γ : AntNames) (j : Fin γ.R.N) (n : Loc) (v : AntSim.NodeView)
    (ph : Phase) :
    nodeOwn (GF := GF) c γ j n v ph ⊢
      n.[H.node, go!"dead"] ↦ false ∗ (n.[H.node, go!"dead"] ↦ false -∗ nodeOwn c γ j n v ph) := by
  unfold nodeOwn nodeMemB1 emitOk
  iintro ⟨%d, %rn, %ms, %hsl, %cl, %csl, %role, %applied, #Hd,
    ⟨%mhs, %rhs, Hit, Hmhs, Hrhs, Hwr, Hinf, Happs, Happl, Hres, Hwip, Haip, Hcfs, Hcb, Hdead, Hfuse⟩,
    Hrest⟩
  iframe Hdead
  iintro Hdead
  iexists d, rn, ms, hsl, cl, csl, role, applied
  iframe Hd Hrest
  iexists mhs, rhs
  iframe

/-- A node goroutine's right to report, out of its state (at the stop: `nodeExit`). -/
theorem nodeOwn_live (c : Loc) (γ : AntNames) (j : Fin γ.R.N) (n : Loc) (v : AntSim.NodeView)
    (ph : Phase) :
    nodeOwn (GF := GF) c γ j n v ph ⊢ nodeLive γ j := by
  unfold nodeOwn
  iintro ⟨%d, %rn, %ms, %hsl, %cl, %csl, %role, %applied, -, -, -, -, -, -, -, -, -, -, Hl, -⟩
  iexact Hl

theorem Cluster.run.wp_proof
    (wp_NewTicker : time.NewTicker.spec (GF := GF) (hG := hG))
    (wp_TStop : time.Ticker.Stop.spec (GF := GF) (hG := hG))
    (wp_Done : sync.WaitGroup.Done.spec (GF := GF) (hG := hG))
    (wp_start : node.start.spec (GF := GF) (hG := hG))
    (wp_tick : node.tick.spec (GF := GF) (hG := hG))
    (wp_handle : Cluster.handle.spec (GF := GF) (hG := hG)) :
    Cluster.run.spec (GF := GF) (hG := hG) := by
  intro _ c γ n j v q
  wp_start as ⟨#Hc, #Hn, Hown, Had, Htok, Hdone, %Hb1⟩
  ihave #Hc' := Hc
  iunfold antCluster at Hc'
  icases Hc' with ⟨%cfg, %r, %ns, %stop, #Hcfg, %Hcok, %Hmode, #Hr, #Hrec, #Hro, #Hnodes, #Hstop, #Hbc,
    #Hnj, #Hmu, #Hinv, %Hfits, #Hpm⟩
  ihave #Hn' := Hn
  iunfold nodeRO at Hn'
  icases Hn' with ⟨%ch, %d, #Hnc, #Hid, #Hname, #Hin, #Hbag, #Hd, #Hlog⟩
  ihave #Hsch := ownBroadcastChan_is_chan _ _ _ _ $$ Hbc
  ihave #Htpkg : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave Hcf := Hcfg
  iStructNamed Hcf
  wp_auto
  wp_apply wp_start c γ n j v q $$ [$Hpkg $Hc $Hn $Hown $Had $Htok] as %v0 ⟨Hown, Had, Htok, %Hby⟩
  · ipureintro; exact Hb1
  ihave Hown := nodeOwn_drained_idle c γ j n v0 (by rw [Hby]; decide) $$ Hown
  (try wp_auto)
  wp_apply wp_NewTicker as %t %tch %γt #Ht
  · ipureintro; exact Hcok
  ihave #Ht' := Ht
  iunfold time.isTicker at Ht'
  icases Ht' with ⟨#HtC, #HtI, #HtR, #Htbag⟩
  (try wp_auto)
  ihave IH : iprop(∃ v : AntSim.NodeView, nodeOwn c γ j n v .idle ∗ netAdder c γ q ∗ threadTok ∗
      sync.join.ownDone (c.[H.Cluster, go!"nodesWg"]) (nodeExit c γ j q)) $$ [Hown Had Htok Hdone]
  · iexists v0; iframe Hown Had Htok Hdone
  wp_for_core
  icases IH with ⟨%v, Hown, Had, Htok, Hdone⟩
  icases nodeOwn_dead c γ j n v .idle $$ Hown with ⟨Hdead, Hown⟩
  wp_auto_lc 1
  irename Hlc1 => Hlc0
  cleanup_bool_decide
  wp_auto_lc 1
  irename Hlc0 => Hlc2
  ihave Hown := Hown $$ Hdead
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- the run stops
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, stop, γ.stopCh
    isplit
    · ipureintro; rfl
    isplit
    · iexact Hsch
    iapply broadcast_chan_receive $$ Hbc
    iintro -
    (try wp_auto)
    wp_apply wp_TStop t $$ []
    · iexists tch, γt; iexact Ht
    (try wp_auto)
    ihave Hl := nodeOwn_live c γ j n v .idle $$ Hown
    wp_apply (sync.join.WaitGroup.wp_Done_of wp_Done (nodeExit c γ j q) _) $$ [$Hsync $Hdone Hl Had]
    · iunfold nodeExit; iframe Hl Had
    (try wp_auto)
    wp_for_post
    iapply HΦ; iexact Htok
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- a tick
    simp only [chan.blockingClausePre]
    iexists time.Time, inferInstance, inferInstance, inferInstance, inferInstance, tch, γt
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply is_bag_is_chan $$ Htbag
    iapply bag_recv_au $$ [$Hlc1 $Hlc2] Htbag
    inext
    iintro %tm0 -
    (try wp_auto)
    wp_apply wp_tick c γ n j v q $$ [$Hpkg $Hc $Hn $Hown $Had $Htok] as %v' ⟨Hown, Had, Htok, %Hby'⟩
    · ipureintro; exact Hb1
    ihave Hown := nodeOwn_drained_idle c γ j n v' (by rw [Hby']; decide) $$ Hown
    ihave IH : iprop(∃ v : AntSim.NodeView, nodeOwn c γ j n v .idle ∗ netAdder c γ q ∗ threadTok ∗
        sync.join.ownDone (c.[H.Cluster, go!"nodesWg"]) (nodeExit c γ j q)) $$ [Hown Had Htok Hdone]
    · iexists v'; iframe Hown Had Htok Hdone
    (try wp_auto)
    wp_for_post
    iframe
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- an input
    simp only [chan.blockingClausePre]
    iexists H.input, inferInstance, inferInstance, inferInstance, inferInstance, ch, γ.inCh j
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply is_bag_is_chan $$ Hbag
    iapply bag_recv_au $$ [$Hlc1 $Hlc2] Hbag
    inext
    iintro %inp Hinp
    (try wp_auto)
    wp_apply wp_handle c γ n j v inp q $$ [$Hpkg $Hc $Hn $Hown $Hinp $Had $Htok] as %v' ⟨Hown, Had, Htok⟩
    · ipureintro; exact Hb1
    ihave IH : iprop(∃ v : AntSim.NodeView, nodeOwn c γ j n v .idle ∗ netAdder c γ q ∗ threadTok ∗
        sync.join.ownDone (c.[H.Cluster, go!"nodesWg"]) (nodeExit c γ j q)) $$ [Hown Had Htok Hdone]
    · iexists v'; iframe Hown Had Htok Hdone
    (try wp_auto)
    wp_for_post
    iframe
  iapply BigAndL.bigAndL_nil.2
  itrivial

/-- **A deposit put into a `[∗list]` over the nodes guarded by `ds`** (`bigSepL_down_take`'s
converse): node `j`'s, its flag set. -/
theorem bigSepL_down_put {N : Nat} (P : Fin N → IProp GF) (ds : List Bool) (j : Fin N)
    (hj : ds[j.val]! = false) (hl : j.val < ds.length) :
    P j ∗ ([∗list] k ∈ List.finRange N, if ds[k.val]! then P k else iprop(emp)) ⊢
      [∗list] k ∈ List.finRange N, if (ds.set j.val true)[k.val]! then P k else iprop(emp) := by
  iintro ⟨Hj, Hb⟩
  ihave ⟨-, Hr⟩ := (BigSepL.bigSepL_lookup_acc_impl (Φ := fun _ k => if ds[k.val]! then P k else iprop(emp))
    (i := j.val) (x := j) (by simp)) $$ Hb
  iapply Hr
  · imodintro
    iintro %k %y %hk %hne H
    have hy : y.val = k := by
      rcases List.getElem?_eq_some_iff.1 hk with ⟨hk1, hk2⟩
      rw [← hk2]; simp
    have hne' : j.val ≠ y.val := by omega
    have : (ds.set j.val true)[y.val]! = ds[y.val]! := by
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne hne']
    rw [this]
    iexact H
  · have : (ds.set j.val true)[j.val]! = true := by
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl]
    simp only [this, ↓reduceIte]
    iexact Hj

/-- **Under B2** (`Cluster.run.specB2`): B1's loop over `nodeOwnB2 … .idle`, its condition the kill
flag; at both exits the goroutine refills its lent `nodesWg` slot with its own thread token
(`sync.tokJoin.unlend`, the slot's receipt `slotRcpt` back) and calls `nodesWg.Done()` with the exit
shares, which gives a token back; on the death path, the ticker stopped, the node's state left for the
restarter (`nodeOwnB2_vacate`) in the `mu` lock with the receipt (`down[j] = true`). -/
theorem Cluster.run.wp_proofB2
    (wp_NewTicker : time.NewTicker.spec (GF := GF) (hG := hG))
    (wp_TStop : time.Ticker.Stop.spec (GF := GF) (hG := hG))
    (wp_Done : sync.WaitGroup.Done.spec (GF := GF) (hG := hG))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_start : node.start.specB2 (GF := GF) (hG := hG))
    (wp_tick : node.tick.specB2 (GF := GF) (hG := hG))
    (wp_handle : Cluster.handle.specB2 (GF := GF) (hG := hG))
    (h_vu : view_update.law (GF := GF))
    (h_vac : rawNode_vacate.law (GF := GF) (hG := hG)) (h_rso : raftState_open_rn.law (GF := GF) (hG := hG))
    (h_tle : rnTermLB_le.law (GF := GF) (hG := hG)) :
    Cluster.run.specB2 (GF := GF) (hG := hG) := by
  intro _ c γ n j ns v q
  wp_start as ⟨#Hc, #Hn, #Hro, %Hj, Hown, Had, Hl, Htok, Hdone, %Hb2⟩
  ihave #Hc' := Hc
  iunfold antClusterB2 at Hc'
  icases Hc' with ⟨%cfg, %r, %ns', %stop, #Hcfg, %Hcok, %Hmode, #Hr, #Hrec, #Hro', #Hnodes, #Hstop, #Hbc,
    #Hnj, #Hmu, -⟩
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
  icases Hn' with ⟨%ch, %d, #Hnc, #Hid, #Hname, #Hin, #Hbag, #Hd, #Hlog⟩
  ihave #Hsch := ownBroadcastChan_is_chan _ _ _ _ $$ Hbc
  ihave #Htpkg : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave Hcf := Hcfg
  iStructNamed Hcf
  ihave Hex : nodeExitB2 c γ q $$ [Hl Had]
  · iunfold nodeExitB2; iframe Hl Had
  wp_auto
  wp_apply wp_start c γ n j v q $$ [$Hpkg $Hc $Hn $Hown $Hex $Htok] as %v0 ⟨Hown, Hex, Htok, %Hby⟩
  · ipureintro; exact Hb2
  ihave Hown := nodeOwnB2_drained_idle c γ j n v0 (by rw [Hby]; decide) $$ Hown
  (try wp_auto)
  wp_apply wp_NewTicker as %t %tch %γt #Ht
  · ipureintro; exact Hcok
  ihave #Ht' := Ht
  iunfold time.isTicker at Ht'
  icases Ht' with ⟨#HtC, #HtI, #HtR, #Htbag⟩
  (try wp_auto)
  ihave IH : iprop(∃ v : AntSim.NodeView, nodeOwnB2 c γ j n v .idle ∗ nodeExitB2 c γ q ∗ threadTok ∗
      nodeDoneB2 c γ q) $$ [Hown Hex Htok Hdone]
  · iexists v0; iframe Hown Hex Htok Hdone
  wp_for_core
  icases IH with ⟨%v, Hown, Hex, Htok, Hdone⟩
  icases nodeOwnB2_dead c γ j n v .idle $$ Hown with ⟨%dead, Hdead, Hown⟩
  wp_auto_lc 1
  irename Hlc1 => Hlc0
  cases dead
  · simp only [Bool.not_false, Bool.not_true]
    cleanup_bool_decide
    wp_auto_lc 1
    irename Hlc0 => Hlc2
    ihave Hown := Hown $$ Hdead
    wp_apply_core chan.wp_select_blocking
    iapply BigAndL.bigAndL_cons.2
    isplit
    · -- the run stops
      simp only [chan.blockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, stop, γ.stopCh
      isplit
      · ipureintro; rfl
      isplit
      · iexact Hsch
      iapply broadcast_chan_receive $$ Hbc
      iintro -
      (try wp_auto)
      wp_apply wp_TStop t $$ []
      · iexists tch, γt; iexact Ht
      (try wp_auto)
      iunfold nodeDoneB2 at Hdone
      imod sync.tokJoin.unlend antNodesN (slotRcpt γ) _ _ ⊤ (fun _ _ => CoPset.mem_full)
        $$ [Hdone Htok] with ⟨Hdone, -⟩
      · iframe Hdone Htok
      wp_apply (sync.tokJoin.WaitGroup.wp_Done_of wp_Done antNodesN (slotRcpt γ) _ (nodeExitB2 c γ q))
        $$ [$Hsync $Hdone $Hex] as Htok
      (try wp_auto)
      wp_for_post
      iapply HΦ; iexact Htok
    iapply BigAndL.bigAndL_cons.2
    isplit
    · -- a tick
      simp only [chan.blockingClausePre]
      iexists time.Time, inferInstance, inferInstance, inferInstance, inferInstance, tch, γt
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply is_bag_is_chan $$ Htbag
      iapply bag_recv_au $$ [$Hlc1 $Hlc2] Htbag
      inext
      iintro %tm0 -
      (try wp_auto)
      wp_apply wp_tick c γ n j v q $$ [$Hpkg $Hc $Hn $Hown $Hex $Htok] as %v' ⟨Hown, Hex, Htok, %Hby'⟩
      · ipureintro; exact Hb2
      ihave Hown := nodeOwnB2_drained_idle c γ j n v' (by rw [Hby']; decide) $$ Hown
      ihave IH : iprop(∃ v : AntSim.NodeView, nodeOwnB2 c γ j n v .idle ∗ nodeExitB2 c γ q ∗ threadTok ∗
          nodeDoneB2 c γ q) $$ [Hown Hex Htok Hdone]
      · iexists v'; iframe Hown Hex Htok Hdone
      (try wp_auto)
      wp_for_post
      iframe
    iapply BigAndL.bigAndL_cons.2
    isplit
    · -- an input
      simp only [chan.blockingClausePre]
      iexists H.input, inferInstance, inferInstance, inferInstance, inferInstance, ch, γ.inCh j
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply is_bag_is_chan $$ Hbag
      iapply bag_recv_au $$ [$Hlc1 $Hlc2] Hbag
      inext
      iintro %inp Hinp
      (try wp_auto)
      wp_apply wp_handle c γ n j v inp q $$ [$Hpkg $Hc $Hn $Hown $Hinp $Hex $Htok] as %v' ⟨Hown, Hex, Htok⟩
      · ipureintro; exact Hb2
      ihave IH : iprop(∃ v : AntSim.NodeView, nodeOwnB2 c γ j n v .idle ∗ nodeExitB2 c γ q ∗ threadTok ∗
          nodeDoneB2 c γ q) $$ [Hown Hex Htok Hdone]
      · iexists v'; iframe Hown Hex Htok Hdone
      (try wp_auto)
      wp_for_post
      iframe
    iapply BigAndL.bigAndL_nil.2
    itrivial
  · simp only [Bool.not_false, Bool.not_true]
    cleanup_bool_decide
    try wp_auto
    wp_apply wp_TStop t $$ []
    · iexists tch, γt; iexact Ht
    try wp_auto
    -- the node's state, for the restarter
    iunfold nodeExitB2 at Hex
    icases Hex with ⟨Hl, Had⟩
    iapply (wp_ncfupd _ _ (by rfl))
    unfold ncfupd
    iintro Hnc
    imod nodeOwnB2_vacate h_vu h_vac h_rso h_tle c γ j n v q $$ [Hc Hl Hnc Hown Hdead] with ⟨Hnc, Hl, Hdown, %Hre⟩
    · iframe Hc Hl Hnc; iapply Hown; iexact Hdead
    imodintro
    iframe Hnc
    iunfold nodeDoneB2 at Hdone
    imod sync.tokJoin.unlend antNodesN (slotRcpt γ) _ _ ⊤ (fun _ _ => CoPset.mem_full)
      $$ [Hdone Htok] with ⟨Hdone, Hrc⟩
    · iframe Hdone Htok
    wp_apply wp_Lock $$ [$Hsync $Hmu] as ⟨Hlocked, Hinv⟩
    iunfold downInvB2 at Hinv
    icases Hinv with ⟨%dsl, %ds, Hdn, Hds, %Hdsl, Hbig⟩
    ihave %Hlen := ownSlice_len $$ Hds
    have hjN : j.val < 5 := by
      have h3 : uint.nat γ.mode.Nodes' ≤ 5 := by rcases Hmode.1.1 with h | h <;> rw [h] <;> decide
      exact Nat.lt_of_lt_of_le (by rw [← Hmode.2.1]; exact j.isLt) h3
    have hidx : sint.Z (AntSim.nodeId j - W64 1) = j.val := by
      unfold AntSim.nodeId; word
    have hjl : j.val < ds.length := by rw [Hdsl.1]; exact j.isLt
    have hjz : (j.val : Int) < sint.Z dsl.len := by
      have h1 := Hlen.1; have h2 := Hlen.2
      have : (ds.length : Int) = sint.Z dsl.len := by rw [h1]; word
      omega
    try wp_auto
    rw [hidx]
    rw [if_pos ⟨by omega, hjz⟩]
    wp_apply wp_store_slice_index dsl (j.val : Int) ds true $$ [Hds] as Hds
    · iframe Hds; ipureintro; omega
    try wp_auto
    rw [show ((j.val : Int)).toNat = j.val by omega]
    have hn : ns[j.val]! = n := by simp [List.getElem!_eq_getElem?_getD, Hj]
    have hR : γ.mode.Restarts' = false → ∀ b ∈ ds.set j.val true, b = false := by
      intro h; rw [Hre] at h; cases h
    have hlen : (ds.set j.val true).length = γ.R.N := by rw [List.length_set]; exact Hdsl.1
    cases Hif : ds[j.val]!
    · ihave Hbig := bigSepL_down_put (fun k => iprop((∃ v : AntSim.NodeView, nodeOwnB2 c γ k ns[k.val]! v .down) ∗
          slotRcpt γ)) ds j Hif hjl $$ [Hdown Hrc Hbig]
      · iframe Hbig
        rw [hn]
        iframe Hrc
        iexists _; iexact Hdown
      wp_apply wp_Unlock _ (downInvB2 c γ ns) $$ [$Hsync $Hmu $Hlocked Hdn Hds Hbig]
      · iunfold downInvB2
        iexists dsl, ds.set j.val true
        iframe Hdn Hds Hbig
        ipureintro; exact ⟨hlen, hR⟩
      try wp_auto
      wp_apply (sync.tokJoin.WaitGroup.wp_Done_of wp_Done antNodesN (slotRcpt γ) _ (nodeExitB2 c γ q))
        $$ [$Hsync $Hdone Hl Had] as Htok
      · iunfold nodeExitB2; iframe Hl Had
      try wp_auto
      iapply HΦ; iexact Htok
    · have hset : ds.set j.val true = ds := by
        rw [← Hif]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjl]
      rw [hset]
      wp_apply wp_Unlock _ (downInvB2 c γ ns) $$ [$Hsync $Hmu $Hlocked Hdn Hds Hbig]
      · iunfold downInvB2
        iexists dsl, ds
        iframe Hdn Hds Hbig
        ipureintro; exact Hdsl
      try wp_auto
      wp_apply (sync.tokJoin.WaitGroup.wp_Done_of wp_Done antNodesN (slotRcpt γ) _ (nodeExitB2 c γ q))
        $$ [$Hsync $Hdone Hl Had] as Htok
      · iunfold nodeExitB2; iframe Hl Had
      try wp_auto
      iapply HΦ; iexact Htok

end proof

end AntHarness
end EtcdGrove
end Perennial
