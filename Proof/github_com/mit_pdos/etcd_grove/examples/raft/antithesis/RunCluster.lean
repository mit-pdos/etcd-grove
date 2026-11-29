/-
Lean-first (no Rocq counterpart). #33 parity B2: the proof of `RunCluster.specB2`
(`Spec/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/RunCluster.lean`), over its callees' B2
specs, as B1's was (removed 2026-11-28; its shared definitions in `RunClusterBase.lean`) but:

- the run's configuration of a mode within B2's mask (`runCfgOfB2`), its invariant `antInvB2` over the
  Sim's initial state (`AntSim.antSim_initD`, `antInvB2_alloc`), the run's liveness (`liveR`, the whole
  share split as the network's adders are: `nodeExitB2`), the `mu` lock's `downInvB2` (no node down);
- `nodesWg` a thread-token join (`sync.tokJoin`, receipts `slotRcpt`: the authority `lendR_alloc`, the
  lending law `slotLendLaw` at `K = 5`); each node's `go c.run(n)`: `Add(1)` with `RunCluster`'s
  token, the slot lent with the node's receipt (`tokJoin.lend`), the goroutine run on the lent token
  (`wp_fork_tok_self`: `RunCluster` gets a fresh one), with the node's state `nodeOwnB2 … .down`
  (`nodeMade_ownB2`, the fresh arm) and the lent slot (`nodeDoneB2`);
- the restarter (with restarts) spawned with the join's adder and the shares left (`restarterOwn`,
  `Q = 1`), which `behWg.Wait()` gives back (without restarts `RunCluster` keeps them in `behWg`'s
  proposition); batching and async storage off (`DrainB2`, `InScope`);
- the stop: `nodesWg.Wait()` gives every goroutine's exit shares, joined with the restarter's into the
  whole liveness and the network's adders (`exits_join`, `qh_qs`), which close the invariant
  (`antInvB2_close`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster__campaigner
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster__proposer
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster__reader
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster__run
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster__spawn
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster__transferer
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.RunCluster
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster__restarter
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Name
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessReportB2
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.AntStorageStart
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.RunClusterBase
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.RunClusterLendB2
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.InitD
public import Perennial.Spec.time.Sleep
public import Perennial.Spec.sync.WaitGroup__Add
public import Perennial.Spec.sync.WaitGroup__Wait

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

attribute [-instance] pure_wp_slice_for_range

/-! ## The run's configuration under B2 -/

section cfg
variable [GooseExts]

/-- **The run's configuration of a mode drawn within B2's mask** (`ModeRun`'s `R`; `runCfgOf`'s). -/
def runCfgOfB2 (m : H.Mode) (h : InScope b2Scope m) : AntSim.RunCfg where
  N := uint.nat m.Nodes'
  K := uint.nat m.Voters'
  boot := m.Boot'
  k := fun _ => modeK m
  md := scopeMd b2Scope m
  drv := modeDrv m
  hK := by
    have h3 : uint.nat (W64 3) = 3 := rfl
    have h5 : uint.nat (W64 5) = 5 := rfl
    obtain ⟨hN, hV, -⟩ := h
    rcases hV with hV | ⟨-, hN', hV⟩
    · rw [hV]; rcases hN with hN | hN <;> rw [hN] <;> omega
    · rw [hV, hN']; omega
  hKpar := fun _ => by
    have h3 : uint.nat (W64 3) = 3 := rfl
    have h5 : uint.nat (W64 5) = 5 := rfl
    obtain ⟨hN, hV, -⟩ := h
    rcases hV with hV | ⟨-, -, hV⟩
    · rw [hV]; rcases hN with hN | hN <;> rw [hN] <;> omega
    · rw [hV]; omega
  hpv := fun _ _ => rfl

theorem modeRun_runCfgOfB2 (m : H.Mode) (h : InScope b2Scope m) :
    ModeRun b2Scope m (runCfgOfB2 m h) :=
  ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩

/-- A mode within B2's mask: `1 ≤ Voters ≤ Nodes ≤ 5`. -/
theorem inScope_b2_sizes {m : H.Mode} (h : InScope b2Scope m) :
    1 ≤ uint.Z m.Voters' ∧ uint.Z m.Voters' ≤ uint.Z m.Nodes' ∧ uint.Z m.Nodes' ≤ 5 := by
  obtain ⟨hN, hV, -⟩ := h
  rcases hV with hV | ⟨-, hN5, hV3⟩
  · rw [hV]; rcases hN with hN | hN <;> rw [hN] <;> decide
  · rw [hN5, hV3]; decide

/-- The shares of the first `i + 1` node goroutines (`qh (j + 1)` for `j ≤ i`). -/
def qs : Nat → Qp
  | 0 => qh 1
  | n + 1 => qs n + qh (n + 2)

/-- What is left after `i + 1` nodes and their shares make the whole. -/
theorem qh_qs : ∀ i : Nat, qh (i + 1) + qs i = 1
  | 0 => by
    show qh 1 + qh 1 = 1
    rw [qh_succ 0]; rfl
  | i + 1 => by
    have h1 := congrArg Subtype.val (qh_succ (i + 1))
    have h2 := congrArg Subtype.val (qh_qs i)
    apply Subtype.ext
    show (qh (i + 2)).val + ((qs i).val + (qh (i + 2)).val) = (1 : Qp).val
    simp only [Qp.val_add] at h1 h2
    grind

theorem map_fst_getElem? {A B : Type} [Inhabited A] [Inhabited B] (l : List (A × B)) (i : Nat)
    (hi : i < l.length) : (l.map Prod.fst)[i]? = some (l[i]!).1 := by
  rw [List.getElem?_map, List.getElem?_eq_getElem hi, getElem!_pos l i hi]
  rfl

end cfg

section made
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [AntStor GF]

/-- **A made node, in the run, under B2** (`nodeMade_own`'s): its read-only record (the channel a bag
of `inputOkB2` inputs) and its goroutine's state before `start`, down and fresh, at the fresh view
and the empty disk. -/
theorem nodeMade_ownB2 (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (n : Loc) :
    ⊢ nodeMade (GF := GF) c n j.val (γ.inCh j) -∗ viewFrag γ.toAntNames j (viewInit γ.R) -∗
      nodeDownRaft γ.toAntNames j ={⊤}=∗ nodeROB2 c γ n j ∗ nodeOwnB2 c γ j n (viewInit γ.R) .down := by
  iintro Hm Hv Hdr
  iunfold nodeMade at Hm
  icases Hm with ⟨%ch, %d, #Hc, #Hid, #Hname, #Hin, #Hich, Hoch, #Hd, #Hlog, Hdisk, Hmem, Hrn, Hst,
    Hrole, Hhs, Hcause, Happ, Hconf⟩
  imod start_bag (V := H.input) (inputOkB2 γ j) (ChanState.Buffered []) ch (γ.inCh j) trivial
    $$ Hich Hoch with #Hbag
  iunfold nodeMemB1 at Hmem
  icases Hmem with ⟨%mhs, %rhs, Hit, Hmhs, Hrhs, Hwr, Hinf, Happs, Happl, Hres, Hwip, Haip, Hcfs, Hcb,
    Hk⟩
  imodintro
  isplitr
  · iunfold nodeROB2
    iexists ch, d
    iframe Hc Hin Hbag Hd Hlog
    rw [show AntSim.nodeId j = W64 ((j.val : Int) + 1) from rfl]
    isplitr
    · iexact Hid
    iexact Hname
  · unfold nodeOwnB2 nodeOwnB2H nodeOwnB2HD
    iexists false, d, null, null, null, null, null, zero_val GoString, W64 0, W64 0,
      (⟨W64 0, W64 0, W64 0, []⟩ : AntSim.DurW)
    dsimp only
    iframe Hd Hrn Hst Hrole Hhs Hcause Happ Hconf Hv Hdisk
    isplitl [Hk]
    · iunfold killOwn; iunfold emitOk at Hk; iexact Hk
    isplitr
    · ipureintro; exact ⟨viewInit_normal γ.R, Or.inl rfl, fun _ => ⟨rfl, rfl⟩⟩
    isplitl [Hit Hmhs Hrhs Hwr Hinf Happs Happl Hres Hwip Haip Hcfs Hcb]
    · iunfold nodeFieldsB2
      iexists W64 0, mhs, rhs, null, null, slice.nil, slice.nil, slice.nil, false, false, W64 0, W64 0
      iframe Hit Hmhs Hrhs Hwr Hinf Happs Happl Hres Hwip Haip Hcfs Hcb
    ileft
    iframe Hdr
    ipureintro; exact ⟨viewInit_fresh γ.R, rfl, rfl, rfl⟩

/-- **The first `i + 1` node goroutines' exit shares, joined** (`qs i`). -/
theorem exits_join (c : Loc) (γ : AntNamesB2) : ∀ i : Nat, i < γ.R.N →
    ([∗list] j ∈ (List.finRange γ.R.N).take (i + 1), nodeExitB2 (GF := GF) c γ (qh (j.val + 1))) ⊢
      nodeExitB2 c γ (qs i)
  | 0, hi => by
    rw [finRange_take_succ 0 hi]
    simp only [List.take_zero, List.nil_append]
    rw [show qs 0 = qh 1 from rfl]
    iintro H
    iapply (BigSepL.bigSepL_singleton).1 $$ H
  | i + 1, hi => by
    rw [finRange_take_succ (i + 1) hi]
    iintro H
    icases (BigSepL.bigSepL_snoc).1 $$ H with ⟨Hl, Hi⟩
    ihave Hl := exits_join c γ i (by omega) $$ Hl
    rw [show qs (i + 1) = qs i + qh (i + 2) from rfl]
    iapply nodeExitB2_join c γ (qs i) (qh (i + 2))
    iframe Hl Hi

/-- **The run's invariant under B2, allocated open** (`antInv_alloc`'s), at the Sim's initial state
(`AntSim.antSim_initD`). -/
theorem antInvB2_alloc (γ : AntNamesB2) (V : Fin γ.R.N → AntSim.NodeView) (G : AntSim.RaftFacts)
    (E : CoPset) (hV : ∀ j, AntSim.FreshView γ.R (V j) ∧ (V j).jobs = [] ∧ (V j).ajobs = [])
    (hB : AntSim.BootFacts γ.R G) (hL : AntSim.RaftLaws G) (hlogs : ∀ j, (V j).r.full ∈ G.logs) :
    ⊢ ghostVar (GF := GF) γ.strm (1 : Qp).half ([] : List AntCheck.Event) -∗
      ([∗list] j ∈ List.finRange γ.R.N, ghostVar (γ.view j) (1 : Qp).half (V j)) -∗
      monoListAuthOwn γ.sent 1 ([] : List Msg) -∗ monoListAuthOwn γ.xsent 1 ([] : List XMsg) -∗
      raftFactsOwn γ.raft.raftNames G ={E}=∗ inv antN (antInvB2 γ) := by
  iintro Hs Hv Ha Hxa #Hf
  obtain ⟨S, hP, hS, hG⟩ := AntSim.antSim_initD γ.R γ.dec V hV
  obtain ⟨hb, hcb, hchg⟩ := antRun_nil_bounds γ.R
  iapply inv_alloc antN E
  inext
  iunfold antInvB2
  ileft
  iunfold antOpenB2
  iexists [], S, V, [], [], G
  iframe Hs Hv Ha Hxa Hf
  ipureintro
  exact ⟨⟨hP, hS, hb, hcb, hchg⟩, hL, hG G hB, hlogs⟩

/-- **The run's end under B2** (`antInv_close`'s): the whole liveness closes the invariant. -/
theorem antInvB2_close (γ : AntNamesB2) :
    ⊢ inv antN (antInvB2 (GF := GF) γ) -∗ runLive γ 1 ={⊤}=∗
      ∃ evs : List AntCheck.Event, recDone γ.strm evs ∗
        ⌜AntCheck.Accepts γ.R.cfg evs ∧ AntCheck.Stream.Bounded evs ∧
          AntCheck.Stream.ConfBounded γ.R.cfg evs⌝ := by
  iintro #Hinv Hl
  iinv Hinv with >Hi Hclose
  iunfold antInvB2 at Hi
  icases Hi with (Hi | Hover)
  · iunfold antOpenB2 at Hi
    icases Hi with ⟨%evs, %S, %V, %net, %xnet, %G, Hs, -, -, -, %Hp, -⟩
    obtain ⟨⟨hP, -, hB, hC, -⟩, -⟩ := Hp
    imod Hclose $$ [Hl] with -
    · inext; iunfold antInvB2; iright; iexact Hl
    imodintro
    iexists evs
    unfold recDone recAuth
    iframe Hs
    ipureintro; exact ⟨hP.accepts, hB, hC⟩
  · iexfalso
    iapply runLive_excl γ 1 $$ [Hl Hover]
    iframe Hl Hover

end made

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

theorem RunCluster.wp_proofB2
    (wp_Name : Name.spec (GF := GF) (hG := hG))
    (wp_run : ∀ [AntStor GF], letI : StorageModel GF := antStorageModelNC
      Cluster.run.specB2 (GF := GF) (hG := hG))
    (wp_spawn : ∀ [AntStor GF], letI : StorageModel GF := antStorageModelNC
      Cluster.spawn.specB2 (GF := GF) (hG := hG))
    (wp_proposer : ∀ [AntStor GF], letI : StorageModel GF := antStorageModelNC
      Cluster.proposer.specB2 (GF := GF) (hG := hG))
    (wp_campaigner : ∀ [AntStor GF], letI : StorageModel GF := antStorageModelNC
      Cluster.campaigner.specB2 (GF := GF) (hG := hG))
    (wp_reader : ∀ [AntStor GF], letI : StorageModel GF := antStorageModelNC
      Cluster.reader.specB2 (GF := GF) (hG := hG))
    (wp_transferer : ∀ [AntStor GF], letI : StorageModel GF := antStorageModelNC
      Cluster.transferer.specB2 (GF := GF) (hG := hG))
    (wp_restarter : ∀ [AntStor GF], letI : StorageModel GF := antStorageModelNC
      Cluster.restarter.spec (GF := GF) (hG := hG))
    (wp_Sleep : time.Sleep.spec (GF := GF) (hG := hG))
    (wp_Add : sync.WaitGroup.Add.spec (GF := GF) (hG := hG))
    (wp_Wait : sync.WaitGroup.Wait.spec (GF := GF) (hG := hG)) :
    RunCluster.specB2 (GF := GF) (hG := hG) := by
  intro hTB Hfits cfg mode Hcok Hsc
  haveI : ThreadBoundLe GF (2 ^ 31) := ThreadBoundLe.weaken (2 ^ 31 - 5) (by omega)
  wp_start as Htok
  -- the storage registry (`node.start` registers its `bootStorage` there), the run's storage model
  imod ghost_map_alloc_empty (GF := GF) (K := Loc) (V := AntStorRecT) with ⟨%γreg, Hreg⟩
  letI : AntStor GF := ⟨γreg⟩
  imod inv_alloc antStorN ⊤ antStorInvBody $$ [Hreg] with #HstInv
  · inext
    iunfold antStorInvBody
    iexists ∅
    iframe Hreg
    iapply (BigSepM.bigSepM_empty).2; iempintro
  ihave #HstInv' : antStorInv (GF := GF) $$ []
  · iunfold antStorInv; iexact HstInv
  letI : StorageModel GF := antStorageModelNC
  have wp_run : Cluster.run.specB2 (GF := GF) (hG := hG) := wp_run
  have wp_spawn : Cluster.spawn.specB2 (GF := GF) (hG := hG) := wp_spawn
  have wp_proposer : Cluster.proposer.specB2 (GF := GF) (hG := hG) := wp_proposer
  have wp_campaigner : Cluster.campaigner.specB2 (GF := GF) (hG := hG) := wp_campaigner
  have wp_reader : Cluster.reader.specB2 (GF := GF) (hG := hG) := wp_reader
  have wp_transferer : Cluster.transferer.specB2 (GF := GF) (hG := hG) := wp_transferer
  have wp_restarter : Cluster.restarter.spec (GF := GF) (hG := hG) := wp_restarter
  ihave #Hsy : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  try wp_auto
  -- the stop channel, a broadcast
  wp_apply chan.wp_make1 (V := Unit) as %sc %γsc ⟨#Hsch, %_, Hsoc⟩
  imod alloc_broadcast_chan (E := ⊤) (iprop(True) : IProp GF) γsc sc $$ Hsch Hsoc with Hpend
  icases ownBroadcastChan_open _ _ _ _ $$ Hpend with ⟨%γbi, #Hbi, Hpend⟩
  ihave #Hunk := ownBroadcastChan_close sc γsc iprop(True) Broadcast.Unknown γbi $$ [$Hbi]
  ihave Hpend := ownBroadcastChan_close sc γsc iprop(True) Broadcast.Pending γbi $$ [$Hbi $Hpend]
  try wp_auto
  -- the recorder, at the empty stream
  iStructNamedPrefix «$v2» "R"
  iStructNamedPrefix «$r0» "C"
  generalize «$r0_ptr» = cl at *
  generalize «$v2_ptr» = rp at *
  iStructNamedPrefix mode "M"
  iStructNamedPrefix cfg "G"
  obtain ⟨HV1, HVN, HN5⟩ := inScope_b2_sizes Hsc
  generalize HR : runCfgOfB2 mode Hsc = R
  have HMR : ModeRun b2Scope mode R := HR ▸ modeRun_runCfgOfB2 mode Hsc
  imod antGhosts_alloc (GF := GF) (fun _ : Fin R.N => viewInit R) with
    ⟨%strm, %sent, %xsent, %rctx, %view, %live, Hs1, Hs2, Hvs, Hls, Hsa, Hxa, Hra⟩
  imod receipt_zero (GF := GF) with Hr0
  imod sync.init_Mutex (recLockInv strm rp) ⊤ _ $$ Rmu [Revents Hs2 Hr0] with #Hrec
  · inext
    iunfold recLockInv
    iexists slice.nil, []
    iframe Revents Hs2
    isplitr
    · iunfold AntCheck.eventsRO
      iexists []
      isplitr
      · iapply ownSlice_nil
      iapply (BigSepL2.bigSepL2_nil).2; iempintro
    isplitr
    · iapply ownSliceCap_nil
    iExactEq Hr0; simp
  ihave #HisRec : isRecorder strm rp $$ []
  · iunfold isRecorder; iexact Hrec
  ipersist Ccfg
  ipersist Cmode
  ipersist Crec
  ipersist Cstop
  ipersist MNodes
  ipersist MVoters
  ipersist MReads
  ipersist MTransfer
  ipersist MConfChanges
  ipersist MSnapshots
  ipersist MRestarts
  ipersist MBatch
  ipersist MAsync
  ipersist GSettle
  iclear R_ C_ M_ G_ MBoot MPreVote MCheckQuorum MStepDownOnRemoval MMaxInflightMsgs MMaxSizePerMsg
    MForward MMaxDeliveries MParallel MSplit MSnapStatus MAnchor GTick GPace GRestartPace
    GElectionPace GNoHoldVote
  -- the initial voters
  ihave IHv : iprop(∃ (k : w64) (sl : GoSlice),
      "i" ∷ i_ptr ↦ k ∗
      "CinitVoters" ∷ cl.[H.Cluster, go!"initVoters"] ↦ sl ∗
      "Hsl" ∷ sl ↦* ((List.range (uint.nat k - 1)).map fun j : Nat => W64 ((j : Int) + 1)) ∗
      "Hcap" ∷ ownSliceCap w64 sl (DFrac.own 1) ∗
      "%Hk" ∷ ⌜1 ≤ uint.Z k ∧ uint.Z k ≤ uint.Z mode.Voters' + 1⌝)
    $$ [i CinitVoters]
  · iexists W64 1, slice.nil
    iframe i CinitVoters
    rw [show uint.nat (W64 1) - 1 = 0 from rfl]
    isplitl []
    · simp only [List.range_zero, List.map_nil]; iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    ipureintro; constructor <;> word
  wp_for IHv
  wp_if_destruct
  · try wp_auto
    wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType go.uint64))))
      (Val (LiteralValueV _)))
    iapply wp_slice_literal (V := w64) (t := go.uint64) [k]
    wp_auto
    rw [show go.arrayLiteralSize
      [KeyedElement none (ElementExpression go.uint64 #k)] = 1 from rfl]
    isplitl []
    · ipureintro; rfl
    iintro %sl_ptr ⟨Htmp, -⟩
    wp_apply wp_slice_append (V := w64) (t := go.uint64) sl _ _ [k] (DFrac.own 1)
      $$ [Hsl Hcap Htmp] as %sl' ⟨Hsl', Hcap', -⟩
    · iframe
    try wp_auto
    wp_for_post
    iframe
    iexists k + W64 1, sl'
    have Hk1 : uint.nat (k + W64 1) - 1 = (uint.nat k - 1) + 1 := by word
    have HkW : W64 (((uint.nat k - 1 : Nat) : Int) + 1) = k := by word
    rw [Hk1, List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil]
    rw [HkW]
    iframe
    ipureintro; constructor <;> word
  have HkV : uint.nat k - 1 = uint.nat mode.Voters' := by word
  rw [HkV]
  try wp_auto
  imod ownSlice_persist sl _ _ $$ Hsl with #Hsl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ CinitVoters with #CinitVoters
  -- the nodes
  ihave IHn : iprop(∃ (k : w64) (nsl dsl : GoSlice) (ds : List (Loc × ChanNames)),
      "i" ∷ i_ptr ↦ k ∗
      "Cnodes" ∷ cl.[H.Cluster, go!"nodes"] ↦ nsl ∗ "Hnsl" ∷ nsl ↦* ds.map Prod.fst ∗
      "Hncap" ∷ ownSliceCap Loc nsl (DFrac.own 1) ∗
      "Cdown" ∷ cl.[H.Cluster, go!"down"] ↦ dsl ∗
      "Hdsl" ∷ dsl ↦* List.replicate ds.length false ∗ "Hdcap" ∷ ownSliceCap Bool dsl (DFrac.own 1) ∗
      "Hdone" ∷ ([∗list] j ↦ d ∈ ds, nodeMade cl d.1 j d.2) ∗
      "%Hk" ∷ ⌜1 ≤ uint.Z k ∧ uint.Z k ≤ uint.Z mode.Nodes' + 1 ∧ ds.length = uint.nat k - 1⌝)
    $$ [i Cnodes Cdown]
  · iexists W64 1, slice.nil, slice.nil, []
    iframe i Cnodes Cdown
    simp only [List.map_nil, List.length_nil, List.replicate_zero]
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    isplitl []
    · iapply (BigSepL.bigSepL_nil).2; iempintro
    ipureintro; refine ⟨by word, by word, rfl⟩
  wp_for IHn
  wp_if_destruct
  · try wp_auto
    wp_apply wp_Name
    wp_apply (chan.wp_make2 (V := H.input) (W64 1024)) as %ch %γch ⟨#Hich, %_, Hoch⟩
    · ipureintro; constructor <;> decide
    try wp_auto
    -- node `k`'s memory
    iStructNamedPrefix «$r0» "N"
    iStructNamedPrefix «$v4» "D"
    generalize «$r0_ptr» = nd at *
    ipersist Nc
    ipersist Nid
    ipersist Nname
    ipersist Nin'
    ipersist Ndisk
    imod inv_alloc antLogN ⊤ iprop(∃ k : w64, nd.[H.node, go!"autoLeft"] ↦ k) $$ [NautoLeft]
      with #Hlog
    · inext; iexists _; iexact NautoLeft
    imod hsRO_of_struct «$v0_ptr» (zero_val raftpb.HardState) (HardStateM.mk (W64 0) (W64 0) (W64 0))
      ⊤ rfl $$ [«$v0»] with #Hhs
    · iframe «$v0»
      repeat (isplitr; · iunfold cellRO; ileft; ipureintro; exact ⟨rfl, rfl⟩)
      iunfold cellRO; ileft; ipureintro; exact ⟨rfl, rfl⟩
    rw [show (0 : w64) = W64 0 from rfl]
    ihave Hmade : nodeMade cl nd ds.length γch $$
        [Nrn Nstore Nrole Nhs Ncause Napplied Nconf Nitems Nmhs Nrhs Nwrites Ninflight Napplies
          Napplying Nrestoring Nwip Naip Nconfs NconfBase Nfuse Ndead Hoch Dhs Dsnap Dents]
    · iunfold nodeMade
      iexists ch, «$v4_ptr»
      have HkW : W64 ((ds.length : Int) + 1) = k := by rw [Hk.2.2]; word
      rw [HkW]
      iframe Nc Nid Nname Nin' Hich Hoch Ndisk Hlog Nrn Nstore Nhs Ncause Napplied Nconf
      isplitl [Dhs Dsnap Dents]
      · iunfold diskOwn
        iexists «$v0_ptr», slice.nil
        iframe Dhs Dsnap Dents Hhs
        isplitl []
        · iunfold entsPts; iexists []
          isplitl []
          · iapply ownSlice_nil
          iapply (BigSepL2.bigSepL2_nil).2; iempintro
        iapply ownSliceCap_nil
      isplitl [Nitems Nmhs Nrhs Nwrites Ninflight Napplies Napplying Nrestoring Nwip Naip Nconfs NconfBase
          Nfuse Ndead]
      · iunfold nodeMemB1
        iexists null, null
        iframe Nitems Nmhs Nrhs Nwrites Ninflight Napplies Napplying Nrestoring Nwip Naip Nconfs NconfBase
        iunfold emitOk
        iframe Nfuse Ndead
      iexact Nrole
    wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType
      (go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node.ty)))))
      (Val (LiteralValueV _)))
    iapply wp_slice_literal (V := Loc)
      (t := go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node.ty) [nd]
    wp_auto
    rw [show go.arrayLiteralSize [KeyedElement none (ElementExpression
      (go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node.ty)
      #nd)] = 1 from rfl]
    isplitl []
    · ipureintro; rfl
    iintro %sl_ptr ⟨Htmp, -⟩
    wp_apply wp_slice_append (V := Loc)
        (t := go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node.ty)
        nsl _ _ [nd] (DFrac.own 1)
      $$ [Hnsl Hncap Htmp] as %nsl' ⟨Hnsl', Hncap', -⟩
    · iframe
    try wp_auto
    wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType go.bool))))
      (Val (LiteralValueV _)))
    iapply wp_slice_literal (V := Bool) (t := go.bool) [false]
    wp_auto
    rw [show go.arrayLiteralSize [KeyedElement none (ElementExpression go.bool #false)] = 1 from rfl]
    isplitl []
    · ipureintro; rfl
    iintro %bsl_ptr ⟨Htmp, -⟩
    wp_apply wp_slice_append (V := Bool) (t := go.bool) dsl _ _ [false] (DFrac.own 1)
      $$ [Hdsl Hdcap Htmp] as %dsl' ⟨Hdsl', Hdcap', -⟩
    · iframe
    try wp_auto
    wp_for_post
    iframe
    iexists k + W64 1, nsl', dsl', ds ++ [(nd, γch)]
    iframe
    simp only [List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_cons,
      List.length_nil, List.replicate_succ']
    iframe
    isplitl [Hmade]
    · iapply (BigSepL.bigSepL_singleton).2; simp only [Nat.zero_add]; iexact Hmade
    ipureintro
    refine ⟨by word, by word, ?_⟩
    rw [Hk.2.2]; word
  -- the nodes made
  have HkN : uint.nat k - 1 = R.N := by
    rw [HMR.1]
    have : ¬ uint.Z k ≤ uint.Z mode.Nodes' := by simpa using Hif
    word
  have Hdl : ds.length = R.N := by rw [Hk.2.2, HkN]
  try wp_auto
  imod ownSlice_persist nsl _ _ $$ Hnsl with #Hnsl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Cnodes with #Cnodes
  have HN5' : R.N ≤ 5 := by rw [HMR.1]; word
  have HN0 : 0 < R.N := by have := R.hK; omega
  have HDr : DrainB2 b2Scope mode := drainB2_of_inScope mode Hsc
  -- raft's cluster, the wait groups, the receipts' authority, the run's liveness
  imod antRaft_alloc (GF := GF) R Hfits with ⟨%γr, %Hγr, #Hcl, #Hrfit, #Hopsi, HU, #Hca, #Hrf, Hnds⟩
  obtain ⟨-, Hns, Htr, Hmd, Hbl, HreTr, HreCfg, HreMd, HreBoot, HrN, Hacks, Hwins, Hacks'⟩ := Hγr
  imod lendR_alloc (GF := GF) R.N ⊤ with ⟨%γl, #Hlend, Hrcs⟩
  imod dghostVar_alloc (GF := GF) () with ⟨%γlive, Hlive⟩
  imod sync.init_WaitGroup (antNodesN.@"wg") _ $$ CnodesWg with ⟨%γnw, Hnw1, Hnw2, Hnw3⟩
  imod sync.init_WaitGroup (sync.join.wgjN.@"wg") _ $$ CbehWg with ⟨%γbw, Hbw⟩
  imod sync.join.init _ γbw $$ Hbw with Hbadder
  imod sync.init_WaitGroup (antNetN.@"wg") _ $$ CnetWg with ⟨%γwg, Hwg⟩
  imod nj_init antNetN _ γwg ⊤ $$ Hwg with ⟨%γnj, Had⟩
  icases njAdder_isNetJoin antNetN _ γnj 1 $$ Had with ⟨Had, #Hnj⟩
  -- the run's names
  haveI : Inhabited ChanNames := ⟨γsc⟩
  let γ : AntNamesB2 := ⟨⟨R, fun _ _ => none, b2Scope, mode, γr, strm, view, live, sent, xsent, rctx, γnj,
    fun j => (ds[j.val]!).2, γsc⟩, γlive, γl⟩
  have HγR : γ.R = R := rfl
  ihave #Hlaw : sync.tokJoin.lendLawCtr (GF := GF) antNodesN (slotRcpt γ) $$ []
  · unfold slotRcpt; iapply slotLendLaw γl R.N HN5'; iexact Hlend
  imod sync.tokJoin.initCtr antNodesN (slotRcpt γ) _ γnw ⊤ $$ [Hnw1 Hnw2 Hnw3] with Hnadder
  · iframe Hnw1 Hnw2 Hnw3 Hlaw
  icases (BigSepL.bigSepL_sep_eqv).1 $$ Hvs with ⟨HvA, HvB⟩
  obtain ⟨hB, hL⟩ := bootFacts0_ok R
  imod antInvB2_alloc γ (fun _ => viewInit R) (bootFacts0 R) ⊤ (fun _ => ⟨viewInit_fresh R, rfl, rfl⟩)
    hB hL (fun _ => by rw [viewInit_full]; simp [bootFacts0]) $$ Hs1 HvA Hsa Hxa Hrf with #Hinv
  ihave #Hpm := propMinter_intro (GF := GF) γ.toAntNames HreMd $$ Hcl Hopsi
  ihave #Hrdm : rdMinter (GF := GF) γ.toAntNames $$ []
  · iunfold rdMinter
    imodintro
    iintro H1
    iapply isCluster_rdMint (GF := GF) γr antRaftN ⊤ (fun _ _ => CoPset.mem_full) $$ Hcl H1
  -- the `down` lock: no node down
  imod sync.init_Mutex (downInvB2 cl γ (ds.map Prod.fst)) ⊤ _ $$ Cmu [Cdown Hdsl] with #Hmu
  · inext
    iunfold downInvB2
    iexists dsl, List.replicate ds.length false
    iframe Cdown Hdsl
    isplitr
    · ipureintro
      refine ⟨by rw [List.length_replicate, Hdl], fun _ b hb => (List.eq_of_mem_replicate hb)⟩
    have hrep : ∀ j : Fin γ.R.N, (List.replicate ds.length false)[j.val]! = false := by
      intro j; rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    simp only [hrep, Bool.false_eq_true, ite_false]
    iapply (BigSepL.bigSepL_emp).2; iempintro
  -- each node's record and state before `start`
  ihave Hdone := bigSepL_finRange_of ds (fun j d => nodeMade (GF := GF) cl d.1 j d.2) R.N Hdl $$ Hdone
  ihave Hall := (BigSepL.bigSepL_sep_eqv_symm).1 $$ [Hdone HvB]
  · iframe Hdone HvB
  ihave Hall := (BigSepL.bigSepL_sep_eqv_symm).1 $$ [Hall Hnds]
  · iframe Hall Hnds
  ihave Hall : iprop([∗list] j ∈ List.finRange R.N,
      |={⊤}=> nodeROB2 (GF := GF) cl γ (ds[j.val]!).1 j ∗ nodeOwnB2 cl γ j (ds[j.val]!).1 (viewInit R) .down)
    $$ [Hall]
  · iapply BigSepL.bigSepL_impl $$ Hall
    iintro !> %k %j %_ ⟨⟨Hm, Hv⟩, ⟨Hvac, Hrs⟩⟩
    iapply nodeMade_ownB2 cl γ j ((ds[j.val]!).1) $$ Hm [Hv] [Hvac Hrs]
    · iunfold viewFrag; iexact Hv
    · iunfold nodeDownRaft
      iframe Hvac Hrs Hca
      isplitr
      · iexists antRaftN; iframe Hcl Hrfit
      ipureintro; exact ⟨Hns, Htr, Hmd, Hbl, HreTr, HreCfg, HreMd, HreBoot, HrN⟩
  imod bigSepL_fupd ⊤ _ (List.finRange R.N) $$ Hall with Hall
  icases (BigSepL.bigSepL_sep_eqv).1 $$ Hall with ⟨#HRO, HOwn⟩
  ihave Hrcs : iprop([∗list] _j ∈ List.finRange R.N, slotRcpt (GF := GF) γ) $$ [Hrcs]
  · unfold slotRcpt; iexact Hrcs
  ihave HOwn := (BigSepL.bigSepL_sep_eqv_symm).1 $$ [HOwn Hrcs]
  · iframe HOwn Hrcs
  have Hns' : ∀ j : Fin R.N, (ds.map Prod.fst)[j.val]! = (ds[j.val]!).1 :=
    fun j => map_fst_getElem! ds j.val (by rw [Hdl]; exact j.isLt)
  ihave #Hcro : clusterRO (GF := GF) cl (ds.map Prod.fst) mode $$ []
  · iunfold clusterRO
    iexists nsl, sl
    iframe Cnodes Hnsl Cmode CinitVoters Hsl
    ipureintro; rw [List.length_map, Hdl, HMR.1]
  ihave #Hc : antClusterB2 cl γ $$ []
  · iunfold antClusterB2
    iexists cfg, rp, ds.map Prod.fst, sc
    iframe Ccfg Crec Cstop Hunk Hnj Hmu Hinv Hpm Hrdm HstInv' HisRec Hcro
    isplitr
    · ipureintro; exact Hcok
    isplitr
    · ipureintro; exact ⟨Hsc, HMR⟩
    isplitr
    · iapply BigSepL.bigSepL_impl $$ HRO
      iintro !> %k %j %_ H
      rw [Hns' j]
      iexact H
    isplitr
    · ipureintro; exact Hfits
    isplitr
    · ipureintro; exact ⟨Hacks, Hwins, Hacks', HreBoot, HrN, HreTr, HreMd⟩
    isplitr
    · iunfold raftStaticB2
      iframe Hca
      isplitr
      · iexists antRaftN; iframe Hcl Hrfit
      ipureintro; exact ⟨Hns, Htr, Hmd, Hbl, HreCfg⟩
    ipureintro; exact HDr
  -- the node goroutines, each on its lent slot's token
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ c with #c
  ihave Hnadder := sync.tokJoin.ownAdder_wand
    ([∗list] j ∈ (List.finRange R.N).take 0, nodeExitB2 cl γ (qh (j.val + 1))) _ _ _ _ _ $$ [] Hnadder
  · iintro -; simp only [List.take_zero]; iapply (BigSepL.bigSepL_nil).2; iempintro
  ihave Hex : nodeExitB2 (GF := GF) cl γ (qh 0) $$ [Hlive Had]
  · rw [show qh 0 = 1 from rfl]
    iunfold nodeExitB2; iunfold runLive; iunfold netAdder; iframe Hlive Had
  wp_apply (wp_slice_for_range_ro (V := Loc) _ nsl (ds.map Prod.fst) DFrac.discard _
    (fun i => iprop(threadTok ∗ (∃ x : Loc, n_ptr ↦ x) ∗
      sync.tokJoin.ownAdder antNodesN (slotRcpt γ) (cl.[H.Cluster, go!"nodesWg"]) i
        ([∗list] j ∈ (List.finRange R.N).take i, nodeExitB2 cl γ (qh (j.val + 1))) ∗
      nodeExitB2 cl γ (qh i) ∗
      [∗list] j ∈ (List.finRange R.N).drop i,
        nodeOwnB2 cl γ j (ds[j.val]!).1 (viewInit R) .down ∗ slotRcpt γ)))
    $$ Hnsl [Htok n Hnadder Hex HOwn]
  · iframe Htok Hnadder Hex
    isplitl [n]
    · iexists _; iexact n
    simp only [List.drop_zero]
    iexact HOwn
  · iintro !> %i %x %hx ⟨Htk, ⟨%x0, Hn⟩, Hadder, Hq, HO⟩ #Hs
    have hi : i < R.N := by
      have := (List.getElem?_eq_some_iff.1 hx).1; simpa [Hdl] using this
    have hxe : x = (ds[i]!).1 := by
      rw [← map_fst_getElem! ds i (by rw [Hdl]; exact hi)]
      rw [getElem!_pos _ i (by simpa [Hdl] using hi)]
      exact ((List.getElem?_eq_some_iff.1 hx).2).symm
    subst hxe
    rw [finRange_drop_cons i hi]
    icases (BigSepL.bigSepL_cons).1 $$ HO with ⟨⟨HOi, Hrc⟩, HO⟩
    ihave #HRi : nodeROB2 cl γ (ds[i]!).1 ⟨i, hi⟩ $$ []
    · iapply (BigSepL.bigSepL_lookup (Φ := fun _ (j : Fin R.N) => nodeROB2 (GF := GF) cl γ (ds[j.val]!).1 j)
        (finRange_getElem? (⟨i, hi⟩ : Fin R.N))) $$ HRO
    try wp_auto
    rw [← qh_succ i]
    icases nodeExitB2_split cl γ (qh (i + 1)) (qh (i + 1)) $$ Hq with ⟨Hq1, Hq2⟩
    wp_apply (sync.tokJoin.WaitGroup.wp_Add_of wp_Add (nodeExitB2 cl γ (qh (i + 1))) antNodesN (slotRcpt γ)
      (cl.[H.Cluster, go!"nodesWg"]) i _) $$ [$Hsy $Hadder $Htk] as ⟨Hadder, Hdn⟩
    imod sync.tokJoin.lend antNodesN (slotRcpt γ) _ _ ⊤ (fun _ _ => CoPset.mem_full)
      $$ [Hdn Hrc] with ⟨Hdn, Htok2⟩
    · iframe Hdn Hrc
    ihave Hdn : nodeDoneB2 (GF := GF) cl γ (qh (i + 1)) $$ [Hdn]
    · iunfold nodeDoneB2; iexact Hdn
    try wp_auto
    wp_apply wp_fork_tok_self $$ [HOi Hq1 Hdn Htok2] as Htk
    · iunfold nodeExitB2 at Hq1
      icases Hq1 with ⟨Hl1, Hn1⟩
      wp_apply (wp_run cl γ ((ds[i]!).1) ⟨i, hi⟩ (ds.map Prod.fst) (viewInit R) (qh (i + 1)))
        $$ [$Hpkg $Hc $HRi $Hcro $HOi $Hn1 $Hl1 $Htok2 $Hdn] as Htt
      · ipureintro; exact ⟨map_fst_getElem? ds i (by rw [Hdl]; exact hi), HDr⟩
      iframe Htt; ipureintro; simp [val.isPanic]
    try wp_auto
    iframe Hs Htk HO
    isplitr
    · ipureintro; rfl
    isplitl [Hn]
    · iexists _; iexact Hn
    iframe Hq2
    iapply sync.tokJoin.ownAdder_wand $$ [] Hadder
    iintro ⟨Hp, He⟩
    rw [finRange_take_succ i hi]
    iapply (BigSepL.bigSepL_snoc).2
    iframe Hp He
  iintro ⟨Htok, -, Hnadder, Hq, -⟩ #-
  rw [List.length_map, Hdl, List.take_of_length_le (by simp)]
  -- the restarter's resources: the join's adder, the shares left
  ihave Hro : restarterOwn (GF := GF) cl γ 1 $$ [Hnadder Hq]
  · iunfold restarterOwn
    iexists R.N, iprop([∗list] j ∈ List.finRange R.N, nodeExitB2 cl γ (qh (j.val + 1))), qh R.N,
      qs (R.N - 1)
    iframe Hnadder Hq
    isplitr
    · iintro HP
      iapply exits_join cl γ (R.N - 1) (by rw [HγR]; omega)
      rw [Nat.sub_add_cancel HN0, List.take_of_length_le (by simp [HγR])]
      iexact HP
    ipureintro
    have := qh_qs (R.N - 1)
    rwa [Nat.sub_add_cancel HN0] at this
  try wp_auto
  -- the behaviours
  wp_apply (wp_spawn cl (methods (go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster.ty) go!"proposer" #cl) (W32 0)
      iprop(True) iprop(True) (by decide)) $$ [$Hpkg $Hbadder $Htok] as ⟨Hbadder, Htok⟩
  · iintro Htt
    wp_apply wp_proposer cl γ $$ [$Hpkg $Hc $Htt] as Htt
    iframe Htt; ipureintro; rfl
  try wp_auto
  wp_apply (wp_spawn cl (methods (go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster.ty) go!"campaigner" #cl)
      (W32 0 + W32 1) _ iprop(True) (by decide)) $$ [$Hpkg $Hbadder $Htok] as ⟨Hbadder, Htok⟩
  · iintro Htt
    wp_apply wp_campaigner cl γ $$ [$Hpkg $Hc $Htt] as Htt
    iframe Htt; ipureintro; rfl
  ihave Hbeh : iprop(∃ k : w32, sync.join.ownAdder (cl.[H.Cluster, go!"behWg"]) k iprop(True) ∗
      ⌜uint.Z k ≤ 2⌝) $$ [Hbadder]
  · iexists _
    isplitl [Hbadder]
    · iapply sync.join.ownAdder_wand $$ [] Hbadder; iintro -; itrivial
    ipureintro; decide
  try wp_auto
  -- with reads, the reader (its contexts: none handed out yet)
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ threadTok ∗ ∃ k : w32,
      sync.join.ownAdder (cl.[H.Cluster, go!"behWg"]) k iprop(True) ∗ ⌜uint.Z k ≤ 3⌝)))
    $$ [Htok Hbeh Hra HU]
  · icases Hbeh with ⟨%k, Hbeh, %Hk⟩
    cases Hif : mode.Reads'
    rotate_left
    · try wp_auto
      wp_apply (wp_spawn cl (methods (go.GoType.PointerType
          github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster.ty) go!"reader" #cl)
          k _ iprop(True) (by word)) $$ [$Hpkg $Hbeh $Htok Hra HU] as ⟨Hbeh, Htok⟩
      · iintro Htt
        wp_apply wp_reader cl γ $$ [$Hpkg $Hc $Htt Hra HU] as Htt
        · iunfold readerOwn
          rw [show uint.nat (W64 1) - 1 = 0 from rfl]
          isplitl [Hra HU]
          · isplitl [Hra]
            · iExactEq Hra; rfl
            isplitl [HU]
            · iExactEq HU; rfl
            iexists antRaftN; iexact Hcl
          ipureintro; exact Hif
        iframe Htt; ipureintro; rfl
      try wp_auto
      iframe Htok
      isplitr
      · ipureintro; rfl
      iexists _
      isplitl [Hbeh]
      · iapply sync.join.ownAdder_wand $$ [] Hbeh; iintro -; itrivial
      ipureintro; word
    · try wp_auto
      iframe Htok
      isplitr
      · ipureintro; rfl
      iexists k
      iframe Hbeh
      ipureintro; word
  iintro %v ⟨%hv, Htok, Hbeh⟩
  subst hv
  try wp_auto
  -- with transfers, the transferer
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ threadTok ∗ ∃ k : w32,
      sync.join.ownAdder (cl.[H.Cluster, go!"behWg"]) k iprop(True) ∗ ⌜uint.Z k ≤ 4⌝)))
    $$ [Htok Hbeh]
  · icases Hbeh with ⟨%k, Hbeh, %Hk⟩
    cases Hif : mode.Transfer'
    rotate_left
    · try wp_auto
      wp_apply (wp_spawn cl (methods (go.GoType.PointerType
          github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster.ty) go!"transferer" #cl)
          k _ iprop(True) (by word)) $$ [$Hpkg $Hbeh $Htok] as ⟨Hbeh, Htok⟩
      · iintro Htt
        wp_apply wp_transferer cl γ $$ [$Hpkg $Hc $Htt] as Htt
        · ipureintro; exact Hif
        iframe Htt; ipureintro; rfl
      try wp_auto
      iframe Htok
      isplitr
      · ipureintro; rfl
      iexists _
      isplitl [Hbeh]
      · iapply sync.join.ownAdder_wand $$ [] Hbeh; iintro -; itrivial
      ipureintro; word
    · try wp_auto
      iframe Htok
      isplitr
      · ipureintro; rfl
      iexists k
      iframe Hbeh
      ipureintro; word
  iintro %v ⟨%hv, Htok, Hbeh⟩
  subst hv
  -- B3's behaviours are off
  have hSn : mode.Snapshots' = false := by
    have h := Hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cases hm : mode.Snapshots'
    · rfl
    · exact absurd (h hm) (by simp [b2Scope, b1Scope])
  have hCC : mode.ConfChanges' = false := by
    have h := Hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cases hm : mode.ConfChanges'
    · rfl
    · exact absurd (h hm) (by simp [b2Scope, b1Scope])
  have hAs : mode.Async' = false := by
    have h := Hsc.2.2.2.2.2.2.2.2.1
    cases hm : mode.Async'
    · rfl
    · exact absurd (h hm) (by simp [b2Scope, b1Scope])
  have hBa : mode.Batch' = false := HDr.2.2.2.2.2.2
  try wp_auto
  rw [hCC]
  try wp_auto
  rw [hSn]
  try wp_auto
  -- with restarts, the restarter (the join's adder and the shares left); without, `behWg` keeps them
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ threadTok ∗ ∃ k : w32,
      sync.join.ownAdder (cl.[H.Cluster, go!"behWg"]) k (restarterOwn cl γ 1) ∗ ⌜uint.Z k ≤ 5⌝)))
    $$ [Htok Hbeh Hro]
  · icases Hbeh with ⟨%k, Hbeh, %Hk⟩
    cases Hif : mode.Restarts'
    rotate_left
    · try wp_auto
      wp_apply (wp_spawn cl (methods (go.GoType.PointerType
          github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster.ty) go!"restarter" #cl)
          k _ (restarterOwn cl γ 1) (by word)) $$ [$Hpkg $Hbeh $Htok Hro] as ⟨Hbeh, Htok⟩
      · iintro Htt
        wp_apply wp_restarter cl γ 1 $$ [$Hpkg $Hc $Hro $Htt] as ⟨Hro, Htt⟩
        · ipureintro; exact Hif
        iframe Htt Hro; ipureintro; rfl
      try wp_auto
      iframe Htok
      isplitr
      · ipureintro; rfl
      iexists _
      isplitl [Hbeh]
      · iapply sync.join.ownAdder_wand $$ [] Hbeh; iintro ⟨-, H⟩; iexact H
      ipureintro; word
    · try wp_auto
      iframe Htok
      isplitr
      · ipureintro; rfl
      iexists k
      isplitl [Hbeh Hro]
      · iapply sync.join.ownAdder_wand $$ [Hro] Hbeh; iintro -; iexact Hro
      ipureintro; word
  iintro %v ⟨%hv, Htok, Hbeh⟩
  subst hv
  try wp_auto
  rw [hBa]
  try wp_auto
  rw [hAs]
  try wp_auto
  -- the stop
  wp_apply wp_Sleep
  try wp_auto
  wp_apply wp_broadcast_chan_close sc γ.stopCh iprop(True) $$ [$Hpend] as -
  · iintro !>; itrivial
  try wp_auto
  icases Hbeh with ⟨%kb, Hbeh, -⟩
  wp_apply (lc := 1) (sync.join.WaitGroup.wp_Wait_of wp_Wait _ _ _) $$ [$Hsy $Hbeh] as ⟨Hro, -⟩
  imod lc_fupd_elim_later $$ Hlc1 Hro with Hro
  iunfold restarterOwn at Hro
  icases Hro with ⟨%kn, %P, %q, %qp, Had, Hw, Hex, %Hq⟩
  try wp_auto
  wp_apply (lc := 1) (sync.tokJoin.WaitGroup.wp_Wait_of wp_Wait antNodesN (slotRcpt γ) _ kn P)
    $$ [$Hsy $Had] as ⟨HP, -⟩
  imod lc_fupd_elim_later $$ Hlc1 HP with HP
  ihave Hex2 := Hw $$ HP
  ihave Hall := nodeExitB2_join cl γ q qp $$ [Hex Hex2]
  · iframe Hex Hex2
  rw [Hq]
  iunfold nodeExitB2 at Hall
  icases Hall with ⟨Hlive, Hall⟩
  iunfold netAdder at Hall
  imod njClose antNetN _ γ.net $$ Hall with ⟨Hw0, #Hnj'⟩
  -- the run is over
  imod antInvB2_close γ $$ Hinv Hlive with ⟨%evs, Hdone, %Hacc⟩
  try wp_auto
  wp_apply netJoin.wp_Wait_of wp_Wait antNetN _ γ.net $$ [$Hsy $Hw0 $Hnj']
  try wp_auto
  iapply HΦ
  iframe Htok
  iunfold runOver
  iexists rp, strm, evs, mode, R
  iframe Crec HisRec Hdone Cmode
  ipureintro
  exact ⟨Hsc, HMR, Hacc⟩

end proof

end AntHarness
end EtcdGrove
end Perennial
