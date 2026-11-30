/-
Lean-first (no Rocq counterpart). #33 parity B2: the pieces of `node.start.specB2`'s proof that do not
follow the code (harness round 30).

- Pure: a disk's `StorageHolds` pins raft's durable state's base, entries, term and vote
  (`storageHolds_disk`); the disk's facts from the run's relation (`diskFacts_of_sim`: its log indexed
  and normal, as long as the boot log, its commit within it, for the disk and for an unmade write's undo
  record, which a restart may revert to); the state raft restarts at (`startR`) is the Sim's `RestartR`
  (`startR_restart`); the `boot` report of both arms as one (`startEv`: a fresh node's `evBoot` is the
  restart report of its disk once the boot write is made, `evBoot_startEv`), its numbers, weight and
  entries (`startEv_nums`, `startEv_weight`, `startEv_chg`); the restart's Sim step, at raft's facts with
  the disk's log added (`bootR_hstep`).
- Ghost: the run's relation at node `j` read from the invariant (`start_peekB2`); the disk's numbers
  from raft's durable log records and the term budget (`raftState_diskNums`); the facts extension that
  adds the disk's log (`factsExt_addLog`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessReportB2
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.RunInMaskB2
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessStart
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB1Ext
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB1Bounds
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.BootD
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.BootLen
public import Proof.go_etcd_io.raft.v3.RawNodeStartApi
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB1Send

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

/-! ## Pure -/

section pure
variable [GooseExts]

/-- **A disk's `StorageHolds` pins raft's durable state**: its base `base0` (no snapshot: the disk's
base is `base0` and the durable base is at most it), its entries the disk's log, its term and vote the
disk's. -/
theorem storageHolds_disk {D : RaftState} {dk : AntSim.DurW} (h : StorageHoldsTV D (diskContents dk)) :
    D.base = base0 ∧ D.ents = dk.log ∧ D.term = dk.term ∧ D.vote = dk.vote := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  simp only [diskContents, base0_index] at h1 h2 h3 h4 h5
  have hi : D.base.index' = W64 0 := by
    have := uint_Z_nonneg D.base.index'
    have h0 : uint.Z D.base.index' = 0 := by
      have : uint.Z (base0 : entryID).index' = 0 := base0_index
      omega
    word
  have ht : D.base.term' = W64 0 := by
    unfold plogTermAt at h2
    simp only [base0] at h2
    rw [hi] at h2
    simp at h2
    exact h2
  have hb : D.base = base0 := by
    cases hD : D.base with
    | mk i t => rw [hD] at hi ht; simp only at hi ht; subst hi ht; rfl
  refine ⟨hb, ?_, h4.symm, h5.symm⟩
  rw [h3]
  unfold RaftState.entsFrom
  rw [hb]
  simp

/-- A prefix of the commit's length, equal in two lists, the first long enough: the second is too. -/
theorem take_len_le {α : Type} (A B : List α) (c : Int) (h0 : 0 ≤ c) (hA : c ≤ A.length)
    (h : A.take c.toNat = B.take c.toNat) : c ≤ B.length := by
  have h1 := congrArg List.length h
  simp only [List.length_take] at h1
  omega

/-- **The disk's facts, from the run's relation**: the disk `dk` related to node `j`'s view (`DiskRel`:
its disk, or an unmade write's undo record) has its log indexed by position and normal (no conf
changes), at least as long as the boot log, and its commit within it. -/
theorem diskFacts_of_sim {R : AntSim.RunCfg} {dec : CCDec} {S : AntCheck.State}
    {V : Fin R.N → AntSim.NodeView} {net : List Msg} {xnet : List XMsg} {j : Fin R.N}
    {v : AntSim.NodeView} {dk : AntSim.DurW} (hA : AntSim.AntSimD R dec S V net xnet) (hV : V j = v)
    (hd : DiskRel v dk) (hcc : R.md.confChanges = false) :
    AntSim.LogIdx dk.log ∧ AntSim.EntsNormal dk.log ∧ AntSim.BootLen R dk.log ∧
      uint.Z dk.commit ≤ dk.log.length := by
  subst hV
  obtain ⟨-, hb, -, -, hno⟩ := hA
  obtain ⟨hD, -, -, hU, -, -, -, hF, -, -, -, -, -, -, -, -, -, -, -, hUF, -⟩ := hno j
  have hc0 := uint_Z_nonneg dk.commit
  rcases hd with rfl | ⟨hu, hm⟩
  · refine ⟨hF.2.2.2.1, (hF.2.2.1 hcc).2.2, hF.bootLen, ?_⟩
    obtain ⟨h3, h4⟩ := hb.1.2.2.1 j
    rw [hD.2.2.2, hD.2.2.1] at h4
    rw [hD.2.2.2] at h3
    have := take_len_le _ _ _ hc0 h3 h4
    rwa [AntSim.logOf_length] at this
  · obtain ⟨hli, hn, -, hbl⟩ := hUF dk hu
    refine ⟨hli, hn hcc, hbl, ?_⟩
    obtain ⟨hU1, hU2⟩ := hU
    obtain ⟨p, hp⟩ : ∃ p, S.undo[j.val]! = some p := by
      cases h : S.undo[j.val]! with
      | none => exact absurd (hU1.mp (by rw [h]; rfl)) (by rw [hu]; simp)
      | some p => exact ⟨p, rfl⟩
    obtain ⟨hmade, d, hd', -, -, hpc, hlog⟩ := hU2 p hp
    rw [hu] at hd'; cases hd'
    obtain ⟨-, -, -, -, hcl, htk, -⟩ := hb.2.2.2.1 j p hp (by rw [hmade, hm])
    rw [hlog, hpc] at htk
    rw [hpc] at hcl
    have := take_len_le _ _ _ hc0 hcl htk
    rwa [AntSim.logOf_length] at this

/-- **The state raft restarts at from the disk `dk`** (`restartAtApiSpec`'s post at `Applied = 0`,
the storage `diskContents dk`). -/
def startR (R : AntSim.RunCfg) (D : RaftState) (dk : AntSim.DurW) : RState :=
  restartR D (diskContents dk) 0 0 (ApiImpl.stOf (Membership.simple R.voters0)) []

/-- The initial voters' simple membership's tracker state is the run's initial configuration. -/
theorem stOf_c0 (R : AntSim.RunCfg) : ApiImpl.stOf (Membership.simple R.voters0) = R.c0 := by
  show cfgStateC (CfgM.simple R.voters0 ∅) = _
  rw [cfgStateC_simple]; rfl

/-- (2026-11-29) A disk's contents restart at their own hard state (`StorContents.rhs`): the base is
`base0`, below any commit. -/
theorem diskContents_rhs (dk : AntSim.DurW) : (diskContents dk).rhs = (diskContents dk).hs :=
  StorContents.rhs_of_le _ (by
    show uint.nat base0.index' ≤ _; have : uint.nat base0.index' = 0 := rfl; omega)

/-- **The restart state is the Sim's `RestartR`** at the disk `dk`, nothing applied, the initial
configuration. -/
theorem startR_restart (dec : CCDec) (R : AntSim.RunCfg) {D : RaftState} {dk : AntSim.DurW}
    (h : StorageHoldsTV D (diskContents dk)) : AntSim.RestartR dec R dk 0 R.c0 (startR R D dk) := by
  obtain ⟨-, -, ht, hv⟩ := storageHolds_disk h
  have h3 := h.2.2.1
  simp only [diskContents] at h3
  refine ⟨ht, hv, by simp only [startR, restartR, restartP, diskContents_rhs]; rfl, h3.symm, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, stOf_c0 R,
    by simp [cfgFold, cfgFoldFrom], Nat.zero_le _, rfl⟩

/-- The restart state's log terms are at most its term, when the disk's are. -/
theorem startR_logTerms (R : AntSim.RunCfg) {D : RaftState} {dk : AntSim.DurW}
    (h : StorageHoldsTV D (diskContents dk)) (ht : ∀ e ∈ dk.log, uint.Z e.Term' ≤ uint.Z dk.term) :
    AntSim.LogTermsLe (startR R D dk).p := by
  obtain ⟨r1, -, -, r4, -⟩ := startR_restart default R h
  intro e he
  rw [r1]; rw [r4] at he; exact ht e he

/-- **`start`'s `boot` report** of the disk `dk` (after the boot write, if any): its hard state, its
log's last index and term, nothing applied, the initial configuration. -/
def startEv (R : AntSim.RunCfg) (id : w64) (dk : AntSim.DurW) : AntCheck.Event :=
  AntSim.evBootR id dk.term dk.vote dk.commit (AntSim.lastIT dk.log).1 (AntSim.lastIT dk.log).2 0
    (AntSim.confView R.N R.c0)

/-- The initial configuration's voters, as a report lists them. -/
theorem confView_c0_cin (R : AntSim.RunCfg) : (AntSim.confView R.N R.c0).cin = AntSim.namesL R.K := by
  rw [AntSim.confView_c0]; exact R.initVoters_eq

theorem confView_c0_cout (R : AntSim.RunCfg) : (AntSim.confView R.N R.c0).cout = [] := by
  rw [AntSim.confView_c0]; rfl

/-- **A fresh node's `boot` report is `startEv` of its disk after the boot write.** -/
theorem evBoot_startEv (R : AntSim.RunCfg) (id : w64) : AntSim.evBoot R id = startEv R id (startDur R) := by
  unfold AntSim.evBoot startEv AntSim.evBootR
  rw [confView_c0_cin, confView_c0_cout]
  rcases Bool.eq_false_or_eq_true R.boot with hb | hb <;>
    simp [hb, startDur, AntSim.bootLog, AntSim.lastIT, AntSim.bootEnt] <;>
    (and_intros <;> first | exact AntSim.nameOf_zero | decide)

theorem startEv_weight (R : AntSim.RunCfg) (id : w64) (dk : AntSim.DurW) :
    (startEv R id dk).weight = R.K + 2 := by
  simp [startEv, AntCheck.Event.weight, AntCheck.Event.size, AntSim.evBootR, confView_c0_cin,
    confView_c0_cout, AntSim.namesL]

theorem startEv_chg (R : AntSim.RunCfg) (id : w64) (dk : AntSim.DurW) : (startEv R id dk).ChgOk 0 := by
  simp [AntCheck.Event.ChgOk, AntCheck.Event.entryLists, startEv, AntSim.evBootR]

/-- **The `boot` report's numbers**: the disk's term below `2 ^ 61`, its log shorter, its commit within
it and its terms at most its term. -/
theorem startEv_nums (R : AntSim.RunCfg) (id : w64) (dk : AntSim.DurW) (ht : uint.Z dk.term < 2 ^ 61)
    (hl : (dk.log.length : Int) < 2 ^ 61) (hc : uint.Z dk.commit ≤ dk.log.length)
    (hlt : ∀ e ∈ dk.log, uint.Z e.Term' ≤ uint.Z dk.term) : (startEv R id dk).NumsOk := by
  have ht0 := uint_Z_nonneg dk.term
  have hc0 := uint_Z_nonneg dk.commit
  have hlast : -AntCheck.numBound < (AntSim.lastIT dk.log).1 ∧ (AntSim.lastIT dk.log).1 < AntCheck.numBound ∧
      -AntCheck.numBound < (AntSim.lastIT dk.log).2 ∧ (AntSim.lastIT dk.log).2 < AntCheck.numBound := by
    unfold AntSim.lastIT AntCheck.numBound
    cases hg : dk.log.getLast? with
    | none => simp
    | some e =>
      have he : e ∈ dk.log := List.mem_of_getLast? hg
      have := hlt e he
      have := uint_Z_nonneg e.Term'
      simp only
      omega
  simp only [AntCheck.Event.NumsOk, startEv, AntSim.evBootR, AntCheck.optNumOk, AntCheck.numOk]
  unfold AntCheck.numBound at hlast ⊢
  refine ⟨⟨by omega, ht⟩, ⟨by omega, by omega⟩, trivial, ⟨hlast.1, hlast.2.1⟩, ⟨hlast.2.2.1, hlast.2.2.2⟩,
    ⟨by omega, by omega⟩, trivial, trivial, trivial, fun _ h => by simp at h,
    fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩

/-- `mskB2 ≤ mskB2`. -/
theorem mskB2_le : AntSim.mskB2 ≤ AntSim.mskB2 := by
  simp [LE.le, AntSim.SimMask.Le, AntSim.RnMode.Le, AntSim.NodeK.Le, AntSim.BLe]

/-- The facts a restart's report adds: the disk's log, certified. -/
def addLogQ (R : AntSim.RunCfg) (l : List EntryM) (G0 G : AntSim.RaftFacts) : Prop :=
  G = RaftFacts.addLog G0 l ∧ AntSim.RaftLaws G ∧ FactsLe R G0 G

/-- **`report_updB2`'s Sim step for a restart's `boot`** (`antSim_bootR_in`, at raft's facts with the
disk's log added): the view restarted (`NodeView.boot`), nothing sent. -/
theorem bootR_hstep (R : AntSim.RunCfg) (dec : CCDec) (j : Fin R.N) (v : AntSim.NodeView) (D : RaftState)
    (dk : AntSim.DurW) (hre : R.drv.restarts = true) (hal : v.alive = false) (hd : DiskRel v dk)
    (hsh : StorageHoldsTV D (diskContents dk)) (hlt : ∀ e ∈ dk.log, uint.Z e.Term' ≤ uint.Z dk.term)
    (hinm : ∀ S V net xnet, AntSim.AntSimD R dec S V net xnet → AntSim.InMask AntSim.mskB2 R net xnet) :
    ∀ (evs : List AntCheck.Event) (S : AntCheck.State) (V : Fin R.N → AntSim.NodeView)
      (net : List Msg) (xnet : List XMsg) (G0 G : AntSim.RaftFacts),
      AntSim.SimPreD R dec S V net xnet evs G0 → (∀ i : Fin R.N, (V i).r.full ∈ G0.logs) →
      addLogQ R dk.log G0 G → V j = v → ([] : List Msg) <+: net → ([] : List XMsg) <+: xnet →
      AntSim.SimStepD R dec evs G (startEv R (AntSim.nodeId j) dk)
          (AntSim.setV V j (v.boot (startR R D dk) dk 0 R.c0)) (net ++ []) (xnet ++ []) ∧
        AntSim.RaftLaws G ∧ ∀ i : Fin R.N, (AntSim.setV V j (v.boot (startR R D dk) dk 0 R.c0) i).r.full ∈ G.logs := by
  intro evs S V net xnet G0 G hpre hlogs hQ hV _ _
  obtain ⟨hG, hL, hle⟩ := hQ
  subst hV
  have hgo : AntSim.GlobalOkV R S V net G := by
    have := hpre.2.2.2
    unfold AntSim.GlobalOkV at this ⊢
    exact globalOk_mono this hle
  have hpre' : AntSim.SimPreD R dec S V net xnet evs G := ⟨hpre.1, hpre.2.1, hL, hgo⟩
  have hmem : dk.log ∈ G.logs := by rw [hG]; exact List.mem_cons_self
  have hstep := AntSim.antSim_bootR_in AntSim.mskB2 mskB2_le R dec S V net xnet evs G j dk 0 R.c0
    (startR R D dk) (hinm S V net xnet hpre.2.1) hpre' hre hal hd (startR_restart dec R hsh)
    (startR_logTerms R hsh hlt) (Nat.zero_le _) hmem (by simp)
  refine ⟨by simpa only [List.append_nil, startEv] using hstep, hL, ?_⟩
  intro i
  unfold AntSim.setV
  split
  · obtain ⟨-, -, -, r4, -, r6, -⟩ := startR_restart dec R hsh
    show (startR R D dk).full ∈ G.logs
    unfold RState.full; rw [r6, r4]; exact hmem
  · exact hle.2.2.2.1 _ (hlogs i)

/-- **`report_updB2`'s Sim step for a fresh node's `boot`** (`antSim_bootD_in`): the view running,
nothing sent, raft's facts unchanged. -/
theorem bootD_hstep (R : AntSim.RunCfg) (dec : CCDec) (j : Fin R.N) (v : AntSim.NodeView)
    (hfv : AntSim.FreshView R v)
    (hinm : ∀ S V net xnet, AntSim.AntSimD R dec S V net xnet → AntSim.InMask AntSim.mskB2 R net xnet) :
    ∀ (evs : List AntCheck.Event) (S : AntCheck.State) (V : Fin R.N → AntSim.NodeView)
      (net : List Msg) (xnet : List XMsg) (G0 G : AntSim.RaftFacts),
      AntSim.SimPreD R dec S V net xnet evs G0 → (∀ i : Fin R.N, (V i).r.full ∈ G0.logs) →
      G = G0 → V j = v → ([] : List Msg) <+: net → ([] : List XMsg) <+: xnet →
      AntSim.SimStepD R dec evs G (startEv R (AntSim.nodeId j) (startDur R))
          (AntSim.setV V j { v with alive := true }) (net ++ []) (xnet ++ []) ∧
        AntSim.RaftLaws G ∧ ∀ i : Fin R.N, (AntSim.setV V j { v with alive := true } i).r.full ∈ G.logs := by
  intro evs S V net xnet G0 G hpre hlogs hG hV _ _
  subst hG; subst hV
  have hstep := AntSim.antSim_bootD_in AntSim.mskB2 mskB2_le R dec S V net xnet evs _ j
    (hinm S V net xnet hpre.2.1) hpre hfv
  refine ⟨by simpa only [List.append_nil, ← evBoot_startEv] using hstep, hpre.2.2.1, ?_⟩
  intro i
  unfold AntSim.setV
  split
  · next h => subst h; exact hlogs _
  · exact hlogs i

/-- **`start`'s `boot` report as its literal builds it** (`startEv` without the node's name: `emit`
sets it). -/
def startEvM (R : AntSim.RunCfg) (dk : AntSim.DurW) : AntCheck.Event := { startEv R (W64 0) dk with node := [] }

theorem atNode_startEvM (R : AntSim.RunCfg) (id : w64) (dk : AntSim.DurW) :
    atNode (AntSim.nameOf id) (startEvM R dk) = startEv R id dk := by
  unfold atNode startEvM startEv AntSim.evBootR; rfl

/-- The term of a log's last entry (`MemoryStorage.Term(LastIndex())`: the dummy entry's `0` on an
empty log). -/
def lastTermW (l : List EntryM) : w64 :=
  match l.getLast? with
  | some e => e.Term'
  | none => W64 0

/-- A log whose terms are below `2 ^ 61`: its last term, read as Go's `int`, is `lastIT`'s. -/
theorem lastTermW_sint (l : List EntryM) (h : ∀ e ∈ l, uint.Z e.Term' < 2 ^ 61) :
    sint.Z (lastTermW l) = (AntSim.lastIT l).2 := by
  unfold lastTermW AntSim.lastIT
  cases hg : l.getLast? with
  | none => simp
  | some e =>
    have := h e (List.mem_of_getLast? hg)
    simp only
    word

/-- A boot-long log is at least as long as the boot log. -/
theorem bootLog_le {R : AntSim.RunCfg} {l : List EntryM} (h : AntSim.BootLen R l) :
    (AntSim.bootLog R).length ≤ l.length := by
  unfold AntSim.BootLen at h
  cases hb : R.boot
  · simp [AntSim.bootLog, hb]
  · exact h hb

/-- **The view a started node runs from** (`node.start`'s, both arms): its `RawNode`'s restart state
at raft's durable state `D` and the disk `dk` (`startR`), its disk `dk`, nothing delivered, idle, the
`boot` drain's, no cause, no read, the initial configuration, running, no queued write; the disk's
entries normal. -/
def StartView (R : AntSim.RunCfg) (D : RaftState) (dk : AntSim.DurW) (v : AntSim.NodeView) : Prop :=
  v.r = startR R D dk ∧ v.dur = dk ∧ v.delivered = [] ∧ v.Idle ∧ v.byE = go!"boot" ∧ v.cause = none ∧
    v.xcause = none ∧ v.told = false ∧ v.reads = [] ∧ v.conf = R.c0 ∧ v.pre = false ∧ v.alive = true ∧
    v.parts = [] ∧ v.mems = [] ∧ AllNormal dk.log

/-- A restarted view (`NodeView.boot`) is a start view. -/
theorem startView_boot (R : AntSim.RunCfg) (D : RaftState) (dk : AntSim.DurW) (v : AntSim.NodeView)
    (hn : AntSim.EntsNormal dk.log) :
    StartView R D dk (v.boot (startR R D dk) dk 0 R.c0) := by
  refine ⟨rfl, rfl, by simp [AntSim.NodeView.boot], ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, hn⟩

/-- **`report_updB2`'s Sim step for `start`'s `boot`** from the view `v` to `v'`, at the facts'
extension `Q`, the report `ev`, nothing sent. -/
def StartStep (R : AntSim.RunCfg) (dec : CCDec) (j : Fin R.N) (v v' : AntSim.NodeView)
    (Q : AntSim.RaftFacts → AntSim.RaftFacts → Prop) (ev : AntCheck.Event) : Prop :=
  ∀ (evs : List AntCheck.Event) (S : AntCheck.State) (V : Fin R.N → AntSim.NodeView)
    (net : List Msg) (xnet : List XMsg) (G0 G : AntSim.RaftFacts),
    AntSim.SimPreD R dec S V net xnet evs G0 → (∀ i : Fin R.N, (V i).r.full ∈ G0.logs) →
    Q G0 G → V j = v → ([] : List Msg) <+: net → ([] : List XMsg) <+: xnet →
    AntSim.SimStepD R dec evs G ev (AntSim.setV V j v') (net ++ []) (xnet ++ []) ∧
      AntSim.RaftLaws G ∧ ∀ i : Fin R.N, (AntSim.setV V j v' i).r.full ∈ G.logs

/-- A start view's full log is the disk's. -/
theorem startView_full {R : AntSim.RunCfg} {D : RaftState} {dk : AntSim.DurW} {v : AntSim.NodeView}
    (h : StartView R D dk v) (hsh : StorageHoldsTV D (diskContents dk)) : v.r.full = dk.log := by
  rw [h.1]
  obtain ⟨-, -, -, r4, -, r6, -⟩ := startR_restart default R hsh
  unfold RState.full; rw [r6, r4]; rfl

/-- A start view is normal (`nodeOwnB2HD`'s `ViewNormal`). -/
theorem startView_normal {R : AntSim.RunCfg} {D : RaftState} {dk : AntSim.DurW} {v : AntSim.NodeView}
    (h : StartView R D dk v) (hsh : StorageHoldsTV D (diskContents dk)) : ViewNormal v := by
  refine ⟨?_, fun m hm => ?_⟩
  · rw [startView_full h hsh]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · rw [h.2.2.2.2.2.1] at hm; cases hm

/-- A start view's role is a follower's. -/
theorem startView_role {R : AntSim.RunCfg} {D : RaftState} {dk : AntSim.DurW} {v : AntSim.NodeView}
    (h : StartView R D dk v) (hsh : StorageHoldsTV D (diskContents dk)) : AntSim.roleS v = go!"follower" := by
  obtain ⟨-, -, -, -, -, -, -, r8, -⟩ := startR_restart default R hsh
  unfold AntSim.roleS AntSim.NodeView.ps
  rw [h.2.2.2.2.2.2.2.2.2.2.1, h.1, r8]; rfl

/-- A log's common prefix with itself is all of it. -/
theorem lcpLen_selfS : ∀ (l : List EntryM), lcpLen l l = l.length
  | [] => by simp [lcpLen]
  | a :: l => by simp [lcpLen, lcpLen_selfS l]

/-- **`start`'s plan after the boot write** (`node.start.wp_proofB2`'s, both arms): the disk `dk`
after it, raft's durable state `D` at it (`StorageHolds`), the disk's numbers and length, the view `v'`
the node runs from, and the `boot` report's Sim step at the facts' extension `Q`. -/
def StartPlan (R : AntSim.RunCfg) (dec : CCDec) (j : Fin R.N) (v : AntSim.NodeView) (D : RaftState)
    (dk : AntSim.DurW) (v' : AntSim.NodeView) (Q : AntSim.RaftFacts → AntSim.RaftFacts → Prop) : Prop :=
  StorageHoldsTV D (diskContents dk) ∧ AntSim.LogIdx dk.log ∧ (∀ e ∈ dk.log, uint.Z e.Term' ≤ uint.Z dk.term) ∧
    uint.Z dk.term < 2 ^ 61 ∧ (dk.log.length : Int) < 2 ^ 61 ∧ uint.Z dk.commit ≤ dk.log.length ∧
    AntSim.BootLen R dk.log ∧ StartView R D dk v' ∧ StartStep R dec j v v' Q (startEv R (AntSim.nodeId j) dk)

end pure

/-! ## Ghost -/

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]

/-- A fresh view, running, is a start view (at the fresh durable state and the boot write's disk). -/
theorem startView_fresh (R : AntSim.RunCfg) (v : AntSim.NodeView) (hf : AntSim.FreshView R v)
    (hby : v.byE = go!"boot") (hp : v.parts = []) (hnorm : ViewNormal v) :
    StartView R (downDur R) (startDur R) { v with alive := true } := by
  have hdur := fresh_dur hf
  have hr := restartR_fresh R v hf 0 rfl
  obtain ⟨⟨-, -, -, -, -, -, -, hlog, -, -, -, -, -, -, -, hfp, -⟩, hdel, -, -, hmems, hconf, -, hpre,
    hrd, -, hidle, htold, hcause, hxcause⟩ := hf
  refine ⟨?_, hdur, hdel, hidle, hby, hcause, hxcause, htold, hrd, hconf, hpre, rfl, hp, hmems, ?_⟩
  · show v.r = startR R (downDur R) (startDur R)
    rw [← hr, hdur]; rfl
  · have h1 := hnorm.1
    unfold RState.full at h1
    rw [hfp, hlog] at h1
    simpa [startDur] using h1

/-- **(B2) The run's relation, at node `j`'s view `v`**, read from the run's invariant. -/
theorem start_peekB2 (h_vu : view_update.law (GF := GF)) (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N)
    (q : Qp) (v : AntSim.NodeView) :
    antClusterB2 (GF := GF) c γ ∗ viewFrag γ.toAntNames j v ∗ runLive γ q ⊢
      |={⊤}=> ⌜∃ (S : AntCheck.State) (V : Fin γ.R.N → AntSim.NodeView) (net : List Msg)
          (xnet : List XMsg), AntSim.AntSimD γ.R γ.dec S V net xnet ∧ V j = v⌝ ∗
        viewFrag γ.toAntNames j v ∗ runLive γ q := by
  iintro ⟨#Hc, Hv, Hl⟩
  ihave #Hc' := Hc
  iunfold antClusterB2 at Hc'
  icases Hc' with ⟨%cfg, %r, %ns, %stop, -, -, -, -, -, -, -, -, -, -, -, #Hinv, %Hrf, -⟩
  iinv Hinv with >Hi Hclose
  iunfold antInvB2 at Hi
  icases Hi with (Hi | Hover)
  · iunfold antOpenB2 at Hi
    icases Hi with ⟨%evs, %S, %V, %net, %xnet, %G, Hstr, Hviews, Hnet, Hxnet, %Hpure, #HF⟩
    imod h_vu (⊤ \ ↑antN) γ.toAntNames j V v v $$ [Hv Hviews] with ⟨%HVj, Hv, Hviews⟩
    · iframe Hv Hviews
    rw [setV_self_s HVj]
    imod Hclose $$ [Hstr Hviews Hnet Hxnet] with -
    · inext
      iunfold antInvB2
      ileft
      iunfold antOpenB2
      iexists evs, S, V, net, xnet, G
      iframe Hstr Hviews Hnet Hxnet HF
      ipureintro; exact Hpure
    imodintro
    iframe Hv Hl
    ipureintro
    exact ⟨S, V, net, xnet, Hpure.1.2.1, HVj⟩
  · iexfalso
    iapply runLive_excl γ q
    iframe Hl Hover

/-- **The facts extension of a restart's report**: raft's facts with the disk's log added, certified by
its records. -/
theorem factsExt_addLog (γ : AntNamesB2) (l : List EntryM) (hl : AntSim.LogIdx l) :
    logRecs (GF := GF) γ.raft.raftNames base0 l ⊢ □ factsExt γ.toAntNames (addLogQ γ.R l) := by
  iintro #Hl
  imodintro
  iunfold factsExt
  iintro %G0 %hL #HF
  ihave ⟨#HF1, %H1⟩ := raftFacts_addLog γ.R γ.raft.raftNames G0 l hL hl $$ [HF Hl]
  · iframe HF Hl
  imodintro
  iexists RaftFacts.addLog G0 l
  iframe HF1
  ipureintro
  exact ⟨rfl, H1.1, H1.2⟩

/-- **The disk's numbers, from raft's durable state** (`StorageHolds` at the disk): its log's entries at
their indices with terms at most its term (`raftState_durLog.law`), its term below `2 ^ 61` (the term
budget's bound, `rnTermLB_rb`, `antRunFits`), its log shorter than `2 ^ 61` (its last entry's time
receipt, past the bootstrap log of at most one entry, as `rawNode_stateNums_b1`); its records. -/
theorem raftState_diskNums (h_dl : raftState_durLog.law (GF := GF))
    (h_rso : raftState_open_rn.law (GF := GF) (hG := hG))
    (h_rb : rnTermLB_rb.law (GF := GF) (hG := hG))
    (h_bp : rnBudget_persistent.law (GF := GF) (hG := hG))
    (h_tlp : rnTermLB_persistent.law (GF := GF) (hG := hG))
    (γ : Cluster) (id : w64) (D : RaftState) (dk : AntSim.DurW)
    (hsh : StorageHoldsTV D (diskContents dk)) (hboot : γ.raftNames.reBoot.length ≤ 1)
    (hfit : antRunFits GF) :
    raftState (GF := GF) γ id D ⊢ |={⊤}=>
      ⌜AntSim.LogIdx dk.log ∧ (∀ e ∈ dk.log, uint.Z e.Term' ≤ uint.Z dk.term) ∧
        uint.Z dk.term < 2 ^ 61 ∧ (dk.log.length : Int) < 2 ^ 61⌝ ∗
      logRecs γ.raftNames base0 dk.log ∗ raftState γ id D := by
  obtain ⟨hb, he, ht, -⟩ := storageHolds_disk hsh
  rw [← he]
  iintro Hrs
  icases h_dl γ id D hb $$ Hrs with ⟨%Hdl, #Hrecs, Hrs⟩
  icases (h_rso γ id D).1 $$ Hrs with ⟨Hdg, Htl, Hbud⟩
  haveI := h_bp γ
  haveI := h_tlp γ D.term
  ihave #Hbud := Hbud
  ihave #Htl := Htl
  imod h_rb γ D.term ⊤ (by solve_ndisj) $$ Hbud Htl with %Hrb
  obtain ⟨hidx, hlt⟩ := Hdl
  unfold antRunFits at hfit
  have htc : uint.Z dk.term < 2 ^ 61 := by
    rw [← ht]
    have : uint.Z D.term = (uint.nat D.term : Int) := by word
    omega
  ihave Hlen : |==> ⌜(D.ents.length : Int) < 2 ^ 61⌝ $$ []
  · rcases Nat.eq_zero_or_pos D.ents.length with h0 | hpos
    · imodintro; ipureintro; rw [h0]; omega
    obtain ⟨e, hel⟩ : ∃ e, D.ents[D.ents.length - 1]? = some e :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hi := hidx _ e hel
    icases logRecs_lookup γ.raftNames D.ents _ e hel (by have := uint_Z_lt e.Index'; omega) $$ Hrecs with ⟨%pt, -, #He⟩
    imod isEntryR_receipt γ.raftNames e pt $$ He with #Hrc
    ihave %Hrb' := preceipt_lt _ $$ Hrc
    imodintro
    ipureintro
    omega
  imod Hlen with %Hlen
  ihave Hrs := (h_rso γ id D).2 $$ [Hdg Htl Hbud]
  · iframe Hdg Htl Hbud
  imodintro
  iframe Hrecs Hrs
  ipureintro
  refine ⟨fun k e h => hidx k e h, fun e h => ?_, htc, Hlen⟩
  have := hlt e h
  rw [← ht]; exact this

/-- **A started node's bookkeeping** (`nodeMemB2`, `node.start`'s fields: nothing batched, both queues
empty, nothing in flight), synchronous storage without batching. -/
theorem nodeMemB2_start (γ : AntNamesB2) (j : Fin γ.R.N) (n : Loc) (v : AntSim.NodeView) (x : CrashNames)
    (g : Nat) (phs : HardStateM) (D : RaftState) (hp : Loc) (hm : HardStateM)
    (hmems : v.mems = []) (hbt : γ.mode.Batch' = false) (has : γ.mode.Async' = false) :
    hsRO (GF := GF) hp hm ∗ n.[H.node, go!"items"] ↦ W64 0 ∗ n.[H.node, go!"mhs"] ↦ hp ∗
      n.[H.node, go!"rhs"] ↦ hp ∗ n.[H.node, go!"writes"] ↦ slice.nil ∗ n.[H.node, go!"inflight"] ↦ false ∗
      n.[H.node, go!"wip"] ↦ null ∗ n.[H.node, go!"applies"] ↦ slice.nil ∗ n.[H.node, go!"applying"] ↦ false ∗
      n.[H.node, go!"aip"] ↦ null ∗ n.[H.node, go!"restoring"] ↦ W64 0 ∗ n.[H.node, go!"confs"] ↦ slice.nil ∗
      n.[H.node, go!"confBase"] ↦ W64 0 ⊢
    nodeMemB2 γ j n v x g phs D D false none := by
  iintro ⟨#Hh, Hit, Hmhs, Hrhs, Hwr, Hinf, Hwip, Happs, Happl, Haip, Hres, Hcfs, Hcb⟩
  iunfold nodeMemB2
  iexists 0, hp, hp, null, null, slice.nil, slice.nil, [], [], [], [], none, none, hm, hm
  isplitl [Hit]
  · iExactEq Hit; rfl
  simp only [Option.isSome_none, WorkHole.wHeld, WorkHole.aHeld, Bool.false_eq_true, ↓reduceIte]
  iframe Hmhs Hh Hrhs Hwr Hinf Hwip Happs Happl Haip Hres Hcfs Hcb
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSliceCap_nil
  isplitr
  · iapply (BigSepL2.bigSepL2_nil).2; iempintro
  isplitr
  · ipureintro; simp
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSliceCap_nil
  isplitr
  · iapply (BigSepL2.bigSepL2_nil).2; iempintro
  isplitr
  · ipureintro; simp
  ipureintro
  refine ⟨fun _ => ⟨by simp [hmems, WorkHole.wFresh], fun i w h => by simp [WorkHole.wFresh] at h⟩,
    fun _ => rfl, ?_, ?_, ?_, fun _ => trivial, ?_, fun _ => by simp⟩
  · intro l hl; rcases hl with hl | hl <;> cases hl
  · intro l hl; rcases hl with hl | hl <;> cases hl
  · intro h; rw [hbt] at h; cases h
  · intro h; rw [has] at h; cases h

end ghost

end AntHarness
end EtcdGrove
end Perennial
