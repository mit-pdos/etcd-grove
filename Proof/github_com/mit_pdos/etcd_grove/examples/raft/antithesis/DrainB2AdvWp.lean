/-
Lean-first (no Rocq counterpart). #33 parity B2, driver group E: `DrainB2Tail.lean`'s
`drainAdvanceB2.stmt` proved (`drainAdvanceB2`; `node.drain.tailE` under B2: `reads`, `applyCommitted`,
`Advance`, the `sent` loop; `DrainB1AdvWp`'s over B2's vocabulary, kill-aware):
- alive after the send loop (`drainMidB2_openA`): the `read` reports (`reads_preB2`, per read state
  `readsAfterB2_intro`: `report_updB2` at the Sim's `antSim_readD_in`), the `apply` report
  (`apply_preB2`: `causeOwn_reportB2`, `report_updB2` at `antSim_applyD_in`), each of which may kill (a
  fuse burning out: `emitStep`/`causeStep`, the caller's state then only a view, `deadViewB2`);
  `Advance`, the `sent` loop; closed (`final_closeB2`) at the next loop head (`ReachIn.advance`,
  `aliveCloseB2`) or, killed on the way, drained dead (`deadCloseB2`);
- dead after its write (`drainDeadB2_openA`): `reads` and `applyCommitted` record nothing
  (`readsPre_dead`, `applyPre_dead`), `Advance`, the `sent` loop, drained dead.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2SendWp
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB1AdvWp
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.KillSteps
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.ApplyD
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.CarryD
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__applyCommitted
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__reads

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- `applyCommitted`'s kill fields alive after its two steps from alive: both recorded. -/
theorem applyKill_alive {o : Option AntCheck.Event} {f : w64}
    (h : (emitStep (causeStep o false f).2.1 (causeStep o false f).2.2).2.1 = false) :
    (causeStep o false f).1 = true ∧
      (emitStep (causeStep o false f).2.1 (causeStep o false f).2.2).1 = true := by
  cases hc : (causeStep o false f).1
  · have hk := causeStepR_kill hc
    rw [hk, emitStepR_dead] at h; cases h
  · have hd := causeStepR_rec hc
    rw [hd] at h ⊢
    refine ⟨rfl, ?_⟩
    cases he : (emitStep false (causeStep o false f).2.2).1
    · have := emitStepR_kill he; rw [this] at h; cases h
    · rfl

/-- `applyCommitted`'s kill fields from a dead node: dead. -/
theorem applyKill_dead (o : Option AntCheck.Event) (f : w64) :
    (emitStep (causeStep o true f).2.1 (causeStep o true f).2.2).2.1 = true := by
  rw [(causeStepR_dead o f).1, emitStepR_dead]

/-- `applyCommitted`'s kill fields with no fuse burning: alive, the fuse kept. -/
theorem applyKill_zero (o : Option AntCheck.Event) (f : w64) (h : uint.Z f = 0) :
    emitStep (causeStep o false f).2.1 (causeStep o false f).2.2 = (true, false, f) := by
  rw [causeStepR_zero o f h]; exact emitStepR_zero f h

/-- **No queued pre-vote response at pre-vote off** (`NodeOkD`'s queue facts: `QsOk`'s pre-vote arm
needs pre-vote on; `QsAckW` is an append response). `Advance`'s premise. -/
theorem noPreVoteResp_of_nodeOkD {R : AntSim.RunCfg} {dec : CCDec} {S : AntCheck.State}
    {net : List Msg} {n : Fin R.N} {v : AntSim.NodeView} (h : AntSim.NodeOkD R dec S net n v)
    (hk : (R.k n).prevote = false) : ∀ q ∈ v.qs, q.ty ≠ .preVoteResp := by
  intro q hq
  rcases h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q hq with h' | h'
  · obtain ⟨-, -, -, h4⟩ := h'
    rcases h4 with ⟨-, h5 | h5⟩ | ⟨-, -, -, h6, -⟩
    · intro e; rw [h5.1] at e; cases e
    · intro e; rw [h5.1] at e; cases e
    · rw [hk] at h6; cases h6
  · intro e; rw [h'.2.2.2.1] at e; cases e

/-- The record after `Advance` (no snapshot lent: `advRS_none`). -/
abbrev DrainIterB1.rsA (I : DrainIterB1) (t : w64) (ca : Nat) : RNState :=
  { I.rs₂ with steps := [], term := t, capplied := ca, flw := false }

/-- The view after `reads`: `told` as the cause's report left it, `rest` the read states left
unreported, the read requests `R`. -/
abbrev rvB2 (v : AntSim.NodeView) (b : Bool) (R : List (AntCheck.Str × Nat))
    (rest : List ReadStateM) : AntSim.NodeView :=
  { v with told := b, rpend := rest, reads := R }

/-- A view after all of `reads` from `v₂` (the cause reported when there were read states). -/
def AfterR (v₂ v₃ : AntSim.NodeView) (L : List ReadStateM) : Prop :=
  ∃ (b : Bool) (R : List (AntCheck.Str × Nat)), v₃ = rvB2 v₂ b R [] ∧
    (L ≠ [] → v₂.byE = go!"recv" → b = true)

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]

/-- **The dead node drained** from what the iteration's end still holds (the `RawNode` after
`Advance`, the kill flag set, the cause and `applied` cells, some view against the disk `dk`). -/
def deadCloseB2 (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (n : Loc) (I : DrainIterB1)
    (dk : AntSim.DurW) : IProp GF :=
  iprop(∀ (v' : AntSim.NodeView) (cl' : Loc) (a' fuse' t : w64) (ca : Nat) (r' : RState) (ip' : Nat),
    ⌜ViewNormal v' ∧ DiskRel v' dk ∧ γ.mode.Restarts' = true⌝ -∗
    n.[H.node, go!"rn"] ↦ I.rn -∗
    rawNode γ.raft.raftNames γ.R.md I.rn (AntSim.nodeId j) (I.rsA t ca) r' [] ip' -∗
    killOwn n true fuse' -∗ n.[H.node, go!"cause"] ↦ cl' -∗ n.[H.node, go!"applied"] ↦ a' -∗
    viewFrag γ.toAntNames j v' -∗ nodeOwnB2HD c γ j n v' .drained none true)

/-- **The next loop head** from what the iteration's end holds alive, at a view `v'` agreeing with
`v` but for what `reads`/`applyCommitted` move (`ReachIn.advance` from it). -/
def aliveCloseB2 (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (n : Loc) (I : DrainIterB1)
    (v : AntSim.NodeView) : IProp GF :=
  iprop(∀ (v' : AntSim.NodeView) (net' : List Msg) (xnet' : List XMsg) (cl' : Loc) (a' fuse' t : w64)
      (ca : Nat) (r' : RState) (ip' : Nat),
    ⌜v'.dur = v.dur ∧ v'.alive = v.alive ∧ AntSim.roleS v' = AntSim.roleS v ∧ v'.conf = v.conf ∧
      v'.parts = v.parts ∧ v'.mems = v.mems ∧ ViewNormal v' ∧ uint.nat a' = v'.delivered.length ∧
      (γ.mode.Restarts' = false → fuse' = W64 0) ∧ RsViewB2 γ.mode (I.rsA t ca) v' ∧
      AntSim.ReachIn AntSim.mskB2 γ.R γ.dec (AdmFold γ.dec γ.R.c0) net' xnet' j v' r' ∧
      ip' = lcpLen v'.r.p.log r'.p.log ∧ ByOkB2 v'.byE⌝ -∗
    n.[H.node, go!"rn"] ↦ I.rn -∗
    rawNode γ.raft.raftNames γ.R.md I.rn (AntSim.nodeId j) (I.rsA t ca) r' [] ip' -∗
    killOwn n false fuse' -∗ n.[H.node, go!"cause"] ↦ cl' -∗ n.[H.node, go!"applied"] ↦ a' -∗
    causeOwn γ.toAntNames j v' cl' -∗ viewFrag γ.toAntNames j v' -∗ sentLb γ.toAntNames net' -∗
    xsentLb γ.toAntNames xnet' -∗ readsOwn γ.toAntNames v' -∗
    nodeOwnB2HD c γ j n v' (.loop net' xnet' r' []) none false)

/-- **Some view and the run's liveness share** (what the dead close takes, and gives back). -/
def deadViewB2 (γ : AntNamesB2) (j : Fin γ.R.N) (q : Qp) (I : DrainIterB1) (dk : AntSim.DurW) :
    IProp GF :=
  iprop(∃ v' : AntSim.NodeView, viewFrag γ.toAntNames j v' ∗ runLive γ q ∗
    ⌜ViewNormal v' ∧ DiskRel v' dk ∧ v'.byE = I.v.byE⌝)

/-- **After `reads`** (its `Q`, alive from `v`): the view `rvB2 v b R rest` (`rest` unreported), the
sent lists' lower bounds grown; with no read state, the cause cell given back. -/
def afterReadsB2 (γ : AntNamesB2) (j : Fin γ.R.N) (q : Qp) (v : AntSim.NodeView) (net₀ : List Msg)
    (xnet₀ : List XMsg) (cl : Loc) (o : Option AntCheck.Event) (L rest : List ReadStateM) : IProp GF :=
  iprop(∃ (b : Bool) (R : List (AntCheck.Str × Nat)) (net : List Msg) (xnet : List XMsg),
    ⌜(rest = [] → L ≠ [] → v.byE = go!"recv" → b = true) ∧ net₀ <+: net ∧ xnet₀ <+: xnet⌝ ∗
    readsOwn γ.toAntNames (rvB2 v b R rest) ∗ sentLb γ.toAntNames net ∗ xsentLb γ.toAntNames xnet ∗
    viewFrag γ.toAntNames j (rvB2 v b R rest) ∗ runLive γ q ∗
    (if L = [] then iprop(pendingCause cl o -∗ causeOwn γ.toAntNames j (rvB2 v b R rest) cl)
      else iprop(emp)))

/-- **`applyCommitted`'s `Q₀`** (nothing recorded): alive with no committed entry, the view after
`reads` with the cause cell given back; else (killed, or dead) a view. -/
def applyQ0B2 (γ : AntNamesB2) (j : Fin γ.R.N) (q : Qp) (I : DrainIterB1) (v₂ : AntSim.NodeView)
    (net₀ : List Msg) (xnet₀ : List XMsg) (dk : AntSim.DurW) (d : Bool) (cl : Loc)
    (o : Option AntCheck.Event) : IProp GF :=
  if d then deadViewB2 γ j q I dk
  else if I.ce = [] then
    iprop(∃ (v₃ : AntSim.NodeView) (net : List Msg) (xnet : List XMsg),
      ⌜AfterR v₂ v₃ I.sts ∧ net₀ <+: net ∧ xnet₀ <+: xnet⌝ ∗ readsOwn γ.toAntNames v₃ ∗
      sentLb γ.toAntNames net ∗ xsentLb γ.toAntNames xnet ∗ viewFrag γ.toAntNames j v₃ ∗ runLive γ q ∗
      (pendingCause cl o -∗ causeOwn γ.toAntNames j v₃ cl))
  else deadViewB2 γ j q I dk

/-- **`applyCommitted`'s `Q₂`** (both reports recorded): the view after `reads`, its cause reported,
the committed entries applied (`applyView`). -/
def applyQ2B2 (γ : AntNamesB2) (j : Fin γ.R.N) (q : Qp) (I : DrainIterB1) (v₂ : AntSim.NodeView)
    (net₀ : List Msg) (xnet₀ : List XMsg) : IProp GF :=
  iprop(∃ (v₃ : AntSim.NodeView) (b : Bool) (net : List Msg) (xnet : List XMsg),
    ⌜AfterR v₂ v₃ I.sts ∧ (v₃.byE = go!"recv" → b = true) ∧ net₀ <+: net ∧ xnet₀ <+: xnet⌝ ∗
    readsOwn γ.toAntNames v₃ ∗ sentLb γ.toAntNames net ∗ xsentLb γ.toAntNames xnet ∗
    viewFrag γ.toAntNames j (applyView { v₃ with told := b }) ∗ runLive γ q)

end defs

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]

theorem readsAfterB2_dead (γr : GName) (nm : AntCheck.Str) (Q : List ReadStateM → IProp GF) (f : w64) :
    ∀ L, readsAfterB2 γr nm Q true f L = Q L
  | [] => rfl
  | r :: rs => by
    show (if (emitStep true f).1 then _ else _) = _
    rw [emitStepR_dead]; rfl

theorem afterReadsB2_o (γ : AntNamesB2) (j : Fin γ.R.N) (q : Qp) (v : AntSim.NodeView)
    (net₀ : List Msg) (xnet₀ : List XMsg) (cl : Loc) (o o' : Option AntCheck.Event)
    {L : List ReadStateM} (hL : L ≠ []) :
    afterReadsB2 (GF := GF) γ j q v net₀ xnet₀ cl o L = afterReadsB2 γ j q v net₀ xnet₀ cl o' L := by
  funext rest
  unfold afterReadsB2; simp only [hL, ↓reduceIte]

/-- **`drainMidB2` opened for the iteration's end** (alive): the `RawNode`, `Advance`'s pieces, the
slices, the kill fields, the cause and `applied` cells, the cause cell against the view, the view's
fragment, the sent lists' lower bounds, the read requests, the view's facts; closed (`aliveCloseB2`) or
drained dead (`deadCloseB2`). -/
theorem drainMidB2_openA (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (n : Loc) (I : DrainIterB1)
    (v : AntSim.NodeView) (net : List Msg) (xnet : List XMsg) (has : γ.mode.Async' = false)
    (hbt : γ.mode.Batch' = false) :
    drainMidB2 (GF := GF) γ j n I v net xnet ⊢ ∃ (cl : Loc) (a fuse : w64),
      n.[H.node, go!"rn"] ↦ I.rn ∗
      rawNode γ.raft.raftNames γ.R.md I.rn (AntSim.nodeId j) I.rs₂ (rAccepted I.r) I.qs I.ip ∗
      durFrags γ.raft.raftNames (AntSim.nodeId j) I.W ∗ entsRO I.rd.CommittedEntries' I.ce ∗
      readStatesPts I.rd.ReadStates' I.sts ∗ ([∗list] st ∈ I.sts, readStateRaw γ.raft.raftNames st) ∗
      killOwn n false fuse ∗ n.[H.node, go!"cause"] ↦ cl ∗ n.[H.node, go!"applied"] ↦ a ∗
      causeOwn γ.toAntNames j v cl ∗ viewFrag γ.toAntNames j v ∗ sentLb γ.toAntNames net ∗
      xsentLb γ.toAntNames xnet ∗ readsOwn γ.toAntNames v ∗
      ⌜uint.nat a = v.delivered.length ∧ (γ.mode.Restarts' = false → fuse = W64 0) ∧ v.mems = [] ∧
        v.parts = [] ∧ ViewNormal v ∧ v.r = AntSim.accepted I.r ∧ v.qs = I.qs ∧ v.ce = I.ce ∧
        v.rpend = I.sts ∧ v.byE = I.v.byE ∧ RsViewB2 γ.mode { I.rs₂ with steps := [] } v ∧
        I.OkB2 γ.toAntNames j⌝ ∗
      (aliveCloseB2 c γ j n I v ∧ deadCloseB2 c γ j n I v.dur) := by
  iintro Hmid
  iunfold drainMidB2 at Hmid
  icases Hmid with ⟨%x, %g, %hsl, Hrn, Hraw, Hrest, Hgv, Hdur, Hfree, Hdf, #Hce, Hrs, #Hrso, %Hp⟩
  iunfold loopRestB2 at Hrest
  icases Hrest with ⟨%d₁, %ms, %cl, %csl, %role, %applied, %fuse, %dk, %si, %hn, #Hd0, Hms, Hrole, Hhs,
    Hcause, Happl, Hconf, Hkill, Hv, Hdisk, %Hvn, Hstor, %Hsto, Htlb, Hbud, %Hhold, Hmem, #Hhsro,
    %Hpv, #Hcs, #Hrq, %Hc0, #Hlb, #Hxlb, Hco⟩
  icases nodeMemB2_mems_nil γ j n v x g I.rs₂.phs I.rs₂.dur I.rs₂.dur has hbt $$ Hmem with ⟨%Hmn, Hmem⟩
  obtain ⟨hhn, hdkv, hparts⟩ := Hpv.2.2.2.2 has
  subst hdkv
  iexists cl, applied, fuse
  iframe Hrn Hraw Hdf Hce Hrs Hrso Hkill Hcause Happl Hco Hv Hlb Hxlb Hrq
  isplitr
  · ipureintro
    exact ⟨Hpv.2.2.1, Hvn.2.2, Hmn, hparts, Hvn.1, Hp.1, Hp.2.1, Hp.2.2.1, Hp.2.2.2.1, Hp.2.2.2.2.1,
      Hp.2.2.2.2.2.1, Hp.2.2.2.2.2.2⟩
  isplit
  · iunfold aliveCloseB2
    iintro %v' %net' %xnet' %cl' %a' %fuse' %t %ca %r' %ip' %Hv' Hrn Hraw Hkill Hcause Happl Hco Hv
      #Hlb' #Hxlb' #Hrq'
    obtain ⟨hd, hal, hro, hcf, hpa, hme, hN', ha', hf', hrv', hR', hip', hby'⟩ := Hv'
    ihave Hmem := nodeMemB2_view γ j n v v' x g I.rs₂.phs (I.rsA t ca).phs I.rs₂.dur I.rs₂.dur
      (I.rsA t ca).dur I.rs₂.dur false none has hbt (fun _ => ⟨hme.trans Hmn, rfl⟩) $$ Hmem
    iapply nodeOwnB2HD_loop_close c γ j n v' net' xnet' r' [] I.rn (I.rsA t ca) [] ip' x g I.rs₂.dur
      hsl hrv' (by simp only [has, Bool.false_eq_true, ↓reduceIte]; exact hR') (fun _ => ⟨rfl, hip'⟩)
      hby'
    iframe Hrn Hraw Hgv Hdur
    isplitl [Hfree]
    · iright; iexact Hfree
    iunfold loopRestB2
    iexists d₁, ms, cl', csl, role, a', fuse', v.dur, si, hn
    iframe Hd0 Hms Hrole Hhs Hcause Happl Hconf Hkill Hv Hdisk Hstor Htlb Hbud Hmem Hhsro Hcs Hrq' Hlb'
      Hxlb' Hco
    ipureintro
    exact ⟨⟨hN', .inl hd.symm, hf'⟩, Hsto, Hhold, ⟨hal.trans Hpv.1, by rw [hro]; exact Hpv.2.1, ha',
      Hpv.2.2.2.1, fun _ => ⟨by rw [hd]; exact hhn, hd.symm, hpa.trans hparts⟩⟩, hcf.trans Hc0⟩
  · iunfold deadCloseB2
    iintro %v' %cl' %a' %fuse' %t %ca %r' %ip' %Hv' Hrn Hraw Hkill Hcause Happl Hv
    ihave Hmem := nodeMemB2_kill γ j n v x g I.rs₂.phs I.rs₂.dur I.rs₂.dur none $$ Hmem
    ihave Hmem := nodeMemB2_view γ j n v v' x g I.rs₂.phs I.rs₂.phs I.rs₂.dur I.rs₂.dur I.rs₂.dur
      I.rs₂.dur true none has hbt (fun h => absurd h (by decide)) $$ Hmem
    iapply nodeOwnB2HD_dead_intro c γ j n v' d₁ I.rn ms hsl cl' csl role a' fuse' v.dur si (I.rsA t ca)
      [] ip' r' x g I.rs₂.dur hn Hv'.1 Hv'.2.1 Hv'.2.2 Hsto Hhold
    iframe Hd0 Hrn Hms Hrole Hhs Hcause Happl Hconf Hkill Hv Hdisk Hstor Hraw Hgv Hdur Htlb Hbud Hmem
      Hhsro

/-- **`drainDeadB2` opened for the iteration's end**: the `RawNode`, `Advance`'s pieces, the slices,
the kill fields (dead), the cause cell with its pending report, `applied`, the frozen view and its
facts; drained dead at the end (`deadCloseB2`). -/
theorem drainDeadB2_openA (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (n : Loc) (I : DrainIterB1)
    (has : γ.mode.Async' = false) (hbt : γ.mode.Batch' = false) :
    drainDeadB2 (GF := GF) γ j n I ⊢ ∃ (v : AntSim.NodeView) (cl : Loc) (o : Option AntCheck.Event)
      (a fuse : w64) (dk : AntSim.DurW),
      n.[H.node, go!"rn"] ↦ I.rn ∗
      rawNode γ.raft.raftNames γ.R.md I.rn (AntSim.nodeId j) I.rs₂ (rAccepted I.r) I.qs I.ip ∗
      durFrags γ.raft.raftNames (AntSim.nodeId j) I.W ∗ entsRO I.rd.CommittedEntries' I.ce ∗
      readStatesPts I.rd.ReadStates' I.sts ∗ ([∗list] st ∈ I.sts, readStateRaw γ.raft.raftNames st) ∗
      killOwn n true fuse ∗ n.[H.node, go!"cause"] ↦ cl ∗ pendingCause cl o ∗
      n.[H.node, go!"applied"] ↦ a ∗ viewFrag γ.toAntNames j v ∗
      ⌜ViewNormal v ∧ DiskRel v dk ∧ γ.mode.Restarts' = true ∧ v.byE = I.v.byE ∧ v.qs = I.qs ∧
        v.r = AntSim.accepted I.r ∧ I.OkB2 γ.toAntNames j⌝ ∗
      deadCloseB2 c γ j n I dk := by
  iintro Hd
  iunfold drainDeadB2 at Hd
  icases Hd with ⟨%v, %d, %ms, %hsl, %cl, %csl, %role, %applied, %fuse, %dk, %si, %x, %g, %D, %hn, %o,
    #Hd0, Hrn, Hms, Hrole, Hhs, Hcause, Hpc, Happ, Hconf, Hkill, Hv, Hdisk, %Hp, Hstor, %Hsto, Hraw, Hgv,
    Hdur, Htlb, Hbud, %HD, Hmem, #Hhsro, Hdf, #Hce, Hrs, #Hrso⟩
  iexists v, cl, o, applied, fuse, dk
  iframe Hrn Hraw Hdf Hce Hrs Hrso Hkill Hcause Hpc Happ Hv
  isplitr
  · ipureintro; exact Hp
  iunfold deadCloseB2
  iintro %v' %cl' %a' %fuse' %t %ca %r' %ip' %Hv' Hrn Hraw Hkill Hcause Happl Hv
  ihave Hmem := nodeMemB2_view γ j n v v' x g I.rs₂.phs I.rs₂.phs I.rs₂.dur D I.rs₂.dur D true none
    has hbt (fun h => absurd h (by decide)) $$ Hmem
  iapply nodeOwnB2HD_dead_intro c γ j n v' d I.rn ms hsl cl' csl role a' fuse' dk si (I.rsA t ca)
    [] ip' r' x g D hn Hv'.1 Hv'.2.1 Hv'.2.2 Hsto HD
  iframe Hd0 Hrn Hms Hrole Hhs Hcause Happl Hconf Hkill Hv Hdisk Hstor Hraw Hgv Hdur Htlb Hbud Hmem Hhsro

/-- **The `read` reports under B2** (`readsAfterB2`): from the view `v` whose read states to report
are `L` (`Told`), each reported in order where its `emit` records (`report_updB2` at the Sim's
`antSim_readD_in`); then `Φ rest` at a view with `rest` unreported. -/
theorem readsAfterB2_intro (h_vu : view_update.law (GF := GF))
    (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (q : Qp)
    (hinm : ∀ S V net xnet, AntSim.AntSimD γ.R γ.dec S V net xnet →
      AntSim.InMask AntSim.mskB2 γ.R net xnet) (hbat : γ.R.drv.batch = false)
    (Φ : List ReadStateM → IProp GF) :
    ∀ (L : List ReadStateM) (d : Bool) (f : w64) (v : AntSim.NodeView) (net₀ : List Msg)
      (xnet₀ : List XMsg),
    v.rpend = L → AntSim.Told v → (∀ st ∈ L, uint.Z st.Index' < 2 ^ 61) →
    antClusterB2 c γ ∗ sentLb γ.toAntNames net₀ ∗ xsentLb γ.toAntNames xnet₀ ∗ readsOwn γ.toAntNames v ∗
      ([∗list] st ∈ L, readStateRaw γ.raft.raftNames st) ∗ viewFrag γ.toAntNames j v ∗ runLive γ q ∗
      (∀ (v' : AntSim.NodeView) (net : List Msg) (xnet : List XMsg) (rest : List ReadStateM),
        ⌜v' = { v with rpend := rest, reads := v'.reads } ∧ net₀ <+: net ∧ xnet₀ <+: xnet⌝ -∗
        readsOwn γ.toAntNames v' -∗ sentLb γ.toAntNames net -∗ xsentLb γ.toAntNames xnet -∗
        viewFrag γ.toAntNames j v' -∗ runLive γ q -∗ Φ rest) ⊢
    readsAfterB2 γ.strm (AntSim.nameOf (AntSim.nodeId j)) Φ d f L
  | [], _, _, v, net₀, xnet₀, hrp, _, _ => by
    simp only [readsAfterB2]
    iintro ⟨#Hc, #Hlb, #Hxlb, #Hro, -, Hv, Hl, HΦ⟩
    iapply HΦ $$ %v %net₀ %xnet₀ %([] : List ReadStateM) [] Hro Hlb Hxlb Hv Hl
    ipureintro
    exact ⟨by rw [← hrp], List.prefix_refl _, List.prefix_refl _⟩
  | st :: L, d, f, v, net₀, xnet₀, hrp, htold, hidx => by
    simp only [readsAfterB2]
    iintro ⟨#Hc, #Hlb, #Hxlb, #Hro, Hst, Hv, Hl, HΦ⟩
    by_cases he : (emitStep d f).1 = true
    · rw [if_pos he]
      icases (BigSepL.bigSepL_cons).1 $$ Hst with ⟨#Hst1, Hst⟩
      ihave %hfl := reads_fl γ.toAntNames v st $$ [$Hro $Hst1]
      iintro Hr
      have hi := hidx st List.mem_cons_self
      rw [readEv_eq _ st hi]
      iapply report_updB2 h_vu c γ j q v (readView v st L) (AntSim.evRead (AntSim.nodeId j)
        st.RequestCtx' st.Index') net₀ [] xnet₀ [] (fun G0 G => G = G0) _
        (evRead_numsOk _ _ _ hi) (evRead_chgOk _ _ _)
      · intro evs S V net xnet G0 G hpre hlogs hQ hVj _ _
        subst hQ
        refine ⟨?_, hpre.2.2.1, setV_logs hlogs (fun _ h => h) (by rw [← hVj]; exact hlogs j)⟩
        simp only [List.append_nil]
        have := AntSim.antSim_readD_in AntSim.mskB2 mskB2_le_self γ.R γ.dec S V net xnet evs G j st L
          (hinm S V net xnet hpre.2.1) hbat hpre (by rw [hVj]; exact hrp) (by rw [hVj]; exact htold)
          (by rw [hVj]; exact hfl)
        rw [hVj] at this; exact this
      iframe Hc Hlb Hxlb Hv Hl
      isplitl []
      · iapply factsExt_none
      isplitl [Hr]
      · rw [evRead_weight]; iexact Hr
      iintro ⟨Hv, Hl, %net, %xnet, #Hlb2, #Hxlb2, %Hp2⟩
      ihave #Hro2 : readsOwn (GF := GF) γ.toAntNames (readView v st L) $$ [Hro]
      · iunfold readsOwn
        iunfold readsOwn at Hro
        iapply bigSepL_filter_drop
        iexact Hro
      iapply readsAfterB2_intro h_vu c γ j q hinm hbat Φ L (emitStep d f).2.1 (emitStep d f).2.2
        (readView v st L) net xnet rfl htold (fun s hs => hidx s (List.mem_cons_of_mem _ hs))
      iframe Hc Hlb2 Hxlb2 Hro2 Hst Hv Hl
      iintro %v' %net' %xnet' %rest %Hv' Hro' Hlb' Hxlb' Hv Hl
      iapply HΦ $$ %v' %net' %xnet' %rest [] Hro' Hlb' Hxlb' Hv Hl
      ipureintro
      obtain ⟨h1, h2, h3⟩ := Hv'
      exact ⟨h1, Hp2.1.trans h2, Hp2.2.2.1.trans h3⟩
    · rw [if_neg he]
      iapply HΦ $$ %v %net₀ %xnet₀ %(st :: L) [] Hro Hlb Hxlb Hv Hl
      ipureintro
      exact ⟨by rw [← hrp], List.prefix_refl _, List.prefix_refl _⟩

/-- **`reads`' precondition under B2** (alive, fuse `f`): from the cause cell against the view, the
pending report `o` and the reports: the cause's (`causeOwn_reportB2`) where it records, then each read
state's (`readsAfterB2_intro`); where the cause's `emit` kills, the state as it was. -/
theorem reads_preB2 (h_vu : view_update.law (GF := GF))
    (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (q : Qp)
    (hinm : ∀ S V net xnet, AntSim.AntSimD γ.R γ.dec S V net xnet →
      AntSim.InMask AntSim.mskB2 γ.R net xnet) (hbat : γ.R.drv.batch = false)
    (v : AntSim.NodeView) (net₀ : List Msg) (xnet₀ : List XMsg) (cl : Loc) (L : List ReadStateM)
    (f : w64) (hrp : v.rpend = L) (hidx : ∀ st ∈ L, uint.Z st.Index' < 2 ^ 61) :
    antClusterB2 c γ ∗ sentLb γ.toAntNames net₀ ∗ xsentLb γ.toAntNames xnet₀ ∗ readsOwn γ.toAntNames v ∗
        ([∗list] st ∈ L, readStateRaw γ.raft.raftNames st) ∗ causeOwn γ.toAntNames j v cl ∗
        viewFrag γ.toAntNames j v ∗ runLive γ q ⊢
      ∃ o : Option AntCheck.Event, pendingCause cl o ∗
        (if L = [] then afterReadsB2 γ j q v net₀ xnet₀ cl o L [] else
          if (causeStep o false f).1 then
            reports γ.strm (o.toList.map (atNode (AntSim.nameOf (AntSim.nodeId j))))
              (readsAfterB2 γ.strm (AntSim.nameOf (AntSim.nodeId j))
                (afterReadsB2 γ j q v net₀ xnet₀ cl o L) (causeStep o false f).2.1
                (causeStep o false f).2.2 L)
          else afterReadsB2 γ j q v net₀ xnet₀ cl o L L) := by
  iintro ⟨#Hc, #Hlb, #Hxlb, #Hro, #Hst, Hco, Hvf, Hl⟩
  by_cases hL : L = []
  · subst hL
    icases causeOwn_peek γ.toAntNames j v cl $$ Hco with ⟨%o, Hpc, Hcl⟩
    have hv : rvB2 v v.told v.reads [] = v := by cases v; simp_all [rvB2]
    iexists o
    iframe Hpc
    simp only [↓reduceIte]
    iunfold afterReadsB2
    iexists v.told, v.reads, net₀, xnet₀
    rw [hv]
    simp only [↓reduceIte]
    iframe Hro Hlb Hxlb Hvf Hl Hcl
    ipureintro
    exact ⟨fun _ h => absurd rfl h, List.prefix_refl _, List.prefix_refl _⟩
  · by_cases hrec : (if decide (v.byE = go!"recv" ∧ v.told = false) then emitStep false f
        else (true, false, f)).1 = true
    · ihave Hrep := causeOwn_reportB2 h_vu AntSim.mskB2 mskB2_le_self c γ j q v net₀ xnet₀ cl
        (readsAfterB2 γ.strm (AntSim.nameOf (AntSim.nodeId j))
          (afterReadsB2 γ j q v net₀ xnet₀ cl none L)
          (if decide (v.byE = go!"recv" ∧ v.told = false) then emitStep false f else (true, false, f)).2.1
          (if decide (v.byE = go!"recv" ∧ v.told = false) then emitStep false f else (true, false, f)).2.2
          L) hbat hinm $$ [Hco Hvf Hl]
      · iframe Hc Hlb Hxlb Hco Hvf Hl
        iintro %b %net %xnet %Hb #Hlb' #Hxlb' Hvf Hl
        iapply readsAfterB2_intro h_vu c γ j q hinm hbat _ L _ _ { v with told := b } net xnet hrp
          (fun h => Hb.1 h) hidx
        rw [show readsOwn (GF := GF) γ.toAntNames { v with told := b } = readsOwn γ.toAntNames v from rfl]
        iframe Hc Hlb' Hxlb' Hro Hst Hvf Hl
        iintro %v' %net' %xnet' %rest %Hv' #Hro' #Hlb'' #Hxlb'' Hvf Hl
        have hv' : v' = rvB2 v b v'.reads rest := Hv'.1
        iunfold afterReadsB2
        iexists b, v'.reads, net', xnet'
        rw [← hv']
        simp only [hL, ↓reduceIte]
        iframe Hro' Hlb'' Hxlb'' Hvf Hl
        ipureintro
        exact ⟨fun _ _ h => Hb.1 h, Hb.2.2.1.trans Hv'.2.1, Hb.2.2.2.trans Hv'.2.2⟩
      icases Hrep with ⟨%o, Hpc, %Ho, Hrep⟩
      iexists o
      iframe Hpc
      simp only [hL, ↓reduceIte]
      rw [causeStep_isSome o _ Ho false f, if_pos hrec, afterReadsB2_o γ j q v net₀ xnet₀ cl o none hL]
      iexact Hrep
    · icases causeOwn_pendingB2 γ.toAntNames j v cl $$ Hco with ⟨%o, Hpc, %Ho⟩
      iexists o
      iframe Hpc
      simp only [hL, ↓reduceIte]
      rw [causeStep_isSome o _ Ho false f, if_neg hrec]
      iunfold afterReadsB2
      iexists v.told, v.reads, net₀, xnet₀
      rw [show rvB2 v v.told v.reads L = v by cases v; simp_all [rvB2]]
      simp only [hL, ↓reduceIte]
      iframe Hro Hlb Hxlb Hvf Hl
      ipureintro
      exact ⟨fun h _ => h.elim, List.prefix_refl _, List.prefix_refl _⟩

/-- The cause cell after `reads` with a pending report. -/
theorem cell_pendB2 (n cl : Loc) (o : Option AntCheck.Event) (L : List ReadStateM) :
    (if L = [] then iprop(n.[H.node, go!"cause"] ↦ cl ∗ pendingCause (GF := GF) cl o)
      else iprop(n.[H.node, go!"cause"] ↦ null)) ⊢
    ∃ (cl' : Loc) (o' : Option AntCheck.Event), n.[H.node, go!"cause"] ↦ cl' ∗ pendingCause cl' o' := by
  by_cases hL : L = []
  · simp only [hL, ↓reduceIte]
    iintro ⟨Hc, Hpc⟩
    iexists cl, o
    iframe Hc Hpc
  · simp only [hL, ↓reduceIte]
    iintro Hc
    iexists null, none
    iframe Hc
    iunfold pendingCause
    ileft
    ipureintro; exact ⟨rfl, rfl⟩

/-- **A view after `reads`** (alive from `v₂`) as a dead view. -/
theorem afterReadsB2_dv (γ : AntNamesB2) (j : Fin γ.R.N) (q : Qp) (I : DrainIterB1)
    (v₂ : AntSim.NodeView) (net₀ : List Msg) (xnet₀ : List XMsg) (cl : Loc)
    (o : Option AntCheck.Event) (L rest : List ReadStateM) (hN : ViewNormal v₂)
    (hby : v₂.byE = I.v.byE) :
    afterReadsB2 (GF := GF) γ j q v₂ net₀ xnet₀ cl o L rest ⊢ deadViewB2 γ j q I v₂.dur := by
  iintro H
  iunfold afterReadsB2 at H
  icases H with ⟨%b, %R, %net, %xnet, -, -, -, -, Hvf, Hl, -⟩
  iunfold deadViewB2
  iexists rvB2 v₂ b R rest
  iframe Hvf Hl
  ipureintro
  exact ⟨hN, .inl rfl, hby⟩

/-- **`applyCommitted`'s precondition under B2** (after `reads`, its kill fields `d' f'`): the cause
cell with a pending report `o₃` and the reports: dead, nothing; alive, the cause's
(`causeOwn_reportB2`) and the `apply` report (`report_updB2` at `antSim_applyD_in`) where they record. -/
theorem apply_preB2 (h_vu : view_update.law (GF := GF))
    (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (q : Qp) (n : Loc)
    (hinm : ∀ S V net xnet, AntSim.AntSimD γ.R γ.dec S V net xnet →
      AntSim.InMask AntSim.mskB2 γ.R net xnet) (hbat : γ.R.drv.batch = false)
    (hasR : γ.R.md.async = false)
    (I : DrainIterB1) (v₂ : AntSim.NodeView) (net₂ : List Msg) (xnet₂ : List XMsg) (cl : Loc)
    (o : Option AntCheck.Event) (d' : Bool) (f' : w64) (k : Nat)
    (hk : d' = false → k = I.sts.length)
    (hv₂ : v₂.ce = I.ce ∧ v₂.byE = I.v.byE ∧ v₂.mems = [] ∧ v₂.parts = [] ∧ ViewNormal v₂)
    (hceN : ∀ e ∈ I.ce, uint.Z e.Term' < 2 ^ 61 ∧ uint.Z e.Index' < 2 ^ 61) :
    antClusterB2 c γ ∗
        (if I.sts = [] then iprop(n.[H.node, go!"cause"] ↦ cl ∗ pendingCause cl o)
          else iprop(n.[H.node, go!"cause"] ↦ null)) ∗
        afterReadsB2 γ j q v₂ net₂ xnet₂ cl o I.sts (I.sts.drop k) ⊢
      ∃ (cl₃ : Loc) (o₃ : Option AntCheck.Event), n.[H.node, go!"cause"] ↦ cl₃ ∗ pendingCause cl₃ o₃ ∗
        (if I.ce = [] then applyQ0B2 γ j q I v₂ net₂ xnet₂ v₂.dur d' cl₃ o₃ else
          if (causeStep o₃ d' f').1 then
            reports γ.strm (o₃.toList.map (atNode (AntSim.nameOf (AntSim.nodeId j))))
              (if (emitStep (causeStep o₃ d' f').2.1 (causeStep o₃ d' f').2.2).1 then
                iprop(⧗ (I.ce.length + 2) -∗ reports γ.strm
                  [atNode (AntSim.nameOf (AntSim.nodeId j)) (applyEvM I.v.byE I.ce)]
                  (applyQ2B2 γ j q I v₂ net₂ xnet₂))
              else deadViewB2 γ j q I v₂.dur)
          else applyQ0B2 γ j q I v₂ net₂ xnet₂ v₂.dur d' cl₃ o₃) := by
  obtain ⟨hce2, hby2, hmems, hparts, hN⟩ := hv₂
  cases d'
  · rw [hk rfl, List.drop_length]
    iintro ⟨#Hc, Hcell, HQ⟩
    iunfold afterReadsB2 at HQ
    icases HQ with ⟨%b, %R, %net, %xnet, %Hb, #Hro, #Hlb, #Hxlb, Hvf, Hl, Hw⟩
    icases cause_afterReads γ.toAntNames j n cl o I.sts (rvB2 v₂ b R []) (fun hL h => Hb.1 rfl hL h)
      $$ [$Hcell $Hw] with ⟨%cl₂, Hcl, Hco⟩
    have hAR : AfterR v₂ (rvB2 v₂ b R []) I.sts := ⟨b, R, rfl, fun hL h => Hb.1 rfl hL h⟩
    by_cases hce : I.ce = []
    · icases causeOwn_peek γ.toAntNames j _ cl₂ $$ Hco with ⟨%o₃, Hpc, Hw⟩
      iexists cl₂, o₃
      iframe Hcl Hpc
      simp only [hce, ↓reduceIte]
      iunfold applyQ0B2
      simp only [Bool.false_eq_true, hce, ↓reduceIte]
      iexists rvB2 v₂ b R [], net, xnet
      iframe Hro Hlb Hxlb Hvf Hl Hw
      ipureintro; exact ⟨hAR, Hb.2.1, Hb.2.2⟩
    · simp only [hce, ↓reduceIte]
      by_cases hrec : (if decide ((rvB2 v₂ b R []).byE = go!"recv" ∧ (rvB2 v₂ b R []).told = false)
          then emitStep false f' else (true, false, f')).1 = true
      · generalize hCS : (if decide ((rvB2 v₂ b R []).byE = go!"recv" ∧ (rvB2 v₂ b R []).told = false)
          then emitStep false f' else (true, false, f')) = CS at hrec
        ihave Hrep := causeOwn_reportB2 h_vu AntSim.mskB2 mskB2_le_self c γ j q (rvB2 v₂ b R []) net
          xnet cl₂
          (if (emitStep CS.2.1 CS.2.2).1 then
            iprop(⧗ (I.ce.length + 2) -∗ reports γ.strm
              [atNode (AntSim.nameOf (AntSim.nodeId j)) (applyEvM I.v.byE I.ce)]
              (applyQ2B2 γ j q I v₂ net₂ xnet₂))
          else deadViewB2 γ j q I v₂.dur) hbat hinm $$ [Hco Hvf Hl]
        · iframe Hc Hlb Hxlb Hco Hvf Hl
          iintro %b' %net' %xnet' %Hb' #Hlb' #Hxlb' Hvf Hl
          by_cases he : (emitStep CS.2.1 CS.2.2).1 = true
          · rw [if_pos he]
            iintro Hr
            have hev : atNode (AntSim.nameOf (AntSim.nodeId j)) (applyEvM I.v.byE I.ce) =
                AntSim.evApply (AntSim.nodeId j) v₂.byE v₂.ce := by
              rw [hby2, hce2]; exact applyEv_eq _ _ hceN
            rw [hev]
            have hceN2 : ∀ e ∈ v₂.ce, uint.Z e.Term' < 2 ^ 61 ∧ uint.Z e.Index' < 2 ^ 61 := by
              rw [hce2]; exact hceN
            iapply report_updB2 h_vu c γ j q { rvB2 v₂ b R [] with told := b' }
              (applyView { rvB2 v₂ b R [] with told := b' }) (AntSim.evApply (AntSim.nodeId j) v₂.byE v₂.ce)
              net' [] xnet' [] (fun G0 G => G = G0) _ (evApply_numsOk_b1 hceN2) (evApply_chgOk _ _ _)
            · intro evs S V net0 xnet0 G0 G hpre hlogs hQ hVj _ _
              subst hQ
              refine ⟨?_, hpre.2.2.1, setV_logs hlogs (fun _ h => h) (by rw [← hVj]; exact hlogs j)⟩
              simp only [List.append_nil]
              have := AntSim.antSim_applyD_in AntSim.mskB2 mskB2_le_self γ.R γ.dec S V net0 xnet0 evs G j
                hpre hasR hbat (by rw [hVj]; exact hmems) (by rw [hVj]; exact hparts)
                (by rw [hVj]; show v₂.ce ≠ []; rw [hce2]; exact hce)
              rw [hVj] at this; exact this
            iframe Hc Hlb' Hxlb' Hvf Hl
            isplitl []
            · iapply factsExt_none
            isplitl [Hr]
            · rw [evApply_weight_b1, hce2]; iexact Hr
            iintro ⟨Hvf, Hl, %net'', %xnet'', #Hlb'', #Hxlb'', %Hp⟩
            iunfold applyQ2B2
            iexists rvB2 v₂ b R [], b', net'', xnet''
            iframe Hro Hlb'' Hxlb'' Hvf Hl
            ipureintro
            exact ⟨hAR, Hb'.1, Hb.2.1.trans (Hb'.2.2.1.trans Hp.1), Hb.2.2.trans (Hb'.2.2.2.trans Hp.2.2.1)⟩
          · rw [if_neg he]
            iunfold deadViewB2
            iexists { rvB2 v₂ b R [] with told := b' }
            iframe Hvf Hl
            ipureintro; exact ⟨hN, .inl rfl, hby2⟩
        icases Hrep with ⟨%o₃, Hpc, %Ho, Hrep⟩
        iexists cl₂, o₃
        iframe Hcl Hpc
        rw [causeStep_isSome o₃ _ Ho false f', hCS, if_pos hrec]
        iexact Hrep
      · icases causeOwn_pendingB2 γ.toAntNames j (rvB2 v₂ b R []) cl₂ $$ Hco with ⟨%o₃, Hpc, %Ho⟩
        iexists cl₂, o₃
        iframe Hcl Hpc
        rw [causeStep_isSome o₃ _ Ho false f', if_neg hrec]
        iunfold applyQ0B2
        simp only [Bool.false_eq_true, hce, ↓reduceIte]
        iunfold deadViewB2
        iexists rvB2 v₂ b R []
        iframe Hvf Hl
        ipureintro; exact ⟨hN, .inl rfl, hby2⟩
  · iintro ⟨#Hc, Hcell, HQ⟩
    ihave Hdv := afterReadsB2_dv γ j q I v₂ net₂ xnet₂ cl o I.sts (I.sts.drop k) hN hby2 $$ HQ
    icases cell_pendB2 n cl o I.sts $$ Hcell with ⟨%cl₃, %o₃, Hcl, Hpc⟩
    iexists cl₃, o₃
    iframe Hcl Hpc
    unfold applyQ0B2
    simp only [↓reduceIte]
    by_cases hce : I.ce = []
    · simp only [hce, ↓reduceIte]; iexact Hdv
    · simp only [hce, ↓reduceIte]
      cases o₃ with
      | none =>
        rw [causeStepR_none]
        simp only [↓reduceIte, Option.toList, List.map_nil, reports]
        rw [emitStepR_dead]
        simp only [Bool.false_eq_true, ↓reduceIte]
        iexact Hdv
      | some e =>
        rw [causeStepR_some, emitStepR_dead]
        simp only [Bool.false_eq_true, ↓reduceIte]
        iexact Hdv

/-- `reads`' precondition for a dead node (nothing recorded; the caller's state `emp`). -/
theorem readsPre_dead (γr : GName) (nm : AntCheck.Str) (g : AntCheck.Event → AntCheck.Event)
    (o : Option AntCheck.Event) (f : w64) (L : List ReadStateM) :
    ⊢ (if L = [] then iprop(emp) else
        if (causeStep o true f).1 then
          reports (GF := GF) γr (o.toList.map g)
            (readsAfterB2 γr nm (fun _ => iprop(emp)) (causeStep o true f).2.1 (causeStep o true f).2.2 L)
        else iprop(emp)) := by
  by_cases hL : L = []
  · rw [if_pos hL]; exact .rfl
  · rw [if_neg hL]
    cases o with
    | none =>
      rw [causeStepR_none]
      simp only [↓reduceIte, Option.toList, List.map_nil, reports]
      rw [readsAfterB2_dead]
      exact .rfl
    | some e =>
      rw [causeStepR_some, emitStepR_dead]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact .rfl

/-- `applyCommitted`'s precondition for a dead node (nothing recorded; the caller's states `emp`). -/
theorem applyPre_dead (γr : GName) (g : AntCheck.Event → AntCheck.Event) (X : IProp GF)
    (o : Option AntCheck.Event) (f : w64) (es : List EntryM) :
    ⊢ (if es = [] then iprop(emp) else
        if (causeStep o true f).1 then
          reports (GF := GF) γr (o.toList.map g)
            (if (emitStep (causeStep o true f).2.1 (causeStep o true f).2.2).1 then X else iprop(emp))
        else iprop(emp)) := by
  by_cases hL : es = []
  · rw [if_pos hL]; exact .rfl
  · rw [if_neg hL]
    cases o with
    | none =>
      rw [causeStepR_none]
      simp only [↓reduceIte, Option.toList, List.map_nil, reports]
      rw [emitStepR_dead]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact .rfl
    | some e =>
      rw [causeStepR_some, emitStepR_dead]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact .rfl

/-- `applyCommitted`'s post for a dead node: the kill flag set, the cells. -/
theorem applyPost_dead (n : Loc) (o : Option AntCheck.Event) (f : w64) (es : List EntryM) (a : w64)
    (cl : Loc) (P Q : IProp GF) :
    (if es = [] then iprop(killOwn (GF := GF) n true f ∗ n.[H.node, go!"applied"] ↦ a ∗
        n.[H.node, go!"cause"] ↦ cl ∗ P)
      else iprop(killOwn n (emitStep (causeStep o true f).2.1 (causeStep o true f).2.2).2.1
          (emitStep (causeStep o true f).2.1 (causeStep o true f).2.2).2.2 ∗
        n.[H.node, go!"applied"] ↦ (es.getLast?.map (·.Index')).getD a ∗
        n.[H.node, go!"cause"] ↦ null ∗ Q)) ⊢
    ∃ (f' a' : w64) (cl' : Loc), killOwn n true f' ∗ n.[H.node, go!"applied"] ↦ a' ∗
      n.[H.node, go!"cause"] ↦ cl' := by
  by_cases hL : es = []
  · rw [if_pos hL]
    iintro ⟨Hk, Ha, Hc, -⟩
    iexists f, a, cl
    iframe Hk Ha Hc
  · rw [if_neg hL, applyKill_dead]
    iintro ⟨Hk, Ha, Hc, -⟩
    iexists _, _, null
    iframe Hk Ha Hc

/-- A dead view from any of `applyCommitted`'s states but the alive `Q₀`. -/
theorem applyQ_dead (γ : AntNamesB2) (j : Fin γ.R.N) (q : Qp) (I : DrainIterB1)
    (v₂ : AntSim.NodeView) (net₂ : List Msg) (xnet₂ : List XMsg) (d' : Bool) (cl : Loc)
    (o : Option AntCheck.Event) (b₁ b₂ : Bool) (hce : I.ce ≠ []) (hN : ViewNormal v₂)
    (hby : v₂.byE = I.v.byE) :
    (if b₁ then (if b₂ then applyQ2B2 (GF := GF) γ j q I v₂ net₂ xnet₂ else deadViewB2 γ j q I v₂.dur)
      else applyQ0B2 γ j q I v₂ net₂ xnet₂ v₂.dur d' cl o) ⊢ deadViewB2 γ j q I v₂.dur := by
  have hq0 : applyQ0B2 (GF := GF) γ j q I v₂ net₂ xnet₂ v₂.dur d' cl o = deadViewB2 γ j q I v₂.dur := by
    unfold applyQ0B2; cases d' <;> simp [hce]
  rw [hq0]
  cases b₁
  · exact .rfl
  cases b₂
  · exact .rfl
  simp only [↓reduceIte]
  iintro H
  iunfold applyQ2B2 at H
  icases H with ⟨%v₃, %b, %net, %xnet, %Hv, -, -, -, Hvf, Hl⟩
  iunfold deadViewB2
  iexists applyView { v₃ with told := b }
  iframe Hvf Hl
  ipureintro
  obtain ⟨⟨b0, R0, rfl, -⟩, -⟩ := Hv
  exact ⟨hN, .inl rfl, hby⟩

/-- What the iteration's end gives `drain`'s continuation: the run's liveness share back, and the next
loop head or the drained dead node. -/
abbrev tailOutB2 (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (n : Loc) (q : Qp) (I : DrainIterB1) :
    IProp GF :=
  iprop(runLive γ q ∗ ∃ (v' : AntSim.NodeView) (net' : List Msg) (xnet' : List XMsg) (r'' : RState),
    (nodeOwnB2 c γ j n v' (.loop net' xnet' r'' []) ∗ ⌜v'.byE = I.v.byE⌝) ∨
      (nodeOwnB2HD c γ j n v' .drained none true ∗ ⌜v'.byE = I.v.byE⌝))

/-- **Drained dead** at the end (`deadCloseB2` at a dead view). -/
theorem dead_finishB2 (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (n : Loc) (q : Qp) (I : DrainIterB1)
    (dk : AntSim.DurW) (f a t : w64) (ca : Nat) (cl : Loc) (r' : RState) (ip' : Nat)
    (hre : γ.mode.Restarts' = true) :
    deadViewB2 (GF := GF) γ j q I dk ∗ killOwn n true f ∗ n.[H.node, go!"applied"] ↦ a ∗
        n.[H.node, go!"cause"] ↦ cl ∗ n.[H.node, go!"rn"] ↦ I.rn ∗
        rawNode γ.raft.raftNames γ.R.md I.rn (AntSim.nodeId j) (I.rsA t ca) r' [] ip' ∗
        deadCloseB2 c γ j n I dk ⊢
      tailOutB2 c γ j n q I := by
  unfold tailOutB2
  iintro ⟨Hdv, Hk, Ha, Hc, Hrn, Hraw, Hdc⟩
  iunfold deadViewB2 at Hdv
  icases Hdv with ⟨%v', Hvf, Hl, %Hv'⟩
  iframe Hl
  iexists v', [], [], r'
  iright
  iunfold deadCloseB2 at Hdc
  isplitl
  · iapply Hdc $$ %v' %cl %a %f %t %ca %r' %ip' [] Hrn Hraw Hk Hc Ha Hvf
    ipureintro; exact ⟨Hv'.1, Hv'.2.1, hre⟩
  · ipureintro; exact Hv'.2.2

/-- **The next loop head** at the end (`aliveCloseB2`). -/
theorem alive_finishB2 (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (n : Loc) (q : Qp) (I : DrainIterB1)
    (v₂ v' : AntSim.NodeView) (net' : List Msg) (xnet' : List XMsg) (cl' : Loc) (a' f'' t : w64)
    (ca : Nat) (r' : RState) (ip' : Nat)
    (hpure : v'.dur = v₂.dur ∧ v'.alive = v₂.alive ∧ AntSim.roleS v' = AntSim.roleS v₂ ∧
      v'.conf = v₂.conf ∧ v'.parts = v₂.parts ∧ v'.mems = v₂.mems ∧ ViewNormal v' ∧
      uint.nat a' = v'.delivered.length ∧ (γ.mode.Restarts' = false → f'' = W64 0) ∧
      RsViewB2 γ.mode (I.rsA t ca) v' ∧
      AntSim.ReachIn AntSim.mskB2 γ.R γ.dec (AdmFold γ.dec γ.R.c0) net' xnet' j v' r' ∧
      ip' = lcpLen v'.r.p.log r'.p.log ∧ ByOkB2 v'.byE)
    (hby : v'.byE = I.v.byE) :
    viewFrag (GF := GF) γ.toAntNames j v' ∗ runLive γ q ∗ sentLb γ.toAntNames net' ∗
        xsentLb γ.toAntNames xnet' ∗ readsOwn γ.toAntNames v' ∗ causeOwn γ.toAntNames j v' cl' ∗
        killOwn n false f'' ∗ n.[H.node, go!"applied"] ↦ a' ∗ n.[H.node, go!"cause"] ↦ cl' ∗
        n.[H.node, go!"rn"] ↦ I.rn ∗
        rawNode γ.raft.raftNames γ.R.md I.rn (AntSim.nodeId j) (I.rsA t ca) r' [] ip' ∗
        aliveCloseB2 c γ j n I v₂ ⊢
      tailOutB2 c γ j n q I := by
  unfold tailOutB2
  iintro ⟨Hvf, Hl, Hlb, Hxlb, Hro, Hco, Hk, Ha, Hc, Hrn, Hraw, Hac⟩
  iunfold aliveCloseB2 at Hac
  iframe Hl
  iexists v', net', xnet', r'
  ileft
  isplitl
  · unfold nodeOwnB2 nodeOwnB2H
    iexists false
    iapply Hac $$ %v' %net' %xnet' %cl' %a' %f'' %t %ca %r' %ip' [] Hrn Hraw Hk Hc Ha Hco Hvf Hlb Hxlb Hro
    ipureintro; exact hpure
  · ipureintro; exact hby

/-- **The iteration's end closed** (alive start): from `applyCommitted`'s post, the `RawNode` after
`Advance` and the two closes, by the kill fields after `applyCommitted`. -/
theorem final_closeB2 (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (n : Loc) (q : Qp) (I : DrainIterB1)
    (v₂ : AntSim.NodeView) (net₂ : List Msg) (xnet₂ : List XMsg) (d' : Bool) (f' : w64)
    (cl₃ : Loc) (o₃ : Option AntCheck.Event) (a t : w64) (ca : Nat) (r' : RState) (ip' : Nat)
    (hz : γ.mode.Restarts' = false → d' = false ∧ f' = W64 0)
    (ha : uint.nat a = v₂.delivered.length)
    (hlast : I.ce ≠ [] →
      uint.nat ((I.ce.getLast?.map (·.Index')).getD a) = (v₂.delivered ++ v₂.ce).length)
    (hv : v₂.ce = I.ce ∧ v₂.pend = [] ∧ v₂.xpend = [] ∧ v₂.byE = I.v.byE ∧ ViewNormal v₂ ∧
      RsViewB2 γ.mode { I.rs₂ with steps := [] } v₂ ∧ AntSim.DrainBy I.v.byE ∧ ByOkB2 I.v.byE)
    (hadv : AdvanceEndR (AdmFold γ.dec γ.R.c0) γ.dec (γ.R.k j) (AntSim.nodeId j) v₂.r v₂.qs r')
    (hns : γ.R.md.snapshots = false →
      AntSim.AdvanceNoSnap (AdmFold γ.dec γ.R.c0) γ.dec (γ.R.k j) (AntSim.nodeId j) v₂.r v₂.qs r')
    (hip : ip' = lcpLen v₂.r.p.log r'.p.log) :
    (if I.ce = [] then iprop(killOwn (GF := GF) n d' f' ∗ n.[H.node, go!"applied"] ↦ a ∗
        n.[H.node, go!"cause"] ↦ cl₃ ∗ pendingCause cl₃ o₃ ∗
        applyQ0B2 γ j q I v₂ net₂ xnet₂ v₂.dur d' cl₃ o₃)
      else iprop(killOwn n (emitStep (causeStep o₃ d' f').2.1 (causeStep o₃ d' f').2.2).2.1
          (emitStep (causeStep o₃ d' f').2.1 (causeStep o₃ d' f').2.2).2.2 ∗
        n.[H.node, go!"applied"] ↦ (I.ce.getLast?.map (·.Index')).getD a ∗
        n.[H.node, go!"cause"] ↦ null ∗
        (if (causeStep o₃ d' f').1 then
          (if (emitStep (causeStep o₃ d' f').2.1 (causeStep o₃ d' f').2.2).1 then
            applyQ2B2 γ j q I v₂ net₂ xnet₂ else deadViewB2 γ j q I v₂.dur)
          else applyQ0B2 γ j q I v₂ net₂ xnet₂ v₂.dur d' cl₃ o₃))) ∗
      n.[H.node, go!"rn"] ↦ I.rn ∗
      rawNode γ.raft.raftNames γ.R.md I.rn (AntSim.nodeId j) (I.rsA t ca) r' [] ip' ∗
      (aliveCloseB2 c γ j n I v₂ ∧ deadCloseB2 c γ j n I v₂.dur) ⊢
    tailOutB2 c γ j n q I := by
  obtain ⟨hce2, hpd, hxpd, hby2, hN, hrv, hdb, hbyok⟩ := hv
  have hdb2 : AntSim.DrainBy v₂.byE := by rw [hby2]; exact hdb
  have hbyok2 : ByOkB2 v₂.byE := by rw [hby2]; exact hbyok
  have hre_of : ∀ (h : γ.mode.Restarts' = false → False), γ.mode.Restarts' = true := fun h => by
    cases hr : γ.mode.Restarts'
    · exact (h hr).elim
    · rfl
  by_cases hce : I.ce = []
  · rw [if_pos hce]
    cases d'
    · unfold applyQ0B2
      simp only [Bool.false_eq_true, hce, ↓reduceIte]
      iintro ⟨⟨Hk, Ha, Hcl, Hpc, HQ⟩, Hrn, Hraw, Hcl2⟩
      icases HQ with ⟨%v₃, %net, %xnet, %Hv3, #Hro, #Hlb, #Hxlb, Hvf, Hl, Hw⟩
      obtain ⟨⟨b, R, rfl, -⟩, -, -⟩ := Hv3
      ihave Hco := Hw $$ Hpc
      icases Hcl2 with ⟨Hal, -⟩
      have hrv3 : RsViewB2 γ.mode (I.rsA t ca) (rvB2 v₂ b R []) := by
        unfold RsViewB2 at hrv ⊢; exact ⟨hrv.1, rfl, rfl, hrv.2.2.2.1, hrv.2.2.2.2⟩
      have hR3 : AntSim.ReachIn AntSim.mskB2 γ.R γ.dec (AdmFold γ.dec γ.R.c0) net xnet j
          (rvB2 v₂ b R []) r' :=
        .advance _ _ hpd hxpd (by show v₂.ce = []; rw [hce2]; exact hce) rfl hdb2 hadv hns
      iapply alive_finishB2 c γ j n q I v₂ (rvB2 v₂ b R []) net xnet cl₃ a f' t ca r' ip'
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, hN, ha, fun h => (hz h).2, hrv3, hR3, hip, hbyok2⟩ hby2
      iframe Hvf Hl Hlb Hxlb Hro Hco Hk Ha Hcl Hrn Hraw Hal
    · unfold applyQ0B2
      simp only [↓reduceIte]
      iintro ⟨⟨Hk, Ha, Hcl, -, HQ⟩, Hrn, Hraw, Hcl2⟩
      icases Hcl2 with ⟨-, Hdc⟩
      iapply dead_finishB2 c γ j n q I v₂.dur f' a t ca cl₃ r' ip'
        (hre_of fun h => by have := (hz h).1; cases this)
      iframe HQ Hk Ha Hcl Hrn Hraw Hdc
  · rw [if_neg hce]
    cases d'
    · cases hE : (emitStep (causeStep o₃ false f').2.1 (causeStep o₃ false f').2.2).2.1
      · obtain ⟨h1, h2⟩ := applyKill_alive hE
        rw [h1, h2]
        simp only [↓reduceIte]
        iintro ⟨⟨Hk, Ha, Hcl, HQ⟩, Hrn, Hraw, Hcl2⟩
        iunfold applyQ2B2 at HQ
        icases HQ with ⟨%v₃, %b', %net, %xnet, %Hv3, #Hro, #Hlb, #Hxlb, Hvf, Hl⟩
        obtain ⟨⟨b, R, rfl, -⟩, hb', -, -⟩ := Hv3
        icases Hcl2 with ⟨Hal, -⟩
        ihave Hco : causeOwn (GF := GF) γ.toAntNames j (applyView { rvB2 v₂ b R [] with told := b' })
            null $$ []
        · iapply (causeOwn_told (GF := GF) γ.toAntNames j
            (applyView { rvB2 v₂ b R [] with told := b' }) hb')
        have hfz : γ.mode.Restarts' = false →
            (emitStep (causeStep o₃ false f').2.1 (causeStep o₃ false f').2.2).2.2 = W64 0 := fun h => by
          have hf0 := (hz h).2
          rw [applyKill_zero o₃ f' (by rw [hf0]; rfl)]
          exact hf0
        have hrv3 : RsViewB2 γ.mode (I.rsA t ca) (applyView { rvB2 v₂ b R [] with told := b' }) := by
          unfold RsViewB2 at hrv ⊢
          refine ⟨?_, rfl, rfl, hrv.2.2.2.1, hrv.2.2.2.2⟩
          show I.rs₂.delivered = (v₂.delivered ++ v₂.ce) ++ []
          rw [List.append_nil]; exact hrv.1
        have hR3 : AntSim.ReachIn AntSim.mskB2 γ.R γ.dec (AdmFold γ.dec γ.R.c0) net xnet j
            (applyView { rvB2 v₂ b R [] with told := b' }) r' :=
          .advance _ _ hpd hxpd rfl rfl hdb2 hadv hns
        iapply alive_finishB2 c γ j n q I v₂ (applyView { rvB2 v₂ b R [] with told := b' }) net xnet null
          _ _ t ca r' ip' ⟨rfl, rfl, rfl, rfl, rfl, rfl, hN, hlast hce, hfz, hrv3, hR3, hip, hbyok2⟩ hby2
        rw [show readsOwn (GF := GF) γ.toAntNames (applyView { rvB2 v₂ b R [] with told := b' }) =
          readsOwn γ.toAntNames (rvB2 v₂ b R []) from rfl]
        iframe Hvf Hl Hlb Hxlb Hro Hco Hk Ha Hcl Hrn Hraw Hal
      · iintro ⟨⟨Hk, Ha, Hcl, HQ⟩, Hrn, Hraw, Hcl2⟩
        ihave HQ := applyQ_dead γ j q I v₂ net₂ xnet₂ false cl₃ o₃ _ _ hce hN hby2 $$ HQ
        icases Hcl2 with ⟨-, Hdc⟩
        iapply dead_finishB2 c γ j n q I v₂.dur _ _ t ca null r' ip'
          (hre_of fun h => by
            have hf0 := (hz h).2
            rw [applyKill_zero o₃ f' (by rw [hf0]; rfl)] at hE
            cases hE)
        iframe HQ Hk Ha Hcl Hrn Hraw Hdc
    · rw [applyKill_dead]
      iintro ⟨⟨Hk, Ha, Hcl, HQ⟩, Hrn, Hraw, Hcl2⟩
      ihave HQ := applyQ_dead γ j q I v₂ net₂ xnet₂ true cl₃ o₃ _ _ hce hN hby2 $$ HQ
      icases Hcl2 with ⟨-, Hdc⟩
      iapply dead_finishB2 c γ j n q I v₂.dur _ _ t ca null r' ip'
        (hre_of fun h => by have := (hz h).1; cases this)
      iframe HQ Hk Ha Hcl Hrn Hraw Hdc

end laws

/-! ## The iteration's end -/

attribute [-instance] pure_wp_slice_for_range

section tail
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]

set_option maxHeartbeats 8000000 in
/-- **`drainAdvanceB2.stmt`**: alive (`drainMidB2_openA`): `reads` (`reads_preB2`),
`applyCommitted` (`apply_preB2`), `Advance` and `sent`, closed by the kill fields
(`final_closeB2`); dead (`drainDeadB2_openA`): nothing recorded, `Advance`, `sent`, drained dead. -/
theorem drainAdvanceB2
    (h_vu : view_update.law (GF := GF))
    (h_wf : rawNode_wf.law (GF := GF) (hG := hG))
    (wp_reads : node.reads.specB2 (GF := GF) (hG := hG))
    (wp_applyCommitted : node.applyCommitted.specB2 (GF := GF) (hG := hG))
    (wp_Advance : RawNode.Advance.apiSpec (GF := GF) (hG := hG))
    (wp_sent : node.sent.spec (GF := GF) (hG := hG)) :
    drainAdvanceB2.stmt (GF := GF) (hG := hG) := by
  intro np bp rdp c n γ j I v₂ net₂ xnet₂ qp Φ has hbt hspl
  iintro ⟨#Hpkg, #Hc, #Hn, %Hb2, Hnp, Hbp, Hrdp, Hsent, Hexit, Hst, HΦ⟩
  ihave #Hc' := Hc
  iunfold antClusterB2 at Hc'
  icases Hc' with ⟨%cfg, %r, %ns, %stop, -, -, %Hmode, -, -, -, -, -, -, -, -, -, -, -, -, -, %Hγ, -⟩
  obtain ⟨hs, hcc, hfw⟩ := rMd_flags_b2 Hmode.2 Hb2
  obtain ⟨hasR, hbtR⟩ := rMd_sync_b2 Hmode.2 has hbt
  have hinm := inMask_b2_run (dec := γ.dec) Hmode.2 Hb2 has hspl
  have htr : γ.raft.raftNames.reTrace = none := Hγ.2.2.2.2.2.1
  have hkp : γ.R.md.prevote = false → (γ.R.k j).prevote = false := fun hpv => by
    cases h : (γ.R.k j).prevote
    · rfl
    · have := γ.R.hpv j h; rw [hpv] at this; cases this
  iunfold nodeExitB2 at Hexit
  icases Hexit with ⟨Hl, Hadd⟩
  unfold github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node.drain.tailE
  icases Hst with (⟨Hmid, %Hpx⟩ | Hdead)
  · -- alive after the send loop
    icases drainMidB2_openA c γ j n I v₂ net₂ xnet₂ has hbt $$ Hmid with ⟨%cl, %a, %fuse, Hrn, Hraw,
      Hdf, #Hce, Hrs, #Hrso, Hk, Hcl, Happ, Hco, Hvf, #Hlb, #Hxlb, #Hro, %Hv, Hclose⟩
    obtain ⟨ha, hfz, hmems, hparts, hN, hvr, hvqs, hvce, hvrp, hvby, hrv, hok⟩ := Hv
    imod drain_peekB2 h_vu c γ j qp v₂ $$ [$Hc $Hvf $Hl] with ⟨%Hpk, Hvf, Hl⟩
    obtain ⟨S₀, netS, hok0⟩ := Hpk
    have hnpv : ∀ md, md = γ.R.md → md.prevote = false → ∀ q ∈ I.qs, q.ty ≠ .preVoteResp := by
      rintro md rfl hpv q hq
      exact noPreVoteResp_of_nodeOkD hok0 (hkp hpv) q (by rw [hvqs]; exact hq)
    obtain ⟨-, hk, hbyok, -, hout, hip, -, -, -, -, -, hnums, hidx, hdb⟩ := hok
    ihave ⟨%Hwf, Hraw⟩ := h_wf γ.R.md hs hcc hasR γ.raft.raftNames I.rn (AntSim.nodeId j) I.rs₂
      (rAccepted I.r) I.qs I.ip $$ Hraw
    have hlidx : AntSim.LogIdx I.r.p.log := logIdx_of_wf Hwf.1
    have hpre : I.rs.delivered ++ I.ce <+: I.r.p.log := hout.2.2.2.2.2.2.1
    have hfullN : AllNormal (rAccepted I.r).full := by
      have := hN.1; rw [hvr] at this; exact this
    have hlogN : AllNormal I.r.p.log := fun e he => hfullN e (List.mem_append_right _ he)
    have hceN : ∀ e ∈ I.ce, uint.Z e.Term' < 2 ^ 61 ∧ uint.Z e.Index' < 2 ^ 61 := fun e he =>
      hnums.2.2.2.2 e (hpre.subset (List.mem_append_right _ he))
    have hceNorm : AllNormal I.ce := fun e he => hlogN e (hpre.subset (List.mem_append_right _ he))
    have hdlv2 : v₂.delivered = I.rs.delivered := by
      have h : I.rs.delivered ++ I.ce = v₂.delivered ++ v₂.ce := hrv.1
      rw [hvce] at h; exact (List.append_cancel_right h).symm
    -- `reads`
    icases reads_preB2 h_vu c γ j qp hinm hbtR v₂ net₂ xnet₂ cl I.sts fuse hvrp hidx
      $$ [$Hc $Hlb $Hxlb $Hro $Hrso $Hco $Hvf $Hl] with ⟨%o, Hpc, Hrep⟩
    wp_auto
    wp_apply wp_reads c γ n j I.rd I.sts cl o (afterReadsB2 γ j qp v₂ net₂ xnet₂ cl o I.sts) false fuse
      $$ [$Hpkg $Hc $Hn $Hk $Hrs $Hcl $Hpc $Hrep] as %d' %f' %k ⟨Hk, -, Hcc, HQ, %Hrd⟩
    have hz1 : γ.mode.Restarts' = false → d' = false ∧ f' = W64 0 := fun h => by
      have h0 := hfz h
      obtain ⟨e1, e2⟩ := Hrd.2.2 (by rw [h0]; rfl)
      exact ⟨e1, e2.trans h0⟩
    -- `applyCommitted`
    icases apply_preB2 h_vu c γ j qp n hinm hbtR hasR I v₂ net₂ xnet₂ cl o d' f' k Hrd.1
      ⟨hvce, hvby, hmems, hparts, hN⟩ hceN $$ [$Hc $Hcc $HQ] with ⟨%cl₃, %o₃, Hcl, Hpc, Hrep⟩
    ihave ⟨%els, #Hsl, #Hbig⟩ := entsRO_open_a _ _ $$ Hce
    wp_apply wp_applyCommitted c γ n j I.v.byE I.rd.CommittedEntries' DFrac.discard els I.ce a cl₃ o₃
      (applyQ0B2 γ j qp I v₂ net₂ xnet₂ v₂.dur d' cl₃ o₃) (deadViewB2 γ j qp I v₂.dur)
      (applyQ2B2 γ j qp I v₂ net₂ xnet₂) d' f' hceNorm
      $$ [$Hpkg $Hc $Hn $Hk $Hsl $Hbig $Happ $Hcl $Hpc $Hrep] as ⟨-, -, Hpost⟩
    -- `Advance` and `sent`
    ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
    · iPkgInit
    ihave Hret : loanRet (GF := GF) I.rs₂ $$ []
    · unfold loanRet DrainIterB1.rs₂; simp only; iempintro
    ihave #HA1 : □ (⌜I.rs₂.slent = none⌝ -∗ cfgKeepIn γ.raft.raftNames I.rs₂.mode I.rs₂.delivered
        I.rs₂.capplied I.rs₂.delivered.length I.rs₂.cfg) $$ []
    · imodintro; iintro -
      iapply cfgKeepIn_noConf
      exact noConf_of_normal (fun e he => hlogN e (hpre.subset he)) _ _
    ihave Hdf : durFrags (GF := GF) γ.raft.raftNames (AntSim.nodeId j) I.rs₂.bw $$ [Hdf]
    · rw [show I.rs₂.bw = I.W from rfl]; iexact Hdf
    wp_apply wp_Advance γ.R.md hs hcc hasR γ.raft.raftNames I.rn (AntSim.nodeId j) I.rs₂
        (rAccepted I.r) I.qs I.ip I.rd (fun _ => rfl) rfl (fun h => absurd rfl (h γ.R.md))
        (fun h => absurd htr h) hnpv
        $$ [$Hrpkg $Hraw $Hret $HA1 $Hdf] as %t %ca %r' %ip' ⟨Hraw, -, -, -, -, %Hend⟩
    obtain ⟨hadvF, hipF⟩ := Hend γ.R.md rfl htr
    obtain ⟨hadvR, hns⟩ := hadvF (AdmFold γ.dec γ.R.c0) γ.dec
      (CfgKeep.of_noConf (noConf_of_normal hfullN _ _))
    ihave Hraw : rawNode (GF := GF) γ.raft.raftNames γ.R.md I.rn (AntSim.nodeId j) (I.rsA t ca) r' []
        ip' $$ [Hraw]
    · rw [show advRS I.rs₂ t ca = I.rsA t ca from advRS_none t ca rfl]; iexact Hraw
    iunfold drainSentB1 at Hsent
    icases Hsent with ⟨Hsl2, Hall, %Hns⟩
    wp_apply (wp_slice_range_ro (V := Loc) _ I.rd.Messages' (I.ms.map QMsg.loc) (DFrac.own 1) _
      (fun _ => iprop(∃ x : Loc, m_ptr ↦ x ∗ np ↦ n ∗
        [∗list] q ∈ I.ms, msgPtsC (GF := GF) q.loc DFrac.discard DFrac.discard false q.st)))
      $$ Hsl2 [Hnp m Hall]
    · iexists _
      iframe
    · imodintro
      iintro %i %x %hx ⟨%x0, Hm, Hnp, Hall⟩ Hs
      have hi : i < I.ms.length := by
        have := (List.getElem?_eq_some_iff.1 hx).1; simpa using this
      have hxe : x = I.ms[i].loc := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hi] at hx
        exact (Option.some.inj hx).symm
      subst hxe
      icases (BigSepL.bigSepL_lookup_acc (Φ := fun _ (q : QMsg) =>
        msgPtsC (GF := GF) q.loc DFrac.discard DFrac.discard false q.st)
        (List.getElem?_eq_getElem hi)).1 $$ Hall with ⟨Hq, Hback⟩
      wp_auto
      wp_apply wp_sent n I.ms[i].loc DFrac.discard DFrac.discard false I.ms[i].st
        (Hns _ (List.getElem_mem hi)) $$ [$Hpkg $Hq] as Hq
      ihave Hall := Hback $$ %I.ms[i] Hq
      rw [List.set_getElem_self]
      isplitr
      · ipureintro; rfl
      iframe Hs
      iexists I.ms[i].loc
      iframe
    iintro ⟨%x, Hm, Hnp, Hall⟩ Hs
    have hip4 : ip' = lcpLen v₂.r.p.log r'.p.log := by
      rw [hipF hip, hvr]
      show min I.ip (lcpLen I.r.p.log r'.p.log) = lcpLen I.r.p.log r'.p.log
      rw [hip]
      exact Nat.min_eq_right (lcpLen_le_left _ _)
    icases final_closeB2 c γ j n qp I v₂ net₂ xnet₂ d' f' cl₃ o₃ a t ca r' ip' hz1 ha
      (fun h => by rw [hdlv2, hvce]; exact lastIdx_len hlidx hpre h a)
      ⟨hvce, Hpx.1, Hpx.2, hvby, hN, hrv, hdb, hbyok⟩
      (by rw [hvr, hvqs, ← hk]; exact hadvR)
      (fun h => by rw [hvr, hvqs, ← hk]; exact advanceNoSnap_of (hns h)) hip4
      $$ [$Hpost $Hrn $Hraw $Hclose] with ⟨Hl, %v', %net', %xnet', %r'', Hown⟩
    iapply HΦ $$ %v' %net' %xnet' %r''
    iframe Hnp Hbp Hown
    iunfold nodeExitB2
    iframe Hl Hadd
  · -- dead after its write
    icases drainDeadB2_openA c γ j n I has hbt $$ Hdead with ⟨%v, %cl, %o, %a, %fuse, %dk, Hrn, Hraw,
      Hdf, #Hce, Hrs, #Hrso, Hk, Hcl, Hpc, Happ, Hvf, %Hv, Hdc⟩
    obtain ⟨hN, hdr, hre, hvby, hvqs, hvr, hok⟩ := Hv
    imod drain_peekB2 h_vu c γ j qp v $$ [$Hc $Hvf $Hl] with ⟨%Hpk, Hvf, Hl⟩
    obtain ⟨S₀, netS, hok0⟩ := Hpk
    have hnpv : ∀ md, md = γ.R.md → md.prevote = false → ∀ q ∈ I.qs, q.ty ≠ .preVoteResp := by
      rintro md rfl hpv q hq
      exact noPreVoteResp_of_nodeOkD hok0 (hkp hpv) q (by rw [hvqs]; exact hq)
    obtain ⟨-, -, -, -, hout, -⟩ := hok
    have hpre : I.rs.delivered ++ I.ce <+: I.r.p.log := hout.2.2.2.2.2.2.1
    have hfullN : AllNormal (rAccepted I.r).full := by
      have := hN.1; rw [hvr] at this; exact this
    have hlogN : AllNormal I.r.p.log := fun e he => hfullN e (List.mem_append_right _ he)
    have hceNorm : AllNormal I.ce := fun e he => hlogN e (hpre.subset (List.mem_append_right _ he))
    -- `reads`: nothing recorded
    wp_auto
    wp_apply wp_reads c γ n j I.rd I.sts cl o (fun _ => iprop(emp)) true fuse
      $$ [$Hpkg $Hc $Hn $Hk $Hrs $Hcl $Hpc] as %d' %f' %k ⟨Hk, -, Hcc, -, %Hrd⟩
    · iapply readsPre_dead
    have hd' : d' = true := Hrd.2.1 rfl
    subst hd'
    icases cell_pendB2 n cl o I.sts $$ Hcc with ⟨%cl₃, %o₃, Hcl, Hpc⟩
    -- `applyCommitted`: nothing recorded
    ihave ⟨%els, #Hsl, #Hbig⟩ := entsRO_open_a _ _ $$ Hce
    wp_apply wp_applyCommitted c γ n j I.v.byE I.rd.CommittedEntries' DFrac.discard els I.ce a cl₃ o₃
      emp emp emp true f' hceNorm
      $$ [$Hpkg $Hc $Hn $Hk $Hsl $Hbig $Happ $Hcl $Hpc] as ⟨-, -, Hpost⟩
    · iapply applyPre_dead
    icases applyPost_dead n o₃ f' I.ce a cl₃ _ _ $$ Hpost with ⟨%f'', %a', %cl', Hk, Happ, Hcl⟩
    -- `Advance` and `sent`
    ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
    · iPkgInit
    ihave Hret : loanRet (GF := GF) I.rs₂ $$ []
    · unfold loanRet DrainIterB1.rs₂; simp only; iempintro
    ihave #HA1 : □ (⌜I.rs₂.slent = none⌝ -∗ cfgKeepIn γ.raft.raftNames I.rs₂.mode I.rs₂.delivered
        I.rs₂.capplied I.rs₂.delivered.length I.rs₂.cfg) $$ []
    · imodintro; iintro -
      iapply cfgKeepIn_noConf
      exact noConf_of_normal (fun e he => hlogN e (hpre.subset he)) _ _
    ihave Hdf : durFrags (GF := GF) γ.raft.raftNames (AntSim.nodeId j) I.rs₂.bw $$ [Hdf]
    · rw [show I.rs₂.bw = I.W from rfl]; iexact Hdf
    wp_apply wp_Advance γ.R.md hs hcc hasR γ.raft.raftNames I.rn (AntSim.nodeId j) I.rs₂
        (rAccepted I.r) I.qs I.ip I.rd (fun _ => rfl) rfl (fun h => absurd rfl (h γ.R.md))
        (fun h => absurd htr h) hnpv
        $$ [$Hrpkg $Hraw $Hret $HA1 $Hdf] as %t %ca %r' %ip' ⟨Hraw, -, -, -, -, %Hend⟩
    obtain ⟨hadvF, hipF⟩ := Hend γ.R.md rfl htr
    obtain ⟨hadvR, hns⟩ := hadvF (AdmFold γ.dec γ.R.c0) γ.dec
      (CfgKeep.of_noConf (noConf_of_normal hfullN _ _))
    ihave Hraw : rawNode (GF := GF) γ.raft.raftNames γ.R.md I.rn (AntSim.nodeId j) (I.rsA t ca) r' []
        ip' $$ [Hraw]
    · rw [show advRS I.rs₂ t ca = I.rsA t ca from advRS_none t ca rfl]; iexact Hraw
    iunfold drainSentB1 at Hsent
    icases Hsent with ⟨Hsl2, Hall, %Hns⟩
    wp_apply (wp_slice_range_ro (V := Loc) _ I.rd.Messages' (I.ms.map QMsg.loc) (DFrac.own 1) _
      (fun _ => iprop(∃ x : Loc, m_ptr ↦ x ∗ np ↦ n ∗
        [∗list] q ∈ I.ms, msgPtsC (GF := GF) q.loc DFrac.discard DFrac.discard false q.st)))
      $$ Hsl2 [Hnp m Hall]
    · iexists _
      iframe
    · imodintro
      iintro %i %x %hx ⟨%x0, Hm, Hnp, Hall⟩ Hs
      have hi : i < I.ms.length := by
        have := (List.getElem?_eq_some_iff.1 hx).1; simpa using this
      have hxe : x = I.ms[i].loc := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hi] at hx
        exact (Option.some.inj hx).symm
      subst hxe
      icases (BigSepL.bigSepL_lookup_acc (Φ := fun _ (q : QMsg) =>
        msgPtsC (GF := GF) q.loc DFrac.discard DFrac.discard false q.st)
        (List.getElem?_eq_getElem hi)).1 $$ Hall with ⟨Hq, Hback⟩
      wp_auto
      wp_apply wp_sent n I.ms[i].loc DFrac.discard DFrac.discard false I.ms[i].st
        (Hns _ (List.getElem_mem hi)) $$ [$Hpkg $Hq] as Hq
      ihave Hall := Hback $$ %I.ms[i] Hq
      rw [List.set_getElem_self]
      isplitr
      · ipureintro; rfl
      iframe Hs
      iexists I.ms[i].loc
      iframe
    iintro ⟨%x, Hm, Hnp, Hall⟩ Hs
    ihave Hdv : deadViewB2 (GF := GF) γ j qp I dk $$ [Hvf Hl]
    · iunfold deadViewB2
      iexists v
      iframe Hvf Hl
      ipureintro; exact ⟨hN, hdr, hvby⟩
    icases dead_finishB2 c γ j n qp I dk f'' a' t ca cl' r' ip' hre $$ [$Hdv $Hk $Happ $Hcl $Hrn $Hraw $Hdc]
      with ⟨Hl, %v', %net', %xnet', %r'', Hown⟩
    iapply HΦ $$ %v' %net' %xnet' %r''
    iframe Hnp Hbp Hown
    iunfold nodeExitB2
    iframe Hl Hadd

end tail

end AntHarness
end EtcdGrove
end Perennial
