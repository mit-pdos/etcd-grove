-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/RawNodeAtLemmas.lean` (etc/copy-part.py; rerun it, do not edit).
/-
#33 S4 (P-raft-3), `notes/antithesis-rawnode-design.md` §2.1, §2.6. **`ownRawNodeAt`'s laws and
accessors**: the queue with its states named and back (`pendList_named`, `pendList_of_named`,
`pendAt_lentPend`, `lentPend_pendAt`), the closing lemma `ownRawNodeAt_intro` (`ownRawNode_intro_tr`'s
with the three conjuncts more), the two entailments with `ownRawNode` (`RawNodeAt.lean`'s `.law`s), and
the pure facts the strengthened proofs read out of the struct (`rnScopeAt_scope`, `ownRaftLog_ipFacts`).
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.RawNodeAt
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvRawnodeReady
import all RaftNoAx.Proof.go_etcd_io.raft.v3.InvRawnode
import all RaftNoAx.Proof.go_etcd_io.raft.v3.RawNodeAt
import all RaftNoAx.Proof.go_etcd_io.raft.v3.InvRaftlog

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section rawnode_at_laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- The queue's messages' states named. -/
theorem pendList_named (γ : RaftNames) (id : w64) (W : DurMaps) :
    ∀ (steps : List Loc) (ps : List Pending),
    pendList (GF := GF) γ id W steps ps ⊢ ∃ sts : List MsgSt, ⌜sts.length = ps.length⌝ ∗
      [∗list] l;x ∈ steps;sts.zip ps, msgIn l DFrac.discard x.1 ∗ pendingRel γ id W x.1 x.2
  | [], ps => by
    iintro H
    ihave %Hp := BigSepL2.bigSepL2_nil_inv_left $$ H
    subst Hp
    iexists []
    isplitr
    · ipureintro; rfl
    · simp only [List.zip_nil_left]
      iapply (BigSepL2.bigSepL2_nil (Φ := fun _ (l : Loc) (x : MsgSt × Pending) =>
        iprop(msgIn (GF := GF) l DFrac.discard x.1 ∗ pendingRel γ id W x.1 x.2))).2
      iempintro
  | l :: steps, ps => by
    iintro H
    icases (BigSepL2.bigSepL2_cons_inv_left).1 $$ H with ⟨%p, %ps', %Hp, ⟨%st, Hm, Hr⟩, Hrest⟩
    subst Hp
    icases pendList_named γ id W steps ps' $$ Hrest with ⟨%sts, %Hl, Hrest⟩
    iexists st :: sts
    isplitr
    · ipureintro; simp [Hl]
    · simp only [List.zip_cons_cons]
      iapply (BigSepL2.bigSepL2_cons (Φ := fun _ (l : Loc) (x : MsgSt × Pending) =>
        iprop(msgIn (GF := GF) l DFrac.discard x.1 ∗ pendingRel γ id W x.1 x.2))).2
      isplitl [Hm Hr]
      · iframe Hm Hr
      · iexact Hrest

/-- ... and forgotten again. -/
theorem pendList_of_named (γ : RaftNames) (id : w64) (W : DurMaps) :
    ∀ (sts : List MsgSt) (ps : List Pending) (steps : List Loc), sts.length = ps.length →
    ([∗list] l;x ∈ steps;sts.zip ps, msgIn (GF := GF) l DFrac.discard x.1 ∗ pendingRel γ id W x.1 x.2) ⊢
      pendList γ id W steps ps
  | [], [], steps, _ => by
    simp only [List.zip_nil_left]
    iintro H
    ihave %Hs := BigSepL2.bigSepL2_nil_inv_right $$ H
    subst Hs
    iapply pendList_nil
  | st :: sts, p :: ps, steps, Hl => by
    simp only [List.zip_cons_cons]
    iintro H
    icases (BigSepL2.bigSepL2_cons_inv_right).1 $$ H with ⟨%l, %steps', %Hs, ⟨Hm, Hr⟩, Hrest⟩
    subst Hs
    ihave Hrest := pendList_of_named γ id W sts ps steps' (by simpa using Hl) $$ Hrest
    iapply (BigSepL2.bigSepL2_cons (Φ := fun _ (l : Loc) (p : Pending) =>
        iprop(∃ st, msgIn (GF := GF) l DFrac.discard st ∗ pendingRel γ id W st p))).2
    isplitl [Hm Hr]
    · iexists st; iframe Hm Hr
    · iexact Hrest
  | [], _ :: _, _, Hl => by simp at Hl
  | _ :: _, [], _, Hl => by simp at Hl

/-- `pendAt` forgets to `ownRawNode`'s conjunct. -/
theorem pendAt_lentPend (γ : RaftNames) (id : w64) (W : DurMaps) (o : Option SnapLoan)
    (steps : List Loc) (ps : List Pending) (qs : List Msg) :
    pendAt (GF := GF) γ id W o steps ps qs ⊢ lentPend o (pendList γ id W steps ps) := by
  cases o with
  | none =>
    simp only [pendAt]
    iintro ⟨%sts, %Hq, H⟩
    iapply pendList_of_named γ id W sts ps steps Hq.1 $$ H
  | some lo => simp only [pendAt]; exact .rfl

/-- `ownRawNode`'s conjunct is a `pendAt` at some queue. -/
theorem lentPend_pendAt (γ : RaftNames) (id : w64) (W : DurMaps) (o : Option SnapLoan)
    (steps : List Loc) (ps : List Pending) :
    lentPend o (pendList (GF := GF) γ id W steps ps) ⊢ ∃ qs, pendAt γ id W o steps ps qs := by
  cases o with
  | none =>
    simp only [lentPend]
    iintro H
    icases pendList_named γ id W steps ps $$ H with ⟨%sts, %Hl, H⟩
    iexists _
    simp only [pendAt]
    iexists sts
    iframe H
    ipureintro; exact ⟨Hl, rfl⟩
  | some lo =>
    iintro H
    iexists []
    simp only [pendAt]
    iexact H

/-- The scope outside the harness: nothing. -/
theorem rnScopeAt_none {γ : RaftNames} {id : w64} (rs : RNState) (s : NState) :
    ⊢ rnScopeAt (GF := GF) γ id none rs s := by
  unfold rnScopeAt; iempintro

/-- The basic scope off: nothing. -/
theorem rnScopeAt_basicFalse {γ : RaftNames} {id : w64} (rs : RNState) (s : NState) :
    ⊢ rnScopeAt (GF := GF) γ id (basicScope false) rs s := by
  unfold rnScopeAt basicScope; iempintro

/-- The basic scope's pure part, read out (flat, `RnScopeBasic`). -/
theorem rnScopeAt_scope {γ : RaftNames} {id : w64} (sc : Bool) (rs : RNState) (s : NState) :
    rnScopeAt (GF := GF) γ id (basicScope sc) rs s ⊢
      ⌜sc = true → RnScopeBasic rs s⌝ ∗ rnScopeAt γ id (basicScope sc) rs s := by
  cases sc with
  | false =>
    iintro H; iframe H; ipureintro; intro h; cases h
  | true =>
    unfold rnScopeAt basicScope
    iintro ⟨%H, #Hc⟩
    isplitr
    · ipureintro; intro _; exact (RnScope_empty rs s).1 H.1
    · isplitr
      · ipureintro; exact H
      · imodintro; iexact Hc

/-- The node in the basic scope's configuration (`RnCfgInBasic`), read out. -/
theorem rnScopeAt_cfgIn {γ : RaftNames} {id : w64} (sc : Bool) (rs : RNState) (s : NState) :
    rnScopeAt (GF := GF) γ id (basicScope sc) rs s ⊢
      ⌜sc = true → RnCfgInBasic γ id rs⌝ ∗ rnScopeAt γ id (basicScope sc) rs s := by
  cases sc with
  | false =>
    iintro H; iframe H; ipureintro; intro h; cases h
  | true =>
    unfold rnScopeAt basicScope
    iintro ⟨%H, #Hc⟩
    isplitr
    · ipureintro; intro _; exact (RnCfgIn_empty γ id rs).1 H.2.1
    · isplitr
      · ipureintro; exact H
      · imodintro; iexact Hc

/-- (antithesis parity B1) The node constant's tie in the basic scope (`KTie`), read out. -/
theorem rnScopeAt_ktie {γ : RaftNames} {id : w64} (sc : Bool) (rs : RNState) (s : NState) :
    rnScopeAt (GF := GF) γ id (basicScope sc) rs s ⊢
      ⌜sc = true → KTie rs s⌝ ∗ rnScopeAt γ id (basicScope sc) rs s := by
  cases sc with
  | false =>
    iintro H; iframe H; ipureintro; intro h; cases h
  | true =>
    unfold rnScopeAt basicScope
    iintro ⟨%H, #Hc⟩
    isplitr
    · ipureintro; intro _; exact H.2.2.1
    · isplitr
      · ipureintro; exact H
      · imodintro; iexact Hc

/-- (antithesis parity B1, phase 2) **The scope at a mode `md`, read out**: its pure part, and the
storage never compacted past `0` without snapshots. -/
theorem rnScopeAt_someMd {γ : RaftNames} {id : w64} (md : RnMode) (rs : RNState) (s : NState) :
    rnScopeAt (GF := GF) γ id (some md) rs s ⊢
      ⌜RnScope md id rs s ∧ RnCfgIn md γ id rs ∧ KTie rs s ∧ (md.transfer = true → XScopeOk γ md s)⌝ ∗
      □ (⌜md.snapshots = false⌝ -∗ storCapF s.logst.storage 0) ∗ rnScopeAt γ id (some md) rs s := by
  unfold rnScopeAt
  iintro ⟨%H, #Hc⟩
  isplitr
  · ipureintro; exact H
  isplitr
  · imodintro; iexact Hc
  isplitr
  · ipureintro; exact H
  · imodintro; iexact Hc

/-- Closing `ownRawNodeAt`: `ownRawNode_intro_tr`'s premises and resources, the queue as `pendAt`, and
the protocol reading, the in-progress boundary and the scope. -/
theorem ownRawNodeAt_intro (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (r : RState)
    (qs : List Msg) (ip : Nat) (sc : Option RnMode)
    (s : NState) (c : CfgM) (fp : List EntryM) {ds : DecMap} (rnv : RawNode) (sv : SoftState)
    (hprev : HardStateM) (steps : List Loc)
    (Hwf : NStateWf s) (Hin : rs.mode = .static → id ∈ γ.reCfg)
    (Hasync : rnv.asyncStorageWrites' = scAsync sc)
    (Hdlen : rs.delivered.length = (uint.Z s.logst.applying).toNat)
    (Hunp : rs.unpersisted = s.logst.unpersisted)
    (Hsnap : rs.psnap = false ∧ rs.slent = none → s.logst.snap = none)
    (Hstok : StepsOk s rs.steps)
    (Htrm : rs.term = s.term) (Hstor : rs.storage = s.logst.storage ∧ rs.sn = s.logst.sn)
    (Hpvoff : RNPv rs fp s) (Hrs_out : rs.outlb = s.gh.outlb)
    (Hrs_unst : rs.unst = s.gh.unst) (Hrs_clb : uint.Z rs.clb ≤ uint.Z s.logst.committed)
    (Hrnfl : RNFl rs s) (Hloan : LoanOk rs s) (Hsdt : SdtTie rs s)
    (Hrole : rs.role = sv.RaftState') (Hphs : PhsOk rs s)
    (Hps : toRState rs fp s = r) (Hip : uint.nat s.logst.inprogress = ip + 1)
    (Hgtr : s.gh.tr = γ.reTrace := by tr_keep) (Hglq : s.gh.lq = [] := by tr_keep) :
    ⊢ rawNodeOwn rn rnv -∗ ownRaftPhysCV c c.voters rnv.raft' id s -∗
      ownStepGhost (GF := GF) γ (rs.mode.toG ⟨rs.capplied, rs.cfg, fp, ds⟩) c id s -∗
      sdrOk rnv.raft' rs.mode -∗
      rnv.prevSoftSt' ↦□ sv -∗ prevHS γ rnv.prevHardSt' hprev rs.phs -∗ rnv.stepsOnAdvance' ↦* steps -∗
      ownSliceCap Loc rnv.stepsOnAdvance' (DFrac.own 1) -∗
      pendAt γ id rs.bw rs.slent steps rs.steps qs -∗
      isCommitted γ rs.delivered -∗
      ackInv γ rs s -∗
      loanCom γ rs.slent -∗
      snapLocOk γ id s.logst.snap -∗
      restoredSnapHistory γ id s.logst.ksn -∗
      restoreLedger γ id rs.sn s -∗
      durTie γ rs s -∗
      rnTrace γ rnv.raft' id c rs.delivered s -∗
      rnScopeAt γ id sc rs s -∗
      -- (2026-11-30, T2 step 2b) the view of the last cut state
      cview γ id CrashNames.d (1 : Qp).half rs.dur -∗
      ownRawNodeAt γ rn id rs r qs ip sc := by
  iintro Hrn Hphys Hghost #Hsdrf #Hsoft #Hhard Hsteps Hcap Hpend #Hdeliv #Hstrecs #Hloanc #Hsloc #Hhist
    Hledger #Hdur Hrntr Hsc Hdd
  unfold ownRawNodeAt
  iexists s, c, fp, ds, rnv, sv, hprev, steps
  simp only [named]
  iframe Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hcap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist Hledger
    Hdur Hrntr Hsc Hdd
  ipureintro
  exact ⟨Hwf, Hin, Hasync, Hdlen, Hunp, Hsnap, Hstok, Htrm, Hstor, Hpvoff, Hrs_out,
    Hrs_unst, Hrs_clb, Hrnfl, Hloan, Hsdt, Hrole, Hphs, Hgtr, Hglq, Hps, Hip⟩

/-- (antithesis parity B1) `ownRawNode` does not read the node constant `rs.k`. -/
theorem ownRawNode_with_k (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (k : NodeK) :
    ownRawNode (GF := GF) γ rn id { rs with k := k } = ownRawNode γ rn id rs := rfl

/-- **`ownRawNodeAt_ownRawNode.law`**: forgetting the protocol state. -/
theorem ownRawNodeAt_ownRawNode : ownRawNodeAt_ownRawNode.law (GF := GF) := by
  intro γ rn id rs r qs ip sc Hsa
  iintro H
  iNamed H
  ihave Hpend := pendAt_lentPend γ id rs.bw rs.slent steps rs.steps qs $$ Hpend
  iapply ownRawNode_intro_tr γ rn id rs s cf fp rnv sv hprev steps Hwf Hin (Hasync.trans Hsa) Hdlen Hunp Hsnap Hstok
    Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan Hsdt Hrole Hphs Hgtr Hglq
    $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist
      Hledger Hdur Hrntr Hdd

/-- The in-progress boundary is at least `1` (`Hipb`: at least `offset`, past the log's boundary). -/
theorem ownRaftPhysC_inprogress_pos (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜1 ≤ uint.nat s.logst.inprogress⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  icases ownRaftPhysC_log_same c r id s $$ H with ⟨Hlog, Hback⟩
  icases ownRaftLog_ready_wf _ _ $$ Hlog with ⟨%Hw, Hlog⟩
  ihave H := Hback $$ Hlog
  iframe H
  ipureintro
  have h0 : (0 : Int) ≤ uint.Z s.logst.prev.index' := by word
  have := Hw.1.1
  have h1 : (1 : Int) ≤ uint.Z s.logst.inprogress := by omega
  unfold uint.nat; unfold uint.Z at h1; omega

/-- **`ownRawNode_at.law`**: naming the protocol state, outside the scope. -/
theorem ownRawNode_at : ownRawNode_at.law (GF := GF) := by
  intro γ rn id rs
  iintro H
  iNamed H
  icases ownRaftPhysC_inprogress_pos cf rnv.raft' id s $$ Hphys with ⟨%Hip1, Hphys⟩
  icases lentPend_pendAt γ id rs.bw rs.slent steps rs.steps $$ Hpend with ⟨%qs, Hpend⟩
  ihave Hsc := rnScopeAt_none (GF := GF) (γ := γ) (id := id) rs s
  iexists toRState rs fp s, qs, uint.nat s.logst.inprogress - 1
  iapply ownRawNodeAt_intro γ rn id rs (toRState rs fp s) qs (uint.nat s.logst.inprogress - 1) none s cf fp
    rnv sv hprev steps Hwf Hin Hasync Hdlen Hunp Hsnap Hstok
    Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan Hsdt Hrole Hphs rfl (by omega) Hgtr Hglq
    $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist
      Hledger Hdur Hrntr Hsc Hdd

end rawnode_at_laws

section idle_facts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- The log's in-progress boundary between the stable part's end and the log's end, and, with no
snapshot pending and nothing left to hand out (the boundary at the log's end), the storage's view
the whole log (`Hpersist`'s `LogPersistOk`). -/
theorem ownRaftLog_ipFacts (l : Loc) (ls : LogState) :
    ⊢ ownRaftLog (GF := GF) l ls -∗
      ⌜(uint.Z ls.prev.index' + (ls.sents.length : Int) + 1 ≤ uint.Z ls.inprogress ∧
        uint.Z ls.inprogress ≤ uint.Z ls.prev.index' + (ls.sents.length : Int)
          + (ls.uents.length : Int) + 1) ∧
       (ls.snap = none → uint.Z ls.inprogress = uint.Z ls.prev.index' + (ls.sents.length : Int)
          + (ls.uents.length : Int) + 1 → ls.stored = ls.sents ++ ls.uents)⌝ ∗
      ownRaftLog l ls := by
  iintro H0
  iNamed H0
  isplitr
  · ipureintro
    refine ⟨⟨by omega, by omega⟩, fun hsn hip => ?_⟩
    have Hp := Hpersist hsn
    have h1 : (uint.Z ls.inprogress - uint.Z lv.unstable'.offset').toNat = ls.uents.length := by
      omega
    rw [← Hp.2.2.2, ← Hp.2.1 h1]
  · iapply ownRaftLog_intro (sn := ls.sn) l lv lv.storage' σ _ _ ls rfl Hcm Hap Hidx Hnowrap Hstore Hoffset
      Happlied Hpapplied Hcommitted Hapg Hip Hipb Hpersist Happlying
      Hpaused Hasz Hamx Hstor Hpend Hfl Hsip Hsipn Hlent Hq Hprel Hsat Hfr rfl rfl rfl rfl rfl $$ Hl HisStorage HStorage Husnap Hpksn Hkcert Huents Huents_cap Hl_logger
      Hu_logger

/-- `ownRaftLog_ipFacts`, read through the struct. -/
theorem ownRaftPhysC_ipFacts (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜(uint.Z s.logst.prev.index' + (s.logst.sents.length : Int) + 1 ≤ uint.Z s.logst.inprogress ∧
        uint.Z s.logst.inprogress ≤ uint.Z s.logst.prev.index' + (s.logst.sents.length : Int)
          + (s.logst.uents.length : Int) + 1) ∧
       (s.logst.snap = none → uint.Z s.logst.inprogress = uint.Z s.logst.prev.index'
          + (s.logst.sents.length : Int) + (s.logst.uents.length : Int) + 1 →
          s.logst.stored = s.logst.sents ++ s.logst.uents)⌝ ∗
      ownRaftPhysCV c V r id s := by
  iintro H
  icases ownRaftPhysC_log_same c r id s $$ H with ⟨Hlog, Hback⟩
  icases ownRaftLog_ipFacts _ _ $$ Hlog with ⟨%Hw, Hlog⟩
  ihave H := Hback $$ Hlog
  iframe H
  ipureintro; exact Hw

/-- In the scope (the log's boundary at `base0`, no snapshot pending), the recorded durable state is
the storage's view (`durTie` at the empty full prefix). -/
theorem durTie_scope (γ : RaftNames) (sc : Bool) (rs : RNState) (s : NState)
    (H : sc = true → RnScopeBasic rs s) :
    durTie (GF := GF) γ rs s ⊢ ⌜sc = true → DurFull rs.dur s.logst.stored ∧
      uint.Z rs.dur.base.index' ≤ uint.Z s.logst.prev.index'⌝ := by
  cases sc with
  | false => iintro -; ipureintro; intro h; cases h
  | true =>
    obtain ⟨-, -, -, -, -, Hprev, Hsn, -⟩ := H rfl
    unfold durTie
    iintro #Hd
    ihave Hrecs : logRecs (GF := GF) γ base0 ([] : List EntryM) $$ []
    · unfold logRecs; iempintro
    ihave %Hf := Hd $$ %(Or.inl Hsn) %([] : List EntryM) %(Hprev ▸ FullOk_base0) Hrecs
    ipureintro; intro _; simpa using Hf

/-- (antithesis parity B1, step C3) `durTie_scope` at an `Option RnMode` scope: at each mode it names, the
log's boundary at `base0` and no snapshot pending. -/
theorem durTie_scopeOpt (γ : RaftNames) (sc : Option RnMode) (rs : RNState) (s : NState)
    (H : ∀ md, sc = some md → s.logst.prev = base0 ∧ s.logst.snap = none) :
    durTie (GF := GF) γ rs s ⊢ ⌜∀ md, sc = some md → DurFull rs.dur s.logst.stored ∧
      uint.Z rs.dur.base.index' ≤ uint.Z s.logst.prev.index'⌝ := by
  cases sc with
  | none => iintro -; ipureintro; intro md h; cases h
  | some md0 =>
    obtain ⟨Hprev, Hsn⟩ := H md0 rfl
    unfold durTie
    iintro #Hd
    ihave Hrecs : logRecs (GF := GF) γ base0 ([] : List EntryM) $$ []
    · unfold logRecs; iempintro
    ihave %Hf := Hd $$ %(Or.inl Hsn) %([] : List EntryM) %(Hprev ▸ FullOk_base0) Hrecs
    ipureintro; intro _ _; simpa using Hf

/-- An empty pair of queues reads as an empty outbox. -/
theorem outboxRel_empty (sz : Bool) (o : List Msg) (ms1 ms2 : List QMsg) (h1 : ms1 = [])
    (h2 : ms2 = []) :
    outboxRel (GF := GF) sz o ms1 ms2 ⊢ ⌜o = []⌝ ∗ outboxRel sz o ms1 ms2 := by
  subst h1 h2
  unfold outboxRel
  iintro ⟨%as1, %as2, %Hp, H1, H2⟩
  ihave %Ha1 := BigSepL2.bigSepL2_nil_inv_left $$ H1
  ihave %Ha2 := BigSepL2.bigSepL2_nil_inv_left $$ H2
  subst Ha1 Ha2
  isplitr
  · ipureintro; exact List.perm_nil.1 (by simpa [absList] using Hp)
  · iexists [], []
    isplitr
    · ipureintro; exact Hp
    isplitr
    · iapply (BigSepL2.bigSepL2_nil (Φ := fun _ (q : QMsg) (a : Option Msg) => msgQ (GF := GF) sz q a)).2
      iempintro
    · iapply (BigSepL2.bigSepL2_nil (Φ := fun _ (q : QMsg) (a : Option Msg) => msgQ (GF := GF) sz q a)).2
      iempintro

end idle_facts

end EtcdGrove
end Perennial
