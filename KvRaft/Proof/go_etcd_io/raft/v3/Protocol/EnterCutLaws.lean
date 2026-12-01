-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/Protocol/EnterCutLaws.lean` (etc/copy-part.py; rerun it, do not edit).
/-
# The cut laws (2026-11-29, #66 landing point A)

The laws that move a node's durable half to a cut state of its queue's head (`RaftState.cutAt`,
`durPers_cut`), live (`raft_cutQ`) or at a crash (`raft_crash_cutQ`); the batch stays queued.
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.Protocol.EnterCut

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section cutLaws
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- `pendBatchAt` with the entered maps it was cut from named (`E`). -/
def pendBatchAtE (γ : RaftNames) (id : w64) (g n : Nat) (S' : RaftState) (W E : DurMaps) :
    IProp GF :=
  iprop(∃ γs : SlotNames, ⌜γ.reSlot !! id = some γs⌝ ∗
    (g, n) ↪[γs.2.1] SlotEnt.queued ((S', W, E) : RaftBatch) ∗
    batchOk γ id ((S', W, E) : RaftBatch))

theorem pendBatchAt_E (γ : RaftNames) (id : w64) (g n : Nat) (S' : RaftState) (W : DurMaps) :
    pendBatchAt (GF := GF) γ id g n S' W ⊣⊢ ∃ E, pendBatchAtE γ id g n S' W E := by
  unfold pendBatchAt pendBatchAtE
  constructor
  · iintro ⟨%γs, %E, %H, Hf, #Hb⟩
    iexists E, γs; iframe Hf Hb; ipureintro; exact H
  · iintro ⟨%E, %γs, %H, Hf, #Hb⟩
    iexists γs, E; iframe Hf Hb; ipureintro; exact H

/-- **Moving the durable half to a cut state of the queue's head** (the slot read, not changed):
the durable half at `S` (the state before the batch, `S0`, or an earlier cut state of it, whose
`S0`-invariants the caller keeps: `durPers γ id S0 E0`) moves to `S0.cutAt snap es k`; the batch
stays queued, and the caller gets (or keeps) `S0`'s invariants over the batch's entered maps. -/
theorem raft_cut_core (E : CoPset) (γ : RaftNames) (id : w64) (S S0 : RaftState) (g n : Nat)
    (S' : RaftState) (W E0 : DurMaps) (c : w64) (snap : Option SnapshotM) (es : List EntryM)
    (k : Nat) (R : IProp GF)
    (HsE : (↑(slotN γ id) : CoPset) ⊆ E) (HlE : (↑(raftLogN γ) : CoPset) ⊆ E \ ↑(slotN γ id))
    (Hag : ∀ (γs : SlotNames) (g0 : Nat), γ.reSlot !! id = some γs →
      ⊢ R -∗ ghostVar γs.2.2 (1 : Qp).half g0 ={E \ ↑(slotN γ id)}=∗
        R ∗ ghostVar γs.2.2 (1 : Qp).half g0 ∗ ⌜g = g0⌝) :
    S' = S0.next S0.term S0.vote c snap es → CutOk S0 snap es k →
    ⊢ R -∗ ownDurGhost (GF := GF) γ id S -∗ pendBatchAtE γ id g n S' W E0 -∗ slotHeadW γ id g n -∗
      (⌜S = S0⌝ ∨ durPers γ id S0 E0) ={E}=∗
      R ∗ ownDurGhost γ id (S0.cutAt snap es k) ∗ pendBatchAtE γ id g n S' W E0 ∗
        durPers γ id S0 E0 := by
  intro HS' Hcut
  subst HS'
  iintro HR Hdur Hpend #Hhd Hbase
  unfold ownDurGhost
  icases Hdur with ⟨%E1, Hsh1, #Hdp, #Hsinv⟩
  iunfold pendBatchAtE at Hpend
  icases Hpend with ⟨%γs, %Hγs, Hpf, #Hbo⟩
  ihave #Hsi := Hsinv
  iunfold slotInv at Hsi
  iinv Hsi with H Hclose
  iunfold slotBody at H
  icases H with ⟨%γs', %Es, %g0, %hd, %Q, %Mq, >%Hγs', >Hsh0, #>Hfr0, #>Hai0, #>Hav, >Hv0, >Hg0, >Hq,
    >%Hok⟩
  rw [Hγs] at Hγs'; cases Hγs'
  imod Hag γs g0 Hγs $$ HR Hg0 with ⟨HR, Hg0, %Hgg⟩
  subst Hgg
  icombine Hq Hpf gives %HMq
  have HMq' : Mq !! (g, n) = some (SlotEnt.queued ((S0.next S0.term S0.vote c snap es, W, E0) : RaftBatch)) := HMq
  icases slotHeadW_lookup γ id γs g n Mq Hγs $$ Hq Hhd with ⟨Hq, %Hh⟩
  obtain ⟨Hok1, Hch⟩ := Hok
  obtain ⟨Hnh, Q', HQ⟩ := Hok1.queued_head HMq' Hh
  subst HQ
  have Hch' : E0 = Es ∧ DurLe Es W ∧ QChain W Q' := Hch
  obtain ⟨HE0, HLe, -⟩ := Hch'
  subst HE0
  icases durShares_agree γ id _ _ E0 E1 $$ Hsh0 Hsh1 with ⟨Hsh0, Hsh1, %HE1⟩
  subst HE1
  -- `S0`'s invariants over the batch's entered maps: the durable half's, or the caller's
  ihave #Hd0 : durPers γ id S0 E0 $$ [Hbase]
  · icases Hbase with (%HSS | #Hb)
    · subst HSS; iexact Hdp
    · iexact Hb
  ihave #Hbo2 := Hbo
  iunfold batchOk at Hbo2
  icases Hbo2 with ⟨%π, -, -, #Hdp'⟩
  imod durPers_cut (E \ ↑(slotN γ id)) γ id S0 E0 c snap es k W HlE Hcut HLe $$ Hd0 Hdp' Hfr0
    with #Hdc
  imod Hclose $$ [Hsh0 Hv0 Hg0 Hq] with -
  · inext
    unfold slotBody
    iexists γs, E0, g, hd, (((S0.next S0.term S0.vote c snap es, W, E0) : RaftBatch) :: Q'), Mq
    iframe Hsh0 Hfr0 Hai0 Hav Hv0 Hg0 Hq
    ipureintro
    exact ⟨Hγs, Hok1, Hch⟩
  imodintro
  iframe HR Hd0
  isplitl [Hsh1]
  · iexists E0; iframe Hsh1 Hdc Hsinv
  unfold pendBatchAtE
  iexists γs; iframe Hpf
  iframe Hbo
  ipureintro; exact Hγs

variable [CrashGS GF] in
/-- **Moving the durable half to a cut state of the queue's head, live** (`raft_enterQ`'s
counterpart, under the node's generation): the batch stays queued. -/
theorem raft_cutQ (E : CoPset) (γ : RaftNames) (id : w64) (S S0 : RaftState) (x : CrashNames)
    (q : Qp) (g n : Nat) (S' : RaftState) (W E0 : DurMaps) (c : w64) (snap : Option SnapshotM)
    (es : List EntryM) (k : Nat) :
    ↑(raftN γ) ⊆ E →
    S' = S0.next S0.term S0.vote c snap es → CutOk S0 snap es k →
    ⊢ notCrashed -∗ ownDurGhost (GF := GF) γ id S -∗ genView γ id x q g -∗
      pendBatchAtE γ id g n S' W E0 -∗ slotHeadW γ id g n -∗ (⌜S = S0⌝ ∨ durPers γ id S0 E0) ={E}=∗
      notCrashed ∗ ownDurGhost γ id (S0.cutAt snap es k) ∗ genView γ id x q g ∗
        pendBatchAtE γ id g n S' W E0 ∗ durPers γ id S0 E0 := by
  intro HE HS' Hcut
  have HsE : (↑(slotN γ id) : CoPset) ⊆ E := fun p hp => HE p (slotN_raftN γ id p hp)
  have HC : (↑(crashNs γ id) : CoPset) ⊆ E := fun p hp => HE p (crashNs_raftN γ id p hp)
  have HlE : (↑(raftLogN γ) : CoPset) ⊆ E \ ↑(slotN γ id) := by
    intro p hp
    rw [Iris.Std.LawfulSet.mem_diff]
    refine ⟨raftLogN_of HE p hp, fun h => ?_⟩
    have h1 := nclose_subseteq (raftN γ .@ "slot") id p h
    exact ndot_ne_disjoint (raftN γ) (show "log" ≠ "slot" by decide) p ⟨hp, h1⟩
  iintro Hnc Hdur Hlive Hpend #Hhd Hb
  imod raft_cut_core E γ id S S0 g n S' W E0 c snap es k iprop(notCrashed ∗ genView γ id x q g)
      HsE HlE
      (fun γs g0 Hγs => by
        iintro ⟨Hnc, Hlive⟩ Hg0
        imod genView_slot_agree (E \ ↑(slotN γ id)) γ id x q g g0 γs Hγs
          (crashNs_diff_slot E γ id HC) $$ Hnc Hlive Hg0 with ⟨Hnc, Hlive, Hg0, %Hgg⟩
        imodintro
        iframe Hnc Hlive Hg0
        ipureintro; exact Hgg) HS' Hcut
    $$ [Hnc Hlive] Hdur Hpend Hhd Hb with ⟨⟨Hnc, Hlive⟩, Hdur, Hpend, #Hd0⟩
  · iframe Hnc Hlive
  imodintro
  iframe Hnc Hdur Hlive Hpend Hd0


variable [CrashGS GF] in
/-- **Moving the durable half to a cut state of the queue's head at a crash**
(`raft_crash_enterQ`'s counterpart): after the generation's crash, the arm's token (which keeps the
generation live in the arm's crash invariant) moves the durable half to the cut state the storage
kept; the batch stays queued, dead with its generation (`raft_crash` then gives the slot back). -/
theorem raft_crash_cutQ (E : CoPset) (γ : RaftNames) (id : w64) (S S0 : RaftState) (x : CrashNames)
    (q : Qp) (g n : Nat) (S' : RaftState) (W E0 : DurMaps) (c : w64) (snap : Option SnapshotM)
    (es : List EntryM) (k : Nat) :
    ↑(raftN γ) ⊆ E →
    S' = S0.next S0.term S0.vote c snap es → CutOk S0 snap es k →
    ⊢ crashed -∗ raftCrashTok (GF := GF) γ id x -∗ ownDurGhost γ id S -∗ genView γ id x q g -∗
      pendBatchAtE γ id g n S' W E0 -∗ slotHeadW γ id g n -∗ (⌜S = S0⌝ ∨ durPers γ id S0 E0) ={E}=∗
      raftCrashTok γ id x ∗ ownDurGhost γ id (S0.cutAt snap es k) ∗ genView γ id x q g := by
  intro HE HS' Hcut
  have HC : (↑(crashN γ id x) : CoPset) ⊆ E :=
    fun p hp => HE p (crashNs_raftN γ id p (crashN_sub γ id x p hp))
  have Hdisj : ∀ {s : String}, s ≠ "crash" → ∀ p, p ∈ (↑(raftN γ .@ s) : CoPset) →
      p ∉ (↑(crashN γ id x) : CoPset) := by
    intro s hs p hp h
    have h1 := nclose_subseteq (raftN γ .@ "crash") id p (crashN_sub γ id x p h)
    exact ndot_ne_disjoint (raftN γ) hs p ⟨hp, h1⟩
  have HsE : (↑(slotN γ id) : CoPset) ⊆ E \ ↑(crashN γ id x) := by
    intro p hp
    rw [Iris.Std.LawfulSet.mem_diff]
    exact ⟨HE p (slotN_raftN γ id p hp),
      Hdisj (show "slot" ≠ "crash" by decide) p (nclose_subseteq (raftN γ .@ "slot") id p hp)⟩
  have HlE : (↑(raftLogN γ) : CoPset) ⊆ (E \ ↑(crashN γ id x)) \ ↑(slotN γ id) := by
    intro p hp
    rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff]
    refine ⟨⟨raftLogN_of HE p hp, Hdisj (show "log" ≠ "crash" by decide) p hp⟩, fun h => ?_⟩
    have h1 := nclose_subseteq (raftN γ .@ "slot") id p h
    exact ndot_ne_disjoint (raftN γ) (show "log" ≠ "slot" by decide) p ⟨hp, h1⟩
  iintro #Hc Htok Hdur Hgv Hpend #Hhd Hb
  unfold raftCrashTok
  icases Htok with ⟨Htok, #Hinv, #Hslot, #Hcinv, #Hrci, %Hnz⟩
  ihave #Hinv0 := Hinv
  iunfold nodeCrashInv at Hinv0
  imod inv_acc (E := E) HC $$ Hinv0 with ⟨Hi, Hclose⟩
  icases Hi with (>Hcl | ⟨-, >Htok'⟩)
  rotate_left
  · iexfalso
    ihave %Hv := dghostVar_valid_2 x.tok () (DFrac.own 1) () (DFrac.own 1) $$ Htok Htok'
    exact absurd Hv.1 (dfrac_own_one_op_invalid _)
  iunfold crashLeft at Hcl
  icases Hcl with ⟨%γs, %V, %g1, %Hs, Hxv, Hsv, Hxg, Hl1, Hlt, Hlw, Hll, Hlq⟩
  unfold genView
  icases Hgv with ⟨#Hgi, Hgv⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hgv Hxg with %Hg1
  subst Hg1
  imod raft_cut_core (E \ ↑(crashN γ id x)) γ id S S0 g n S' W E0 c snap es k (slotLive γ id 1 g)
      HsE HlE
      (fun γs' g0 Hγs' => by
        unfold slotLive
        iintro ⟨%γs'', %Hs'', Hl⟩ Hg0
        rw [Hγs'] at Hs''; cases Hs''
        icases ghostVar_agree _ _ _ _ _ $$ Hl Hg0 with %Hgg
        imodintro
        iframe Hg0
        isplitl [Hl]
        · iexists γs'; iframe Hl; ipureintro; exact Hγs'
        ipureintro; exact Hgg) HS' Hcut
    $$ Hl1 Hdur Hpend Hhd Hb with ⟨Hl1, Hdur, -, -⟩
  imod Hclose $$ [Hxv Hsv Hxg Hl1 Hlt Hlw Hll Hlq] with -
  · inext; ileft
    iunfold crashLeft
    iexists γs, V, g
    isplitr; · ipureintro; exact Hs
    iframe Hxv Hsv Hxg Hl1 Hlt Hlw Hll Hlq
  imodintro
  iframe Hdur
  isplitl [Htok]
  · iframe Htok Hslot Hcinv Hrci
    isplitr; · iexact Hinv
    ipureintro; exact Hnz
  iframe Hgi Hgv

/-- (2026-11-30, S0) **Moving the durable half to a cut state of the queue's head, at the batch's term
and vote** (`raft_cut_core` at a write point that writes them, #67's order; the batch's vote pending
in the cut state, `ownDurGhostR`): the slot read, not changed.
the durable half at `S` (the state before the batch, `S0`, or an earlier cut state of it, whose
`S0`-invariants the caller keeps: `durPers γ id S0 E0`) moves to `S0.cutAt snap es k`; the batch
stays queued, and the caller gets (or keeps) `S0`'s invariants over the batch's entered maps. -/
theorem raft_cut_coreTVG (E : CoPset) (γ : RaftNames) (id : w64) (S S0 : RaftState) (g n : Nat)
    (S' : RaftState) (W E0 : DurMaps) (Sc : RaftState) (Wt : IProp GF) [Persistent Wt] (R : IProp GF)
    (HsE : (↑(slotN γ id) : CoPset) ⊆ E) (HlE : (↑(raftLogN γ) : CoPset) ⊆ E \ ↑(slotN γ id))
    (Hag : ∀ (γs : SlotNames) (g0 : Nat), γ.reSlot !! id = some γs →
      ⊢ R -∗ ghostVar γs.2.2 (1 : Qp).half g0 ={E \ ↑(slotN γ id)}=∗
        R ∗ ghostVar γs.2.2 (1 : Qp).half g0 ∗ ⌜g = g0⌝)
    (Hstep : ∀ π, W = virt E0 π → PromsFresh E0 π →
      ⊢ durShares (GF := GF) γ id (1 : Qp).half E0 -∗ durPers γ id S0 E0 -∗ durPers γ id S' W -∗
        durFrags γ id E0 -∗ promsJust γ id E0 π -∗ ([∗map] k ↦ _u ∈ E0.acks, ackInF γ k.1 k.2) -∗
        Wt ={E \ ↑(slotN γ id)}=∗ durShares γ id (1 : Qp).half E0 ∗ durPersR γ id Sc E0) :
    ⊢ R -∗ ownDurGhost (GF := GF) γ id S -∗ pendBatchAtE γ id g n S' W E0 -∗ slotHeadW γ id g n -∗
      (⌜S = S0⌝ ∨ durPers γ id S0 E0) -∗ Wt ={E}=∗
      R ∗ ownDurGhostR γ id Sc ∗ pendBatchAtE γ id g n S' W E0 ∗
        durPers γ id S0 E0 := by
  iintro HR Hdur Hpend #Hhd Hbase #Hwt
  unfold ownDurGhost
  icases Hdur with ⟨%E1, Hsh1, #Hdp, #Hsinv⟩
  iunfold pendBatchAtE at Hpend
  icases Hpend with ⟨%γs, %Hγs, Hpf, #Hbo⟩
  ihave #Hsi := Hsinv
  iunfold slotInv at Hsi
  iinv Hsi with H Hclose
  iunfold slotBody at H
  icases H with ⟨%γs', %Es, %g0, %hd, %Q, %Mq, >%Hγs', >Hsh0, #>Hfr0, #>Hai0, #>Hav, >Hv0, >Hg0, >Hq,
    >%Hok⟩
  rw [Hγs] at Hγs'; cases Hγs'
  imod Hag γs g0 Hγs $$ HR Hg0 with ⟨HR, Hg0, %Hgg⟩
  subst Hgg
  icombine Hq Hpf gives %HMq
  have HMq' : Mq !! (g, n) = some (SlotEnt.queued ((S', W, E0) : RaftBatch)) := HMq
  icases slotHeadW_lookup γ id γs g n Mq Hγs $$ Hq Hhd with ⟨Hq, %Hh⟩
  obtain ⟨Hok1, Hch⟩ := Hok
  obtain ⟨Hnh, Q', HQ⟩ := Hok1.queued_head HMq' Hh
  subst HQ
  have Hch' : E0 = Es ∧ DurLe Es W ∧ QChain W Q' := Hch
  obtain ⟨HE0, HLe, -⟩ := Hch'
  subst HE0
  icases durShares_agree γ id _ _ E0 E1 $$ Hsh0 Hsh1 with ⟨Hsh0, Hsh1, %HE1⟩
  subst HE1
  -- `S0`'s invariants over the batch's entered maps: the durable half's, or the caller's
  ihave #Hd0 : durPers γ id S0 E0 $$ [Hbase]
  · icases Hbase with (%HSS | #Hb)
    · subst HSS; iexact Hdp
    · iexact Hb
  ihave #Hbo2 := Hbo
  iunfold batchOk at Hbo2
  icases Hbo2 with ⟨%π, %Hπ, #Hj, #Hdp'⟩
  imod Hstep π Hπ.1 Hπ.2 $$ Hsh0 Hd0 Hdp' Hfr0 Hj Hai0 Hwt with ⟨Hsh0, #Hdc⟩
  imod Hclose $$ [Hsh0 Hv0 Hg0 Hq] with -
  · inext
    unfold slotBody
    iexists γs, E0, g, hd, (((S', W, E0) : RaftBatch) :: Q'), Mq
    iframe Hsh0 Hfr0 Hai0 Hav Hv0 Hg0 Hq
    ipureintro
    exact ⟨Hγs, Hok1, Hch⟩
  imodintro
  iframe HR Hd0
  isplitl [Hsh1]
  · unfold ownDurGhostR; iexists E0; iframe Hsh1 Hdc Hsinv
  unfold pendBatchAtE
  iexists γs; iframe Hpf
  iframe Hbo
  ipureintro; exact Hγs

/-- (2026-11-30, S0) `raft_cut_coreTVG` where `CutOk` allows (`durPersR_cut`). -/
theorem raft_cut_coreTV (E : CoPset) (γ : RaftNames) (id : w64) (S S0 : RaftState) (g n : Nat)
    (S' : RaftState) (W E0 : DurMaps) (c : w64) (snap : Option SnapshotM) (es : List EntryM)
    (k : Nat) (T1 V1 : w64) (snap' : Option SnapshotM) (R : IProp GF)
    (HsE : (↑(slotN γ id) : CoPset) ⊆ E) (HlE : (↑(raftLogN γ) : CoPset) ⊆ E \ ↑(slotN γ id))
    (Hag : ∀ (γs : SlotNames) (g0 : Nat), γ.reSlot !! id = some γs →
      ⊢ R -∗ ghostVar γs.2.2 (1 : Qp).half g0 ={E \ ↑(slotN γ id)}=∗
        R ∗ ghostVar γs.2.2 (1 : Qp).half g0 ∗ ⌜g = g0⌝) :
    S' = S0.next T1 V1 c snap es → DurTVLe S0 T1 V1 →
    CutOk S0 snap' es k →
    (snap' = snap ∨ (snap' = none ∧ k = 0)) →
    ⊢ R -∗ ownDurGhost (GF := GF) γ id S -∗ pendBatchAtE γ id g n S' W E0 -∗ slotHeadW γ id g n -∗
      (⌜S = S0⌝ ∨ durPers γ id S0 E0) ={E}=∗
      R ∗ ownDurGhostR γ id (S0.cutAtTV T1 V1 snap' es k) ∗ pendBatchAtE γ id g n S' W E0 ∗
        durPers γ id S0 E0 := by
  intro HS' HTV Hcut Hsn'
  subst HS'
  iintro HR Hdur Hpend #Hhd Hbase
  iapply raft_cut_coreTVG E γ id S S0 g n _ W E0 (S0.cutAtTV T1 V1 snap' es k) iprop(True) R HsE HlE
    Hag (fun π HW Hfr => by
      iintro Hsh #Hd0 #Hd' - #Hj #Hai -
      imod durPersR_cut (E \ ↑(slotN γ id)) γ id S0 E0 W π c snap snap' es k T1 V1 HlE HW Hfr HTV
        Hcut Hsn' $$ Hd0 Hd' Hj Hai with #Hdc
      imodintro
      iframe Hsh Hdc)
    $$ HR Hdur Hpend Hhd Hbase []
  itrivial

variable [CrashGS GF] in
/-- (2026-11-30, S0) **Moving the durable half to a cut state of the queue's head at a crash, at the
batch's term and vote** (`raft_crash_cutQ` over `raft_cut_coreTV`; the cut's vote pending, which the
vacancy then enters, `raft_vacant_mint`)
(`raft_crash_enterQ`'s counterpart): after the generation's crash, the arm's token (which keeps the
generation live in the arm's crash invariant) moves the durable half to the cut state the storage
kept; the batch stays queued, dead with its generation (`raft_crash` then gives the slot back). -/
theorem raft_crash_cutQTVG (E : CoPset) (γ : RaftNames) (id : w64) (S S0 : RaftState) (x : CrashNames)
    (q : Qp) (g n : Nat) (S' : RaftState) (W E0 : DurMaps) (Sc : RaftState) (Wt : IProp GF)
    [Persistent Wt] (HE : ↑(raftN γ) ⊆ E)
    (Hstep : ∀ E', ↑(raftLogN γ) ⊆ E' → ∀ π, W = virt E0 π → PromsFresh E0 π →
      ⊢ durShares (GF := GF) γ id (1 : Qp).half E0 -∗ durPers γ id S0 E0 -∗ durPers γ id S' W -∗
        durFrags γ id E0 -∗ promsJust γ id E0 π -∗ ([∗map] k ↦ _u ∈ E0.acks, ackInF γ k.1 k.2) -∗
        Wt ={E'}=∗ durShares γ id (1 : Qp).half E0 ∗ durPersR γ id Sc E0) :
    ⊢ crashed -∗ raftCrashTok (GF := GF) γ id x -∗ ownDurGhost γ id S -∗ genView γ id x q g -∗
      pendBatchAtE γ id g n S' W E0 -∗ slotHeadW γ id g n -∗ (⌜S = S0⌝ ∨ durPers γ id S0 E0) -∗
      Wt ={E}=∗
      raftCrashTok γ id x ∗ ownDurGhostR γ id Sc ∗ genView γ id x q g := by
  have HC : (↑(crashN γ id x) : CoPset) ⊆ E :=
    fun p hp => HE p (crashNs_raftN γ id p (crashN_sub γ id x p hp))
  have Hdisj : ∀ {s : String}, s ≠ "crash" → ∀ p, p ∈ (↑(raftN γ .@ s) : CoPset) →
      p ∉ (↑(crashN γ id x) : CoPset) := by
    intro s hs p hp h
    have h1 := nclose_subseteq (raftN γ .@ "crash") id p (crashN_sub γ id x p h)
    exact ndot_ne_disjoint (raftN γ) hs p ⟨hp, h1⟩
  have HsE : (↑(slotN γ id) : CoPset) ⊆ E \ ↑(crashN γ id x) := by
    intro p hp
    rw [Iris.Std.LawfulSet.mem_diff]
    exact ⟨HE p (slotN_raftN γ id p hp),
      Hdisj (show "slot" ≠ "crash" by decide) p (nclose_subseteq (raftN γ .@ "slot") id p hp)⟩
  have HlE : (↑(raftLogN γ) : CoPset) ⊆ (E \ ↑(crashN γ id x)) \ ↑(slotN γ id) := by
    intro p hp
    rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff]
    refine ⟨⟨raftLogN_of HE p hp, Hdisj (show "log" ≠ "crash" by decide) p hp⟩, fun h => ?_⟩
    have h1 := nclose_subseteq (raftN γ .@ "slot") id p h
    exact ndot_ne_disjoint (raftN γ) (show "log" ≠ "slot" by decide) p ⟨hp, h1⟩
  iintro #Hc Htok Hdur Hgv Hpend #Hhd Hb #Hwt
  unfold raftCrashTok
  icases Htok with ⟨Htok, #Hinv, #Hslot, #Hcinv, #Hrci, %Hnz⟩
  ihave #Hinv0 := Hinv
  iunfold nodeCrashInv at Hinv0
  imod inv_acc (E := E) HC $$ Hinv0 with ⟨Hi, Hclose⟩
  icases Hi with (>Hcl | ⟨-, >Htok'⟩)
  rotate_left
  · iexfalso
    ihave %Hv := dghostVar_valid_2 x.tok () (DFrac.own 1) () (DFrac.own 1) $$ Htok Htok'
    exact absurd Hv.1 (dfrac_own_one_op_invalid _)
  iunfold crashLeft at Hcl
  icases Hcl with ⟨%γs, %V, %g1, %Hs, Hxv, Hsv, Hxg, Hl1, Hlt, Hlw, Hll, Hlq⟩
  unfold genView
  icases Hgv with ⟨#Hgi, Hgv⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hgv Hxg with %Hg1
  subst Hg1
  imod raft_cut_coreTVG (E \ ↑(crashN γ id x)) γ id S S0 g n S' W E0 Sc Wt (slotLive γ id 1 g)
      HsE HlE
      (fun γs' g0 Hγs' => by
        unfold slotLive
        iintro ⟨%γs'', %Hs'', Hl⟩ Hg0
        rw [Hγs'] at Hs''; cases Hs''
        icases ghostVar_agree _ _ _ _ _ $$ Hl Hg0 with %Hgg
        imodintro
        iframe Hg0
        isplitl [Hl]
        · iexists γs'; iframe Hl; ipureintro; exact Hγs'
        ipureintro; exact Hgg) (Hstep _ HlE)
    $$ Hl1 Hdur Hpend Hhd Hb Hwt with ⟨Hl1, Hdur, -, -⟩
  imod Hclose $$ [Hxv Hsv Hxg Hl1 Hlt Hlw Hll Hlq] with -
  · inext; ileft
    iunfold crashLeft
    iexists γs, V, g
    isplitr; · ipureintro; exact Hs
    iframe Hxv Hsv Hxg Hl1 Hlt Hlw Hll Hlq
  imodintro
  iframe Hdur
  isplitl [Htok]
  · iframe Htok Hslot Hcinv Hrci
    isplitr; · iexact Hinv
    ipureintro; exact Hnz
  iframe Hgi Hgv

variable [CrashGS GF] in
/-- (2026-11-30, S0) `raft_crash_cutQTVG` where `CutOk` allows (`durPersR_cut`). -/
theorem raft_crash_cutQTV (E : CoPset) (γ : RaftNames) (id : w64) (S S0 : RaftState) (x : CrashNames)
    (q : Qp) (g n : Nat) (S' : RaftState) (W E0 : DurMaps) (c : w64) (snap : Option SnapshotM)
    (es : List EntryM) (k : Nat) (T1 V1 : w64) (snap' : Option SnapshotM) :
    ↑(raftN γ) ⊆ E →
    S' = S0.next T1 V1 c snap es → DurTVLe S0 T1 V1 →
    CutOk S0 snap' es k →
    (snap' = snap ∨ (snap' = none ∧ k = 0)) →
    ⊢ crashed -∗ raftCrashTok (GF := GF) γ id x -∗ ownDurGhost γ id S -∗ genView γ id x q g -∗
      pendBatchAtE γ id g n S' W E0 -∗ slotHeadW γ id g n -∗ (⌜S = S0⌝ ∨ durPers γ id S0 E0) ={E}=∗
      raftCrashTok γ id x ∗ ownDurGhostR γ id (S0.cutAtTV T1 V1 snap' es k) ∗ genView γ id x q g := by
  intro HE HS' HTV Hcut Hsn'
  subst HS'
  iintro #Hc Htok Hdur Hgv Hpend #Hhd Hb
  iapply raft_crash_cutQTVG E γ id S S0 x q g n _ W E0 (S0.cutAtTV T1 V1 snap' es k) iprop(True) HE
    (fun E' HlE π HW Hfr => by
      iintro Hsh #Hd0 #Hd' - #Hj #Hai -
      imod durPersR_cut E' γ id S0 E0 W π c snap snap' es k T1 V1 HlE HW Hfr HTV
        Hcut Hsn' $$ Hd0 Hd' Hj Hai with #Hdc
      imodintro
      iframe Hsh Hdc)
    $$ Hc Htok Hdur Hgv Hpend Hhd Hb []
  itrivial

end cutLaws

end EtcdGrove
end Perennial
