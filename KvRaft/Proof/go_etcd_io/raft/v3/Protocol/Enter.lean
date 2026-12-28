-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/Protocol/Enter.lean` (etc/copy-part.py; rerun it, do not edit).
/-
# Entering a batch, restarting and stopping a node (2026-10-31, durability stage I-1)

`notes/raft-durability-proof-plan.md`, I-1, as amended by its review 1. The lemmas that move a
node's promises between its volatile half (`ownRaftGhost`), its slot (`slotInv`, `raftIdSlot`) and its
durable half (`ownDurGhost`, `raftState`'s sealed body), all defined in `Protocol/GhostState.lean`:

- `ownRaftGhost_cut`, at a `Ready`: the outbox drained (as `ownRaftGhost_drain`), the promises made
  since the last cut queued in the slot as a batch entering `S'` (`pendBatch`), the drained
  messages' facts behind the batch's fragments.
- `raft_enter`, when the client enters the batch: its promises minted in the authorities, the
  durable half moved to `S'`, the batch's fragments out (which release the drained messages).
- `raft_restart`, `raft_start_boot`: a node's volatile half built from the durable half and the
  vacant slot (R8: the durable half given back), at a restart from storage at a base `b` and commit
  `c` (`restartP`), or at a cluster's bootstrap (`bootPState`).
- `raft_stop`: the volatile half and the whole generation give back the vacant slot, the
  generation bumped (R8), so that a batch cut and not entered is dead.
- R4's restart lemmas: `S.commit`'s certificate at a lower stored commit, and the agreement of the
  acknowledgements of `S.term` above it, from Leader Completeness.

Statements only: the proofs are stage II's (`-- PORT(durability stage II)`).
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.Protocol.Facts

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI GMap go_etcd_io.raft.v3

section enter
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
variable [LagMode]

/-- (stage II helper) -/
instance durFrags_timeless (γ : RaftNames) (id : w64) (W : DurMaps) :
    Timeless (durFrags (GF := GF) γ id W) := by
  unfold durFrags; infer_instance

/-- (stage II helper) Two ghost map authorities agree, kept. -/
private theorem auth_agree_keep {K V : Type} [DecidableEq K] [Pos.Countable K] [Pos.Countable V]
    (γm : GName) (q1 q2 : Qp) (m1 m2 : GMap K V) :
    iprop(ghostMapAuth (GF := GF) γm q1 m1 ∗ ghostMapAuth γm q2 m2) ⊢
      iprop(ghostMapAuth (GF := GF) γm q1 m1 ∗ ghostMapAuth γm q2 m2) ∗ ⌜m1 = m2⌝ :=
  persistent_entails_left (by iintro ⟨H1, H2⟩; iapply ghostMapAuth_agree $$ H1 H2)

/-- (stage II helper) Two event-history authorities agree, kept. -/
private theorem evs_agree_keep (γe : GName) (q1 q2 : Qp) (l1 l2 : List Aev) :
    iprop(monoListAuthOwn (GF := GF) γe q1 l1 ∗ monoListAuthOwn γe q2 l2) ⊢
      iprop(monoListAuthOwn (GF := GF) γe q1 l1 ∗ monoListAuthOwn γe q2 l2) ∗ ⌜l1 = l2⌝ :=
  persistent_entails_left (by
    iintro ⟨H1, H2⟩
    ihave %H := monoListAuthOwn_agree _ _ _ _ _ $$ H1 H2
    ipureintro; exact H.2)

/-- (stage II helper) Two shares of a node's promise authorities are at the same maps. -/
theorem durShares_agree (γ : RaftNames) (id : w64) (q1 q2 : Qp) (E1 E2 : DurMaps) :
    ⊢ durShares (GF := GF) γ id q1 E1 -∗ durShares γ id q2 E2 -∗
      durShares γ id q1 E1 ∗ durShares γ id q2 E2 ∗ ⌜E1 = E2⌝ := by
  unfold durShares
  iintro ⟨%γv, %γa, %γc, %γl, %γe, %Hn, Hv, Ha, Hc, Hl, He⟩
    ⟨%γv', %γa', %γc', %γl', %γe', %Hn', Hv', Ha', Hc', Hl', He'⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := Hn
  obtain ⟨h1', h2', h3', h4', h5'⟩ := Hn'
  rw [h1] at h1'; rw [h2] at h2'; rw [h3] at h3'; rw [h4] at h4'; rw [h5] at h5'
  cases h1'; cases h2'; cases h3'; cases h4'; cases h5'
  icases auth_agree_keep γv _ _ E1.voted E2.voted $$ [$Hv $Hv'] with ⟨⟨Hv, Hv'⟩, %E1v⟩
  icases auth_agree_keep γa _ _ E1.acks E2.acks $$ [$Ha $Ha'] with ⟨⟨Ha, Ha'⟩, %E1a⟩
  icases auth_agree_keep γc _ _ E1.camps E2.camps $$ [$Hc $Hc'] with ⟨⟨Hc, Hc'⟩, %E1c⟩
  icases auth_agree_keep γl _ _ E1.vlogs E2.vlogs $$ [$Hl $Hl'] with ⟨⟨Hl, Hl'⟩, %E1l⟩
  icases evs_agree_keep γe _ _ E1.evs E2.evs $$ [$He $He'] with ⟨⟨He, He'⟩, %E1e⟩
  isplitl [Hv Ha Hc Hl He]
  · iexists γv, γa, γc, γl, γe
    iframe Hv Ha Hc Hl He
    ipureintro; exact ⟨h1, h2, h3, h4, h5⟩
  isplitl
  · iexists γv, γa, γc, γl, γe
    iframe Hv' Ha' Hc' Hl' He'
    ipureintro; exact ⟨h1, h2, h3, h4, h5⟩
  ipureintro
  cases E1; cases E2
  simp only at E1v E1a E1c E1l E1e
  subst E1v E1a E1c E1l E1e; rfl

variable [CrashGS GF] in
/-- The slot invariant is inside raft's namespace. -/
theorem slotN_raftN (γ : RaftNames) (id : w64) : (↑(slotN γ id) : CoPset) ⊆ ↑(raftN γ) :=
  fun p hp => nclose_subseteq (raftN γ) "slot" p (nclose_subseteq _ _ p hp)

/-! ### The crash invariant's pieces through their views (2026-11-21) -/

variable [CrashGS GF] in
/-- **The generation, read through its view** against the slot's half `g0` (the slot invariant
open): the arm's crash invariant holds the whole generation. -/
theorem genView_slot_agree (E : CoPset) (γ : RaftNames) (id : w64) (x : CrashNames) (q : Qp)
    (g g0 : Nat) (γs : SlotNames) :
    γ.reSlot !! id = some γs → ↑(crashNs γ id) ⊆ E →
    ⊢ notCrashed -∗ genView (GF := GF) γ id x q g -∗ ghostVar γs.2.2 (1 : Qp).half g0 ={E}=∗
      notCrashed ∗ genView γ id x q g ∗ ghostVar γs.2.2 (1 : Qp).half g0 ∗ ⌜g = g0⌝ := by
  intro Hs HE
  unfold genView
  iintro Hnc ⟨#Hinv, Hg⟩ Hg0
  imod nodeCrashInv_acc E γ id x iprop(ghostVar x.g q.half g ∗ ghostVar γs.2.2 (1 : Qp).half g0 ∗
      ⌜g = g0⌝) HE $$ Hnc Hinv [Hg Hg0] with ⟨Hnc, Hg, Hg0, %Heq⟩
  · iintro Hl
    icases crashLens_g γ id x $$ Hl with ⟨Hp, Hback⟩
    unfold crashG slotLive
    icases Hp with ⟨%g1, Hxg, %γs', %Hs', Hl1⟩
    rw [Hs] at Hs'; cases Hs'
    icases ghostVar_agree _ _ _ _ _ $$ Hg Hxg with %H1
    icases ghostVar_agree _ _ _ _ _ $$ Hl1 Hg0 with %H2
    imodintro
    iframe Hg Hg0
    isplitl [Hxg Hl1 Hback]
    · iapply Hback; iexists g1; iframe Hxg; iexists γs; iframe Hl1; ipureintro; exact Hs
    ipureintro; rw [H1, H2]
  imodintro
  iframe Hnc Hg Hg0 Hinv
  ipureintro; exact Heq

variable [CrashGS GF] in
/-- **The virtual maps set through their view** (the cut), against the slot's halves of the
virtual maps `V0` and the generation `g0` (the slot invariant open): the generation is the view's,
and the slot's half of `V` (in the crash invariant) and the view move to `W` with the slot's. -/
theorem crash_virt_set (E : CoPset) (γ : RaftNames) (id : w64) (x : CrashNames) (q : Qp)
    (g g0 : Nat) (γs : SlotNames) (V V0 W : DurMaps) :
    γ.reSlot !! id = some γs → ↑(crashNs γ id) ⊆ E →
    ⊢ notCrashed -∗ genView (GF := GF) γ id x q g -∗ cview γ id CrashNames.v (1 : Qp).half V -∗
      ghostVar γs.1 (1 : Qp).half V0 -∗ ghostVar γs.2.2 (1 : Qp).half g0 ={E}=∗
      notCrashed ∗ genView γ id x q g ∗ cview γ id CrashNames.v (1 : Qp).half W ∗
      ghostVar γs.1 (1 : Qp).half W ∗ ghostVar γs.2.2 (1 : Qp).half g0 ∗ ⌜g = g0 ∧ V = V0⌝ := by
  intro Hs HE
  unfold genView
  iintro Hnc ⟨#Hinv, Hg⟩ Hv Hv0 Hg0
  unfold cview
  icases Hv with ⟨%x', #Hinv', Hv⟩
  imod nodeCrashInv_agree E γ id x x' HE $$ Hnc Hinv Hinv' with ⟨Hnc, %Hxx⟩
  subst Hxx
  imod nodeCrashInv_acc E γ id x iprop(ghostVar x.g q.half g ∗ ghostVar x.v (1 : Qp).half W ∗
      ghostVar γs.1 (1 : Qp).half W ∗ ghostVar γs.2.2 (1 : Qp).half g0 ∗ ⌜g = g0 ∧ V = V0⌝) HE
      $$ Hnc Hinv [Hg Hv Hv0 Hg0] with ⟨Hnc, Hg, Hv, Hv0, Hg0, %Heq⟩
  · iintro Hl
    unfold crashLeft slotLive
    icases Hl with ⟨%γs', %V1, %g1, %Hs', Hxv, Hsv, Hxg, ⟨%γs'', %Hs'', Hl1⟩, Ht, Hw, Hll, Hq⟩
    rw [Hs] at Hs'; cases Hs'
    rw [Hs] at Hs''; cases Hs''
    icases ghostVar_agree _ _ _ _ _ $$ Hv Hxv with %HV1
    icases ghostVar_agree _ _ _ _ _ $$ Hsv Hv0 with %HV0
    icases ghostVar_agree _ _ _ _ _ $$ Hg Hxg with %Hg1
    icases ghostVar_agree _ _ _ _ _ $$ Hl1 Hg0 with %Hg01
    imod ghostVar_update_halves W γs.1 _ _ $$ Hsv Hv0 with ⟨Hsv, Hv0⟩
    imod ghostVar_update_halves W x.v _ _ $$ Hv Hxv with ⟨Hv, Hxv⟩
    imodintro
    isplitl [Hxv Hsv Hxg Hl1 Ht Hw Hll Hq]
    · iexists γs, W, g1
      isplitr; · ipureintro; exact Hs
      isplitl [Hxv]; · iexact Hxv
      isplitl [Hsv]; · iexact Hsv
      isplitl [Hxg]; · iexact Hxg
      isplitl [Hl1]; · iexists γs; iframe Hl1; ipureintro; exact Hs
      iframe Ht Hw Hll Hq
    isplitl [Hg]; · iexact Hg
    isplitl [Hv]; · iexact Hv
    isplitl [Hv0]; · iexact Hv0
    isplitl [Hg0]; · iexact Hg0
    ipureintro; exact ⟨by rw [Hg1, Hg01], by rw [HV1, HV0]⟩
  imodintro
  isplitl [Hnc]; · iexact Hnc
  isplitl [Hg]; · iframe Hinv Hg
  isplitl [Hv]; · iexists x; iframe Hinv Hv
  isplitl [Hv0]; · iexact Hv0
  isplitl [Hg0]; · iexact Hg0
  ipureintro; exact Heq

variable [CrashGS GF] in
/-- **An armed vacancy's pieces, read** against the slot's halves `V0`, `g0` (the slot invariant
open; a start or a restart): the views are the slot's, and the leader-side maps' fragments, with
their campaigns, come out of the crash invariant. -/
theorem armed_read (E : CoPset) (γ : RaftNames) (id : w64) (x : CrashNames) (V : DurMaps) (g : Nat)
    (terms : GMap w64 TermRec) (wins : GMap w64 (GSet w64)) (lcm rqm : GMap w64 GName)
    (γs : SlotNames) (V0 : DurMaps) (g0 : Nat) :
    γ.reSlot !! id = some γs → ↑(crashNs γ id) ⊆ E →
    ⊢ notCrashed -∗ nodeCrashInv (GF := GF) γ id x -∗ ghostVar x.v (1 : Qp).half V -∗
      ghostVar x.g (1 : Qp).half g -∗ ghostVar x.t (1 : Qp).half terms -∗
      ghostVar x.w (1 : Qp).half wins -∗ ghostVar x.l (1 : Qp).half lcm -∗
      ghostVar x.q (1 : Qp).half rqm -∗ ghostVar γs.1 (1 : Qp).half V0 -∗
      ghostVar γs.2.2 (1 : Qp).half g0 ={E}=∗
      notCrashed ∗ ghostVar x.v (1 : Qp).half V ∗ ghostVar x.g (1 : Qp).half g ∗
      ghostVar x.t (1 : Qp).half terms ∗ ghostVar x.w (1 : Qp).half wins ∗
      ghostVar x.l (1 : Qp).half lcm ∗ ghostVar x.q (1 : Qp).half rqm ∗
      ghostVar γs.1 (1 : Qp).half V0 ∗ ghostVar γs.2.2 (1 : Qp).half g0 ∗ ⌜V = V0 ∧ g = g0⌝ ∗
      (∃ γm, ⌜γ.reTerms !! id = some γm⌝ ∗ [∗map] t ↦ a ∈ terms, t ↪[γm]□ a ∗ campKey γ id t) ∗
      (∃ γw, ⌜γ.reWins !! id = some γw⌝ ∗ [∗map] t ↦ a ∈ wins, t ↪[γw]□ a ∗ campKey γ id t) ∗
      (∃ γl, ⌜γ.reLcm !! id = some γl⌝ ∗ [∗map] t ↦ a ∈ lcm, t ↪[γl]□ a ∗ campKey γ id t) ∗
      (∃ γq, ⌜γ.reRdq !! id = some γq⌝ ∗ [∗map] t ↦ a ∈ rqm, t ↪[γq]□ a ∗ campKey γ id t) := by
  intro Hs HE
  iintro Hnc #Hinv Hv Hg Ht Hw Hl Hq Hv0 Hg0
  iapply nodeCrashInv_acc E γ id x _ HE $$ Hnc Hinv
  iintro Hcl
  unfold crashLeft slotLive leadPiece
  icases Hcl with ⟨%γs', %V1, %g1, %Hs', Hxv, Hsv, Hxg, ⟨%γs'', %Hs'', Hl1⟩,
    ⟨%mt, %γm, %Hm, Hxt, Hat, #Hft⟩, ⟨%mw, %γw, %Hw', Hxw, Haw, #Hfw⟩,
    ⟨%ml, %γl, %Hl', Hxl, Hal, #Hfl⟩, ⟨%mq, %γq, %Hq', Hxq, Haq, #Hfq⟩⟩
  rw [Hs] at Hs'; cases Hs'
  rw [Hs] at Hs''; cases Hs''
  icases ghostVar_agree _ _ _ _ _ $$ Hv Hxv with %HV1
  icases ghostVar_agree _ _ _ _ _ $$ Hsv Hv0 with %HV0
  icases ghostVar_agree _ _ _ _ _ $$ Hg Hxg with %Hg1
  icases ghostVar_agree _ _ _ _ _ $$ Hl1 Hg0 with %Hg01
  icases ghostVar_agree _ _ _ _ _ $$ Ht Hxt with %Ht1
  icases ghostVar_agree _ _ _ _ _ $$ Hw Hxw with %Hw1
  icases ghostVar_agree _ _ _ _ _ $$ Hl Hxl with %Hl1'
  icases ghostVar_agree _ _ _ _ _ $$ Hq Hxq with %Hq1
  subst Ht1 Hw1 Hl1' Hq1
  imodintro
  isplitl [Hxv Hsv Hxg Hl1 Hxt Hat Hxw Haw Hxl Hal Hxq Haq]
  · iexists γs, V1, g1
    isplitr; · ipureintro; exact Hs
    isplitl [Hxv]; · iexact Hxv
    isplitl [Hsv]; · iexact Hsv
    isplitl [Hxg]; · iexact Hxg
    isplitl [Hl1]; · iexists γs; iframe Hl1; ipureintro; exact Hs
    isplitl [Hxt Hat]; · iexists terms, γm; iframe Hxt Hat Hft; ipureintro; exact Hm
    isplitl [Hxw Haw]; · iexists wins, γw; iframe Hxw Haw Hfw; ipureintro; exact Hw'
    isplitl [Hxl Hal]; · iexists lcm, γl; iframe Hxl Hal Hfl; ipureintro; exact Hl'
    iexists rqm, γq; iframe Hxq Haq Hfq; ipureintro; exact Hq'
  isplitl [Hv]; · iexact Hv
  isplitl [Hg]; · iexact Hg
  isplitl [Ht]; · iexact Ht
  isplitl [Hw]; · iexact Hw
  isplitl [Hl]; · iexact Hl
  isplitl [Hq]; · iexact Hq
  isplitl [Hv0]; · iexact Hv0
  isplitl [Hg0]; · iexact Hg0
  isplitr; · ipureintro; exact ⟨by rw [HV1, HV0], by rw [Hg1, Hg01]⟩
  isplitr; · iexists γm; iframe Hft; ipureintro; exact Hm
  isplitr; · iexists γw; iframe Hfw; ipureintro; exact Hw'
  isplitr; · iexists γl; iframe Hfl; ipureintro; exact Hl'
  iexists γq; iframe Hfq; ipureintro; exact Hq'

/-- The slot invariant opens inside a ghost step (the commit invariant's registry half open). -/
theorem slotN_sub (γ : RaftNames) (id : w64) :
    (↑(slotN γ id) : CoPset) ⊆ ⊤ \ ↑(raftRegN γ) :=
  slotN_sub_reg

/-- (stage II helper) One entry's record out of `logRecs`. -/
private theorem logRecs_elem' (γ : RaftNames) (b : entryID) (es : List EntryM)
    (k : Nat) (x : EntryM) :
    es[k]? = some x → uint.Z b.index' + (k : Int) + 1 < 2 ^ 64 →
    logRecs (GF := GF) γ b es ⊢ ∃ pt, ⌜plogTermAt b es (pidx b k) = some pt⌝ ∗ isEntryR γ x pt := by
  intro Hk Hr
  unfold logRecs
  refine (BigSepL.bigSepL_lookup (Φ := fun k e =>
    if uint.Z b.index' + (k : Int) + 1 < 2 ^ 64
    then iprop(∃ pt, ⌜plogTermAt b es (pidx b k) = some pt⌝ ∗ isEntryR (GF := GF) γ e pt)
    else iprop(True)) Hk).trans ?_
  simp only [Hr, ↓reduceIte]
  exact .rfl

/-- (stage II helper) `logRecs` from each in-range entry's record. -/
private theorem logRecs_intro' (γ : RaftNames) (b : entryID) (es : List EntryM) :
    ⊢ □ (∀ (k : Nat) (x : EntryM),
          ⌜es[k]? = some x ∧ uint.Z b.index' + (k : Int) + 1 < 2 ^ 64⌝ →
          ∃ pt, ⌜plogTermAt b es (pidx b k) = some pt⌝ ∗ isEntryR (GF := GF) γ x pt) -∗
      logRecs γ b es := by
  iintro #H
  unfold logRecs
  iapply BigSepL.bigSepL_forall_elim
  iintro %k %x Hk
  ipure Hk
  split
  · rename_i Hr
    iapply H $$ %k %x
    ipureintro; exact ⟨Hk, Hr⟩
  · itrivial

/-- (stage II helper) The records of a full log's suffix after its first `m` entries, at the base
`b` of that prefix. -/
theorem logRecs_drop (γ : RaftNames) (F : List EntryM) (b : entryID) (m : Nat) :
    FullOk b (F.take m) → uint.Z b.index' = m →
    ⊢ logRecs (GF := GF) γ base0 F -∗ logRecs γ b (F.drop m) := by
  intro Hfull Hbm
  iintro #H
  iapply logRecs_intro'
  imodintro
  iintro %k %x %Hk
  obtain ⟨Hk, Hr⟩ := Hk
  rw [List.getElem?_drop] at Hk
  have Hr' : uint.Z (base0 : entryID).index' + ((m + k : Nat) : Int) + 1 < 2 ^ 64 := by
    rw [base0_index]; push_cast; omega
  ihave ⟨%pt, %Hpt, #He⟩ := logRecs_elem' γ base0 F (m + k) x Hk Hr' $$ H
  iexists pt; iframe He; ipureintro
  have Hlt : (m : Int) + k < 2 ^ 64 := by omega
  have Hp : pidx b k = pidx base0 (m + k) := by
    unfold pidx; rw [base0_index, Hbm]; congr 1; push_cast; omega
  have Hj : uint.Z b.index' ≤ uint.Z (pidx base0 (m + k)) := by
    unfold pidx; rw [base0_index, Hbm]
    rw [uint_Z_W64 _ (by push_cast; omega) (by push_cast; omega)]; push_cast; omega
  rw [Hp, ← full_term_at b (F.take m) (F.drop m) _ Hfull Hj, List.take_append_drop]
  exact Hpt

/-- The state a node restarts in from a storage holding `S` from the base `b` with the commit
index `c`: a follower of `S.term`, with `S`'s vote, no leader, an empty tally and outbox. -/
def restartP (S : RaftState) (b : entryID) (c : w64) : PState :=
  { initPState with term := S.term, vote := S.vote, base := b, log := S.entsFrom b, commit := c }

/-- (stage II helper) Two cuts of one full log agree above both bases. -/
private theorem plog_rebase_eq (b1 b2 : entryID) (fp1 es1 fp2 es2 : List EntryM) (i : w64) :
    FullOk b1 fp1 → FullOk b2 fp2 → fp1 ++ es1 = fp2 ++ es2 →
    uint.Z b1.index' ≤ uint.Z i → uint.Z b2.index' ≤ uint.Z i →
    plogTermAt b1 es1 i = plogTermAt b2 es2 i ∧ plogLastIndexZ b1 es1 = plogLastIndexZ b2 es2 := by
  intro H1 H2 He Hi1 Hi2
  refine ⟨?_, ?_⟩
  · rw [← full_term_at b1 fp1 es1 i H1 Hi1, ← full_term_at b2 fp2 es2 i H2 Hi2, He]
  · rw [← full_last_index b1 fp1 es1 H1, ← full_last_index b2 fp2 es2 H2, He]

/-- The justifications of a pending list, head and tail. -/
theorem promsJust_cons (γ : RaftNames) (id : w64) (W : DurMaps) (p : Prom) (π : List Prom) :
    promsJust (GF := GF) γ id W (p :: π) ⊣⊢ promJust γ id W p ∗ promsJust γ id (W.add p) π := by
  unfold promsJust
  exact BigSepL.bigSepL_cons

variable [CrashGS GF] in
/-- (stage II helper, 2026-11-01, approved repair 1) **The acknowledgements' leaders of a pending
list's maps** (`ackInF`), given the fragments of maps above them: the entered ones' (given), and
each pending acknowledgement's from its justification. -/
theorem acksInF_virt (γ : RaftNames) (id : w64) (W : DurMaps) :
    ∀ (π : List Prom) (V : DurMaps), PromsFresh V π → DurLe (virt V π) W →
    ⊢ promsJust (GF := GF) γ id V π -∗
      □ (durFrags γ id W -∗ [∗map] k ↦ _u ∈ V.acks, ackInF γ k.1 k.2) -∗
      □ (durFrags γ id W -∗ [∗map] k ↦ _u ∈ (virt V π).acks, ackInF γ k.1 k.2)
  | [], V, _, _ => by
    iintro - #H
    rw [virt_nil]; iexact H
  | p :: π, V, Hfr, Hle => by
    rw [PromsFresh_cons] at Hfr
    obtain ⟨Hf1, Hf2⟩ := Hfr
    rw [virt_cons] at Hle ⊢
    have HleV : DurLe V W :=
      DurLe_trans _ _ _ (DurLe_add V p Hf1) (DurLe_trans _ _ _ (DurLe_virt _ π Hf2) Hle)
    iintro #Hj #H
    icases (promsJust_cons γ id V p π).1 $$ Hj with ⟨#Hj1, #Hj2⟩
    iapply acksInF_virt γ id W π (V.add p) Hf2 Hle $$ Hj2
    imodintro
    iintro #Hf
    ihave #Hm := H $$ Hf
    cases p with
    | ack T i =>
      iunfold promJust at Hj1
      ihave #Hn := Hj1 $$ []
      · iapply durFrags_campFrags; iapply durFrags_mono γ id V W HleV $$ Hf
      iunfold promNeed at Hn
      rw [show (V.add (.ack T i)).acks = <[(T, i) := ()]> V.acks from rfl]
      iapply (BigSepM.bigSepM_insert_elim (Φ := fun (k : w64 × w64) (_ : Unit) =>
        ackInF (GF := GF) γ k.1 k.2) (m := V.acks) (i := (T, i)) (x := ())) $$ Hn Hm
    | vote T c d Fv => rw [show (V.add (.vote T c d Fv)).acks = V.acks from rfl]; iexact Hm
    | camp T F k => rw [show (V.add (.camp T F k)).acks = V.acks from rfl]; iexact Hm
    | close T => rw [show (V.add (.close T)).acks = V.acks from rfl]; iexact Hm

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- (stage II helper) **The durable invariants at the cut**, from the volatile ones: the cut
state `S'` has the node's term, vote and commit, and its full log (`DurFull`), with its base at
most the commit; the acknowledgements of the term above the commit agree with the log -- a
non-leader's by `acksOk`, a leader's own from its own prefix (`ownLogGhost_lead_full`). -/
theorem cut_durPers (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps)
    (S' : RaftState) :
    S'.term = s.term → S'.vote = s.vote → S'.commit = s.commit →
    uint.Z S'.base.index' ≤ uint.Z s.commit → VoteHistOk W.voted s →
    -- (2026-11-24, the campaign map's closure) the cut's term has its key set (`ownRaftGhost_cut`)
    (W.camps !! s.term).isSome →
    ⊢ (□ ∀ fp, ⌜FullOk s.base fp⌝ -∗ logRecs (GF := GF) γ base0 fp -∗ ⌜DurFull S' (fp ++ s.log)⌝) -∗
      leaderWit γ id s -∗ ownLogGhost γ id s kl W -∗
      □ (durFrags γ id W -∗ [∗map] k ↦ _u ∈ W.acks, ackInF γ k.1 k.2) -∗
      ownLogGhost γ id s kl W ∗ durPers γ id S' W := by
  intro Ht Hv Hc Hbc Hvh Hset
  iintro #Hdf #Hlw Hlg #Hai
  -- a leader's own prefix, for its own acknowledgements
  ihave HL : iprop((□ (⌜s.role = .leader⌝ -∗ ∃ fpL, leadPrefix (GF := GF) γ id s.term s.base s.log ∗
      lpfull γ id s.term s.base s.log fpL)) ∗ ownLogGhost γ id s kl W) $$ [Hlg]
  · by_cases Hr : s.role = .leader
    · unfold leaderWit
      rw [Hr]
      icases ownLogGhost_lead_full γ id s kl W Hr $$ Hlw Hlg with ⟨⟨%fpL, #Hp, #Hpf, -⟩, Hlg⟩
      iframe Hlg
      imodintro; iintro -; iexists fpL; iframe Hp Hpf
    · iframe Hlg
      imodintro; iintro %h; exact absurd h Hr
  icases HL with ⟨#HL, Hlg⟩
  unfold ownLogGhost
  icases Hlg with ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  obtain ⟨HfullB, HwfS, Htle⟩ := Hfull
  ihave %HDF := Hdf $$ %fp %HfullB Hfrecs
  obtain ⟨Hents, HfB'⟩ := HDF
  have HwfF : PlogWf base0 (fp ++ s.log) := full_wf _ _ _ HfullB HwfS
  ihave #HrF := logRecs_full γ s.base fp s.log HfullB $$ Hfrecs Hrecs
  have Hm : (uint.nat S'.base.index' : Int) = uint.Z S'.base.index' := uint_nat_eq _
  generalize Hmd : uint.nat S'.base.index' = m at Hents HfB' Hm
  generalize HF : fp ++ s.log = F at HwfF Hents HfB' Htle
  have Hfeq : F.take m ++ S'.ents = F := by rw [Hents, List.take_append_drop]
  have HlastS : plogLastIndexZ S'.base S'.ents = plogLastIndexZ s.base s.log := by
    rw [← full_last_index S'.base (F.take m) S'.ents HfB', Hfeq, ← HF,
      full_last_index s.base fp s.log HfullB]
  have HcI := Hlog_ok.2.1
  have HcL := Hlog_ok.2.2
  have Hsb : uint.Z s.base.index' ≤ uint.Z s.commit := HcI
  -- the log's two cuts agree above both bases
  have Hre : ∀ i : w64, uint.Z s.commit < uint.Z i →
      plogTermAt s.base s.log i = plogTermAt S'.base S'.ents i ∧
      plogLastIndexZ s.base s.log = plogLastIndexZ S'.base S'.ents := by
    intro i hi
    exact plog_rebase_eq s.base S'.base fp s.log (F.take m) S'.ents i HfullB HfB'
      (by rw [HF, Hfeq]) (by omega) (by omega)
  isplitl [Hterms Htlog Hwins]
  · iexists γm, terms, fp, γw, wins
    rw [HF]
    iframe Hterms Htlog Hwins Htfrags Hacks_ok Hrecs Hmatched Hbase Hfrecs Hcown Hclink Hvlogs_ok
      Hhists Hwfrags Hkl Hinv
    isplitr; · ipureintro; exact Htname
    isplitr; · ipureintro; exact Hterms_ok
    isplitr; · ipureintro; exact Hacks_term
    isplitr; · ipureintro; exact Hlog_ok
    isplitr; · iexact Hcommit
    isplitr; · ipureintro; exact ⟨HfullB, HwfS, Htle⟩
    isplitr; · ipureintro; exact Hcamps_ok
    isplitr; · ipureintro; exact Hwname
    isplitr; · ipureintro; exact Hwins_ok
    isplitr; · ipureintro; exact Hevs
    isplitr; · iexact Hcmt
    isplitr; · ipureintro; exact Hlacks
    rw [← HF]; iexact Hboot
  unfold durPers
  iexists kl, F.take m
  rw [Hfeq]
  isplitr
  · ipureintro
    refine ⟨?_, fun k hk => by rw [Ht]; exact Hacks_term k hk, fun T hT => by rw [Ht]; exact Hcamps_ok T hT,
      by rw [Ht]; exact Hevs, HfB', ?_, fun j x Hx => by rw [Ht]; exact (Htle j x Hx).1,
      by rw [Hc]; exact Hbc, by rw [HlastS, Hc]; exact HcL⟩
    · unfold VoteHistOkD; rw [Ht, Hv]; exact Hvh
    · rw [Hents]
      intro k e Hk
      rw [List.getElem?_drop] at Hk
      have := HwfF _ _ Hk
      rw [base0_index] at this
      push_cast at this ⊢; omega
  isplitr
  · rw [Hents]; iapply logRecs_drop γ F S'.base m HfB' Hm.symm $$ HrF
  isplitr
  · unfold baseOk
    by_cases H0 : uint.Z S'.base.index' = 0
    · ileft; ipureintro; exact H0
    · iright
      have Hbt : plogTermAt base0 F S'.base.index' = some S'.base.term' := by
        rw [← Hfeq, full_term_at _ _ _ _ HfB' (Int.le_refl _), plogTermAt_base]
      obtain ⟨e, He, Hei, Het⟩ := plogTermAt_some_entry base0 F S'.base.index' S'.base.term'
        (PlogWf_wfR _ _ HwfF) Hbt (by rw [base0_index]; have := uint_Z_nonneg S'.base.index'; omega)
      rw [base0_index] at He
      ihave ⟨%pt, -, #Her⟩ := logRecs_lookup γ F _ e He
        (by have := uint_Z_lt S'.base.index'; omega) $$ HrF
      unfold isSnapMeta
      iexists e
      isplitr
      · unfold isEntry; iexists pt; iexact Her
      ipureintro; exact ⟨Het, Hei⟩
  isplitr; · iapply logRecs_take γ F m $$ HrF
  isplitr; · iunfold vlogsOk at Hvlogs_ok; rw [Ht]; iexact Hvlogs_ok
  isplitr
  · iunfold histsOk at Hhists
    have Hb : bndD S' kl = bnd s kl := by cases kl <;> simp [bnd, bndD, Ht]
    rw [Hb]; iexact Hhists
  isplitr
  · cases kl with
    | none => unfold klOkD; itrivial
    | some ldr =>
      unfold klOkD
      iunfold klOk at Hkl
      icases Hkl with ⟨#Hw, -⟩
      rw [Ht, Hv]; iexact Hw
  isplitr
  · by_cases Hr : s.role = .leader
    · iapply (BigSepM.bigSepM_forall (Φ := fun (k : w64 × w64) (_ : Unit) =>
        iprop(∀ (_ : k.1 = S'.term ∧ uint.Z S'.commit < uint.Z k.2),
          ackAgree (GF := GF) γ S'.base S'.ents k.1 k.2))).2
      iintro %k %u %hk %Hk
      obtain ⟨Hk1, Hk2⟩ := Hk
      rw [Ht] at Hk1; rw [Hc] at Hk2
      have Hli := Hlacks.2 Hr k.2 (by rw [← Hk1]; rw [show W.acks !! k = some u from hk]; rfl)
      obtain ⟨Hte, Hle⟩ := Hre k.2 Hk2
      icases HL $$ %Hr with ⟨%fpL, #Hp, #Hpf⟩
      rw [Hk1]
      iapply ackAgree_intro γ S'.base S'.ents s.term k.2 id s.base s.log fpL
        (by rw [← Hle]; exact Hli) (plogTermAt_in_range _ _ _ ⟨by omega, Hli⟩) Hte $$ Hp Hpf
    · have Hacks' : acksOk (GF := GF) γ s W.acks = iprop([∗map] k ↦ _u ∈ W.acks, ackOk γ s k) := by
        unfold acksOk; split
        · rename_i h; exact absurd h Hr
        · rfl
      ihave #Hao : ([∗map] k ↦ _u ∈ W.acks, ackOk (GF := GF) γ s k) $$ []
      · rw [← Hacks']; iexact Hacks_ok
      iapply BigSepM.bigSepM_impl $$ Hao
      imodintro
      iintro %k %u %_ #Hok %Hk
      obtain ⟨Hk1, Hk2⟩ := Hk
      rw [Ht] at Hk1; rw [Hc] at Hk2
      unfold ackOk
      ihave #Ha := Hok $$ %(And.intro Hk1 Hk2)
      obtain ⟨Hte, Hle⟩ := Hre k.2 Hk2
      unfold ackAgree
      icases Ha with ⟨%Hi, %X, #HX, %Hag⟩
      isplitr; · ipureintro; rw [← Hle]; exact Hi
      iexists X
      iframe HX
      ipureintro; exact ⟨Hag.1, Hag.2.trans Hte⟩
  isplitr; · rw [Hc, Ht]; iexact Hcommit
  iframe Hinv Hai
  isplitr
  · rw [Hc, ← HF]; iunfold cprefix at Hcmt; iexact Hcmt
  isplitr
  · rw [Ht, ← HF]; iexact Hclink
  · iapply campSet_intro; right; rw [Ht]; exact Hset

omit [LagMode] in
/-- (2026-11-02, stage II (p)) `ConfI1` is monotone in the commit. -/
theorem ConfI1.mono {l : List EntryM} {c c' : Nat} (H : ConfI1 l c) (h : c ≤ c') : ConfI1 l c' :=
  fun k1 k2 e1 e2 hlt h1 h2 c1 c2 => Nat.lt_of_lt_of_le (H k1 k2 e1 e2 hlt h1 h2 c1 c2) h

variable [CrashGS GF] in
/-- (2026-11-02, stage II (p)) **The restarted log is `S`'s full log** (`DurFull`), re-based at a base
`b` within `S`'s log. (2026-11-29, #64: until then `durI1_rebase`, also I1 at the restart's commit,
from the durable half's at `S.wcommit`; a restart needs no I1 since the campaign guard of the
upstream stale-configuration fix.) -/
theorem durFull_rebase (γ : RaftNames) (id : w64) (S : RaftState) (Ed : DurMaps) (b : entryID) :
    uint.Z S.base.index' ≤ uint.Z b.index' → plogTermAt S.base S.ents b.index' = some b.term' →
    ⊢ durPers (GF := GF) γ id S Ed -∗
      □ ∀ fp, ⌜FullOk b fp⌝ -∗ logRecs γ base0 fp -∗ ⌜DurFull S (fp ++ S.entsFrom b)⌝ := by
  intro Hb1 Hbt
  iintro #Hd
  unfold durPers
  icases Hd with ⟨%kd, %fp0, %Hp, #HrS, -, #Hfp0, -⟩
  obtain ⟨-, -, -, -, HfullS, HwfS, -⟩ := Hp
  have HwfF : PlogWf base0 (fp0 ++ S.ents) := full_wf _ _ _ HfullS HwfS
  have Hbt' : plogTermAt base0 (fp0 ++ S.ents) b.index' = some b.term' := by
    rw [full_term_at _ _ _ _ HfullS Hb1]; exact Hbt
  generalize HF : fp0 ++ S.ents = F at HwfF Hbt'
  ihave #HrF : logRecs γ base0 F $$ []
  · rw [← HF]; iapply logRecs_full γ S.base fp0 S.ents HfullS $$ Hfp0 HrS
  have HbZ := uint_Z_nonneg b.index'
  obtain ⟨m, Hm⟩ : ∃ m : Nat, (m : Int) = uint.Z b.index' := ⟨_, Int.toNat_of_nonneg HbZ⟩
  have HfB : FullOk b (F.take m) := by
    have := FullOk_take F b.term' b.index' HwfF Hbt'
    rw [show (uint.Z b.index').toNat = m by omega] at this
    cases b; exact this
  have Hlen0 : (fp0.length : Int) = uint.Z S.base.index' := HfullS.1
  have Hdrop : F.drop m = S.entsFrom b := by
    unfold RaftState.entsFrom
    rw [← HF, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 1; omega
  iintro !> %fp %Hfp #Hr
  ihave #Ht := logRecs_take γ F m $$ HrF
  icases FullOk_unique γ b fp _ Hfp HfB $$ Hr Ht with %Hfe
  ipureintro
  rw [Hfe, ← Hdrop, List.take_append_drop]
  have hbn := uint_nat_eq S.base.index'
  have Hn0 : uint.nat S.base.index' = fp0.length := by omega
  refine ⟨?_, ?_⟩
  · rw [← HF, Hn0, List.drop_left]
  · rw [← HF, Hn0, List.take_left]
    exact HfullS

variable [CrashGS GF] in
/-! ### The campaign map's closure at the cut (2026-11-24, `notes/etcd-dist-d6.md`, option (a))

The cut closes the campaign map's key of the node's term when it has no record there (`Prom.close`):
the node campaigns only at `term + 1`, so no record of that term can come later. With it every
durable term has its key set (`durPers`), and a key at or below the durable term is final. -/

/-- The cut's pending list: the promises since the last cut, and the closing of the term's key if
it has no record. -/
def cutClose (V : DurMaps) (πc : List Prom) (t : w64) : List Prom :=
  match (virt V πc).camps !! t with
  | none => πc ++ [.close t]
  | some _ => πc

theorem cutClose_fresh (V : DurMaps) (πc : List Prom) (t : w64) :
    PromsFresh V πc → PromsFresh V (cutClose V πc t) := by
  intro H
  unfold cutClose
  cases h : (virt V πc).camps !! t with
  | none => dsimp only; exact PromsFresh_snoc _ _ _ H h
  | some _ => dsimp only; exact H

theorem cutClose_set (V : DurMaps) (πc : List Prom) (t : w64) :
    ((virt V (cutClose V πc t)).camps !! t).isSome := by
  unfold cutClose
  cases h : (virt V πc).camps !! t with
  | none =>
    dsimp only
    rw [virt_snoc]
    show ((<[t := campNone]> (virt V πc).camps) !! t).isSome
    rw [GMap.lookup_insert_eq]; rfl
  | some _ => dsimp only; rw [h]; rfl

theorem cutClose_le (V : DurMaps) (πc : List Prom) (t : w64) :
    DurLe (virt V πc) (virt V (cutClose V πc t)) := by
  unfold cutClose
  cases h : (virt V πc).camps !! t with
  | none => dsimp only; rw [virt_snoc]; exact DurLe_add _ _ h
  | some _ => dsimp only; exact DurLe_refl _

theorem cutClose_voted (V : DurMaps) (πc : List Prom) (t : w64) :
    (virt V (cutClose V πc t)).voted = (virt V πc).voted := by
  unfold cutClose
  cases (virt V πc).camps !! t with
  | none => dsimp only; rw [virt_snoc]; rfl
  | some _ => rfl

theorem cutClose_just (γ : RaftNames) (id : w64) (V : DurMaps) (πc : List Prom) (t : w64) :
    ⊢ promsJust (GF := GF) γ id V πc -∗ promsJust γ id V (cutClose V πc t) := by
  iintro #H
  unfold cutClose
  cases (virt V πc).camps !! t with
  | none =>
    dsimp only
    iapply promsJust_snoc $$ H []
    unfold promJust
    imodintro; iintro -
    simp only [promNeed]
    ipureintro; trivial
  | some _ => dsimp only; iexact H

variable [CrashGS GF] in
/-- Closing the key of the node's term, which has no record, keeps the log ghost state. -/
theorem ownLogGhost_close (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps) :
    W.camps !! s.term = none →
    ownLogGhost (GF := GF) γ id s kl W ⊢ ownLogGhost γ id s kl (W.add (.close s.term)) := by
  intro Hn
  unfold ownLogGhost
  iintro ⟨%γm, %terms, %fp, %γw, %wins, H⟩
  iNamed H
  iexists γm, terms, fp, γw, wins
  simp only [DurMaps.add]
  ihave #Hcown' := campOwn_close γ id W.camps s (fp ++ s.log) Hn $$ Hcown
  ihave #Hclink' := campLink_close γ id W.camps s.term (fp ++ s.log) $$ Hclink
  iframe Hterms Htlog Hwins Htfrags Hacks_ok Hrecs Hmatched Hcommit Hbase Hfrecs Hcown' Hclink'
    Hvlogs_ok Hhists Hwfrags Hkl Hinv Hcmt
  isplitr; · ipureintro; exact Htname
  isplitr; · ipureintro; exact Hterms_ok
  isplitr; · ipureintro; exact Hacks_term
  isplitr; · ipureintro; exact Hlog_ok
  isplitr; · ipureintro; exact Hfull
  isplitr
  · ipureintro
    intro T HT
    by_cases hT : s.term = T
    · rw [← hT]; exact Int.le_refl _
    · rw [GMap.lookup_insert_ne _ _ hT] at HT; exact Hcamps_ok T HT
  isplitr; · ipureintro; exact Hwname
  isplitr; · ipureintro; exact Hwins_ok
  isplitr; · ipureintro; exact Hevs
  isplitr; · ipureintro; exact Hlacks
  iexact Hboot

variable [CrashGS GF] in
theorem ownLogGhost_cutClose (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (V : DurMaps)
    (πc : List Prom) :
    ownLogGhost (GF := GF) γ id s kl (virt V πc) ⊢ ownLogGhost γ id s kl (virt V (cutClose V πc s.term)) := by
  unfold cutClose
  cases h : (virt V πc).camps !! s.term with
  | none => dsimp only; rw [virt_snoc]; exact ownLogGhost_close γ id s kl _ h
  | some _ => exact .rfl

variable [CrashGS GF] in
/-- **The cut** (at a `Ready`, `InvRawnodeReady`'s handout, beside `ownRaftGhost_drain`): the outbox
drained to `o'`, its messages `out` with their read credits and tickets, and the promises made since
the last cut queued in generation `g`'s free slot, as a batch entering `S'` -- the cut state's term,
vote and commit, its full log (`DurFull`, given the node's full prefix `fp`) -- with the node's
virtual maps `W`, behind whose fragments the drained messages' facts are. (2026-11-30, #66 tier 2,
T2 step 2b) With the `RawNode`'s view of the last cut state `D`: it agrees with the volatile half's,
both are set to `S'`, and the volatile divergence clause against `D` is handed out (for the lag cut,
`cutWitV_cut`). -/
theorem ownRaftGhost_cutQ (E : CoPset) (γ : RaftNames) (id : w64) (s : PState) {md : Bool}
    (x : CrashNames) (q : Qp) (g n : Nat) (S' : RaftState) (o' out : List Msg) (D : RaftState) :
    ↑(slotN γ id) ⊆ E → ↑(crashNs γ id) ⊆ E →
    (o' ++ out).Perm s.outbox →
    S'.term = s.term → S'.vote = s.vote → S'.commit = s.commit →
    -- (2026-11-01, stage II(d), approved stage-I repair) the cut state's base is at most the
    -- commit (the storage's snapshot is), and every message left in the outbox is self-addressed
    -- (synchronous mode: the `Ready` takes all of `r.msgs`; only self-addressed ones wait for
    -- `Advance`)
    uint.Z S'.base.index' ≤ uint.Z s.commit → (∀ m ∈ o', m.dst = id) →
    ⊢ (□ ∀ fp, ⌜FullOk s.base fp⌝ -∗ logRecs (GF := GF) γ base0 fp -∗ ⌜DurFull S' (fp ++ s.log)⌝) -∗
      notCrashed -∗ genView γ id x q g -∗ slotTail γ id g n -∗ ownRaftGhost γ id s md -∗
      cview γ id CrashNames.d (1 : Qp).half D ={E}=∗
      notCrashed ∗ genView γ id x q g ∗ cview γ id CrashNames.d (1 : Qp).half S' ∗
      cutWitV γ id D s.base s.log ∗ ⌜uint.Z D.term ≤ uint.Z s.term⌝ ∗
      ∃ W, ⌜(W.camps !! s.term).isSome⌝ ∗ pendBatchAt γ id g n S' W ∗ slotTail γ id g (n + 1) ∗
        ownRaftGhost γ id { s with outbox := o' } md ∗
        ([∗list] m ∈ out, □ (durFrags γ id W -∗ isMessage γ m)) ∗
        rdCred γ (rdCount s.outbox - rdCount o') ∗ msgsTks γ out := by
  intro HE HC Hp Ht Hv Hc Hbc Hself
  iintro #Hdf Hnc Hlive Hfree Hown Hdr
  iunfold ownRaftGhost at Hown
  icases Hown with ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  -- (2026-11-30, T2 step 2b) the last cut state's views agree, and move to `S'`
  iunfold durWit at Hdw
  icases Hdw with ⟨%D0, Hdv, #Hcw, %Hdle⟩
  imod dview_update E γ id D0 D S' HC $$ Hnc Hdv Hdr with ⟨Hnc, %HDD, Hdv, Hdr⟩
  subst HDD
  have Hsub : o'.Subperm s.outbox := (List.sublist_append_left o' out).subperm.trans Hp.subperm
  have Hsub2 : out.Subperm s.outbox := (List.sublist_append_right o' out).subperm.trans Hp.subperm
  -- the drained messages, behind the batch's fragments; the kept ones, self-addressed
  ihave #Houtw : ([∗list] m ∈ out, □ (durFrags γ id (virt V πc) -∗ isMessage (GF := GF) γ m)) $$ []
  · iapply BigSepL.bigSepL_forall_elim
    iintro %k %x %Hk
    obtain ⟨j, Hj⟩ := List.mem_iff_getElem?.mp (Hsub2.subset (List.mem_of_getElem? Hk))
    iapply outMsgOk_wand
    iapply BigSepL.bigSepL_lookup (Φ := fun _ m => outMsgOk (GF := GF) γ id s πc (virt V πc) m) Hj
      $$ Hout
  ihave #Ho' : ([∗list] m ∈ o', outMsgOk (GF := GF) γ id { s with outbox := o' } []
      (virt (virt V (cutClose V πc s.term)) []) m) $$ []
  · iapply BigSepL.bigSepL_forall_elim
    iintro %k %x %Hk
    have Hxd : x.dst = id := Hself x (List.mem_of_getElem? Hk)
    obtain ⟨j, Hj⟩ := List.mem_iff_getElem?.mp (Hsub.subset (List.mem_of_getElem? Hk))
    ihave #Hx := BigSepL.bigSepL_lookup (Φ := fun _ m => outMsgOk (GF := GF) γ id s πc (virt V πc) m) Hj
      $$ Hout
    iunfold outMsgOk at Hx
    unfold outMsgOk
    rw [virt_nil]
    -- (restart S7.3) a message with its facts outright keeps them; a waiting one keeps its wand
    icases Hx with (#H | ⟨#Hw, -, %Hns⟩)
    · ileft; iexact H
    · iright
      isplitr
      · imodintro
        iintro #Hf
        iapply Hw
        iapply durFrags_mono γ id _ _ (cutClose_le V πc s.term) $$ Hf
      ipureintro; exact ⟨fun h => absurd Hxd h, Hns⟩
  icases rdOwn_drain γ id s o' out Hp $$ Hrd with ⟨Hrd, Hcr, Htk⟩
  -- (2026-11-24, the campaign map's closure) the term's key closed if it has no record
  have Hfresh' := cutClose_fresh V πc s.term Hfresh
  have HLeC := cutClose_le V πc s.term
  have Hhist' : VoteHistOk (virt V (cutClose V πc s.term)).voted s := by
    rw [cutClose_voted]; exact Hhist
  ihave #Hpend' := cutClose_just γ id V πc s.term $$ Hpend
  ihave Hlg := ownLogGhost_cutClose γ id s kl V πc $$ Hlg
  -- the slot: the batch queued in the free generation (2026-11-21: the slot's half of the
  -- virtual maps and the whole generation in the crash invariant, read and set through the views)
  iunfold slotTail at Hfree
  icases Hfree with ⟨%γs2, %H2, Hfr⟩
  rw [Hsname] at H2; cases H2
  ihave #Hsi := Hslot
  iunfold slotInv at Hsi
  iinv Hsi with H Hclose
  iunfold slotBody at H
  icases H with ⟨%γs', %E0, %g0, %hd, %Q, %Mq, >%Hγs', >Hsh0, #>Hfr0, #>Hai, #>Hav, >Hv0, >Hg0, >Hq,
    >%Hok⟩
  rw [Hsname] at Hγs'; cases Hγs'
  imod crash_virt_set (E \ ↑(slotN γ id)) γ id x q g g0 γs V (virtL E0 Q)
      (virt V (cutClose V πc s.term)) Hsname
      (crashNs_diff_slot E γ id HC) $$ Hnc Hlive Hvirt Hv0 Hg0
    with ⟨Hnc, Hlive, Hvirt, Hv0, Hg0, %Heqs⟩
  obtain ⟨Hgg, HV⟩ := Heqs
  subst Hgg
  subst HV
  icombine Hq Hfr gives %HMq
  have HMq' : Mq !! (g, n) = some SlotEnt.free := HMq
  obtain ⟨Hok1, Hch⟩ := Hok
  obtain ⟨Hfr1, Hok'⟩ := Hok1.cut HMq'
    ((S', virt (virtL E0 Q) (cutClose (virtL E0 Q) πc s.term), virtL E0 Q) : RaftBatch)
  -- the batch's durable invariants (the acknowledgements' leaders: the virtual maps' from the
  -- slot, the pending ones' from their justifications)
  ihave #HaiW := acksInF_virt γ id (virt (virtL E0 Q) (cutClose (virtL E0 Q) πc s.term))
    (cutClose (virtL E0 Q) πc s.term) (virtL E0 Q) Hfresh' (DurLe_refl _) $$ Hpend' []
  · imodintro; iintro #Hf; iapply Hav
    iapply durFrags_mono γ id _ _ (DurLe_virt _ (cutClose (virtL E0 Q) πc s.term) Hfresh') $$ Hf
  icases cut_durPers γ id s kl (virt (virtL E0 Q) (cutClose (virtL E0 Q) πc s.term)) S' Ht Hv Hc Hbc
    Hhist' (cutClose_set (virtL E0 Q) πc s.term) $$ Hdf Hlead Hlg HaiW
    with ⟨Hlg, #Hdp⟩
  imod ghost_map_update (SlotEnt.queued ((S', virt (virtL E0 Q) (cutClose (virtL E0 Q) πc s.term),
      virtL E0 Q) : RaftBatch)) $$ Hq Hfr with ⟨Hq, Hpf⟩
  imod ghost_map_insert (g, n + 1) SlotEnt.free (by exact Hfr1) $$ Hq with ⟨Hq, Htl⟩
  imod Hclose $$ [Hsh0 Hv0 Hg0 Hq] with -
  · inext
    unfold slotBody
    iexists γs, E0, g, hd,
      Q ++ [((S', virt (virtL E0 Q) (cutClose (virtL E0 Q) πc s.term), virtL E0 Q) : RaftBatch)],
      ((Mq.insert (g, n) (SlotEnt.queued ((S', virt (virtL E0 Q) (cutClose (virtL E0 Q) πc s.term),
        virtL E0 Q) : RaftBatch))).insert (g, n + 1) SlotEnt.free)
    rw [virtL_snoc]
    iframe Hsh0 Hfr0 Hai HaiW Hv0 Hg0 Hq
    ipureintro
    exact ⟨Hsname, Hok', QChain_snoc _ _ _ Hch rfl
      (DurLe_virt _ (cutClose (virtL E0 Q) πc s.term) Hfresh')⟩
  ihave #Houtw' : ([∗list] m ∈ out, □ (durFrags (GF := GF) γ id
      (virt (virtL E0 Q) (cutClose (virtL E0 Q) πc s.term)) -∗ isMessage γ m)) $$ []
  · iapply BigSepL.bigSepL_forall_elim
    iintro %k %m %Hk
    ihave #Hm := BigSepL.bigSepL_lookup (Φ := fun _ m =>
      iprop(□ (durFrags (GF := GF) γ id (virt (virtL E0 Q) πc) -∗ isMessage γ m))) Hk $$ Houtw
    imodintro
    iintro #Hf
    iapply Hm
    iapply durFrags_mono γ id _ _ HLeC $$ Hf
  imodintro
  iframe Hnc
  isplitl [Hlive]; · iexact Hlive
  isplitl [Hdr]; · iexact Hdr
  isplitr; · iexact Hcw
  isplitr; · ipureintro; exact Hdle
  iexists virt (virtL E0 Q) (cutClose (virtL E0 Q) πc s.term)
  isplitr; · ipureintro; exact cutClose_set (virtL E0 Q) πc s.term
  iframe Hcr Htk Houtw'
  isplitl [Hpf]
  · unfold pendBatchAt
    iexists γs, virtL E0 Q
    iframe Hpf
    isplitr; · ipureintro; exact Hsname
    unfold batchOk
    iexists cutClose (virtL E0 Q) πc s.term
    iframe Hpend' Hdp
    ipureintro; exact ⟨rfl, Hfresh'⟩
  isplitl [Htl]
  · unfold slotTail; iexists γs; iframe Htl; ipureintro; exact Hsname
  -- (2026-11-30, T2 step 2a) the volatile divergence clause, reset against the cut state
  icases persistent_entails_right (wand_entails (ownLogGhost_cmt (GF := GF) γ id s kl _)) $$ Hlg
    with ⟨⟨%fpc, %Hfpc, #Hfrc, -⟩, Hlg⟩
  icases persistent_entails_right (wand_entails (ownLogGhost_wf (GF := GF) γ id s kl _)) $$ Hlg
    with ⟨%Hwfc, Hlg⟩
  ihave %HDc := Hdf $$ %fpc %Hfpc Hfrc
  iapply ownRaftGhost_intro γ id _ γs (virt (virtL E0 Q) (cutClose (virtL E0 Q) πc s.term)) [] kl
    Hsname Hidnz Hmode (PromsFresh_nil _)
    $$ Hslot Hvirt [] [] [] [] [] [Hlg] [] [] [] [Hlcm] [Hrd]
  · unfold promsJust; iapply (BigSepL.bigSepL_nil).2; iempintro
  · ipureintro; rw [virt_nil]; exact Hhist'
  · iexact Ho'
  · iexact Htally
  · rw [show leaderWit (GF := GF) γ id { s with outbox := o' } = leaderWit γ id s from rfl]
    iexact Hlead
  · rw [virt_nil]
    iapply ownLogGhost_mono γ id s _ kl _ (by rfl) (by rfl) (by rfl)
      (by intro h; exact ⟨h, rfl, rfl⟩) (by intro h; exact ⟨h, rfl⟩) (by exact fun h => h) (by rfl)
      (by exact fun h => h) $$ Hlg
  · ipureintro; exact Hlead_ok
  · ipureintro; exact Hfollower_votes
  · ipureintro; exact Hrole_ok
  · rw [show lcmOwn (GF := GF) γ id { s with outbox := o' } = lcmOwn γ id s from rfl]
    iexact Hlcm
  · iexact Hrd
  · iapply durWit_reset γ id { s with outbox := o' } S' fpc HDc Hfpc Hwfc
      (by rw [Ht]; exact Int.le_refl _) $$ Hdv

variable [CrashGS GF] in
/-- **The cut**, in a free generation (the synchronous client's): `ownRaftGhost_cutQ` with the
queue empty before and after it but for the batch. -/
theorem ownRaftGhost_cut (E : CoPset) (γ : RaftNames) (id : w64) (s : PState) {md : Bool}
    (x : CrashNames) (q : Qp) (g : Nat) (S' : RaftState) (o' out : List Msg) (D : RaftState) :
    ↑(slotN γ id) ⊆ E → ↑(crashNs γ id) ⊆ E →
    (o' ++ out).Perm s.outbox →
    S'.term = s.term → S'.vote = s.vote → S'.commit = s.commit →
    uint.Z S'.base.index' ≤ uint.Z s.commit → (∀ m ∈ o', m.dst = id) →
    ⊢ (□ ∀ fp, ⌜FullOk s.base fp⌝ -∗ logRecs (GF := GF) γ base0 fp -∗ ⌜DurFull S' (fp ++ s.log)⌝) -∗
      notCrashed -∗ genView γ id x q g -∗ slotFree γ id g -∗ ownRaftGhost γ id s md -∗
      cview γ id CrashNames.d (1 : Qp).half D ={E}=∗
      notCrashed ∗ genView γ id x q g ∗ cview γ id CrashNames.d (1 : Qp).half S' ∗
      cutWitV γ id D s.base s.log ∗ ⌜uint.Z D.term ≤ uint.Z s.term⌝ ∗
      ∃ W, ⌜(W.camps !! s.term).isSome⌝ ∗ pendBatch γ id g S' W ∗
        ownRaftGhost γ id { s with outbox := o' } md ∗
        ([∗list] m ∈ out, □ (durFrags γ id W -∗ isMessage γ m)) ∗
        rdCred γ (rdCount s.outbox - rdCount o') ∗ msgsTks γ out := by
  intro HE HC Hp Ht Hv Hc Hbc Hself
  iintro #Hdf Hnc Hlive Hfree Hown Hdr
  unfold slotFree
  icases Hfree with ⟨%n, Htl, #Hhd⟩
  imod ownRaftGhost_cutQ E γ id s x q g n S' o' out D HE HC Hp Ht Hv Hc Hbc Hself
    $$ Hdf Hnc Hlive Htl Hown Hdr
    with ⟨Hnc, Hlive, Hdr, #Hcw, %Hdle, %W, %Hkey, Hpb, Htl, Hown, Hout, Hcr, Htk⟩
  imodintro
  iframe Hnc Hlive Hdr Hcw
  isplitr; · ipureintro; exact Hdle
  iexists W
  isplitr; · ipureintro; exact Hkey
  iframe Hown Hout Hcr Htk
  unfold pendBatch
  iexists n
  iframe Hpb Hhd Htl

/-! ### Entering a batch: minting its promises (stage II helpers) -/

/-- Every acknowledgement in the event history is in the acknowledgement map, and every vote in
the vote map (`EvsOk`'s last two parts). -/
def AcksEvs (X : DurMaps) : Prop :=
  (∀ t i, Aev.ack t i ∈ X.evs → (X.acks !! (t, i)).isSome) ∧
  (∀ T d F, Aev.vote T d F ∈ X.evs → (X.voted !! T).isSome)

theorem AcksEvs_add (X : DurMaps) (p : Prom) : AcksEvs X → AcksEvs (X.add p) := by
  intro ⟨H, Hv⟩
  constructor
  · intro t i Hm
    cases p with
    | vote T c d Fv =>
      simp only [DurMaps.add, List.mem_append, List.mem_singleton] at Hm ⊢
      rcases Hm with Hm | Hm
      · exact H t i Hm
      · cases Hm
    | ack T i' =>
      simp only [DurMaps.add, List.mem_append, List.mem_singleton] at Hm ⊢
      by_cases Hk : (T, i') = (t, i)
      · rw [Hk, GMap.lookup_insert]; rfl
      · rw [GMap.lookup_insert_ne _ _ Hk]
        rcases Hm with Hm | Hm
        · exact H t i Hm
        · cases Hm; exact absurd rfl Hk
    | camp T F k => exact H t i Hm
    | close T => exact H t i Hm
  · intro T' d' F' Hm
    cases p with
    | vote T c d Fv =>
      simp only [DurMaps.add, List.mem_append, List.mem_singleton] at Hm ⊢
      by_cases Hk : T = T'
      · rw [Hk, GMap.lookup_insert]; rfl
      · rw [GMap.lookup_insert_ne _ _ Hk]
        rcases Hm with Hm | Hm
        · exact Hv T' d' F' Hm
        · cases Hm; exact absurd rfl Hk
    | ack T i' =>
      simp only [DurMaps.add, List.mem_append, List.mem_singleton] at Hm ⊢
      rcases Hm with Hm | Hm
      · exact Hv T' d' F' Hm
      · cases Hm
    | camp T F k => exact Hv T' d' F' Hm
    | close T => exact Hv T' d' F' Hm

/-- (2026-11-30, #66/#67 S0) The acknowledgements of the maps under a pending list without any
(`durPersR`'s): `AcksEvs` of the virtual maps gives it of the maps. -/
theorem AcksEvs_of_virt (X : DurMaps) (π : List Prom) :
    (∀ p ∈ π, p.isAck = false) → AcksEvs (virt X π) →
    (∀ T d F, Aev.vote T d F ∈ X.evs → (X.voted !! T).isSome) → AcksEvs X := by
  intro Hna H Hvv
  refine ⟨fun t i Hi => ?_, Hvv⟩
  have Hv := H.1 t i ((virt_evs_prefix X π).subset Hi)
  rwa [virt_acks_noAck X π Hna] at Hv

theorem EvSorted_prefix (L1 L2 : List Aev) : L1 <+: L2 → EvSorted L2 → EvSorted L1 := by
  intro Hp H p1 p2 e1 e2 Hlt H1 H2
  obtain ⟨t, rfl⟩ := Hp
  have h1 := (List.getElem?_eq_some_iff.mp H1).1
  have h2 := (List.getElem?_eq_some_iff.mp H2).1
  exact H p1 p2 e1 e2 Hlt (by rw [List.getElem?_append_left h1]; exact H1)
    (by rw [List.getElem?_append_left h2]; exact H2)

private theorem auth_halves_q {K V : Type} [DecidableEq K] [Pos.Countable K] [Pos.Countable V]
    (γm : GName) (q : Qp) (m : GMap K V) :
    (ghostMapAuth (GF := GF) γm q m : IProp GF) ⊣⊢ ghostMapAuth γm q.half m ∗ ghostMapAuth γm q.half m := by
  conv => lhs; rw [← Qp.half_add_half q]
  exact (ghostMapAuth_fractional γm m).fractional _ _

private theorem evs_halves (γe : GName) (l : List Aev) :
    (monoListAuthOwn (GF := GF) γe 1 l : IProp GF) ⊣⊢
      monoListAuthOwn γe (1 : Qp).half l ∗ monoListAuthOwn γe (1 : Qp).half l := by
  conv => lhs; rw [← Qp.half_add_half 1]
  exact (monoListAuthOwn_fractional γe l).fractional _ _

/-- Two halves of the promise authorities make the whole (the vote map's half). -/
theorem durShares_combine (γ : RaftNames) (id : w64) (X : DurMaps) :
    durShares (GF := GF) γ id (1 : Qp).half X ∗ durShares γ id (1 : Qp).half X ⊣⊢
      durShares γ id 1 X := by
  unfold durShares
  constructor
  · iintro ⟨⟨%γv, %γa, %γc, %γl, %γe, %Hn, Hv, Ha, Hc, Hl, He⟩,
      ⟨%γv', %γa', %γc', %γl', %γe', %Hn', Hv', Ha', Hc', Hl', He'⟩⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := Hn
    obtain ⟨h1', h2', h3', h4', h5'⟩ := Hn'
    rw [h1] at h1'; rw [h2] at h2'; rw [h3] at h3'; rw [h4] at h4'; rw [h5] at h5'
    cases h1'; cases h2'; cases h3'; cases h4'; cases h5'
    iexists γv, γa, γc, γl, γe
    isplitr; · ipureintro; exact ⟨h1, h2, h3, h4, h5⟩
    isplitl [Hv Hv']
    · iapply (auth_halves_q γv (1 : Qp).half X.voted).2; iframe Hv Hv'
    isplitl [Ha Ha']
    · iapply (ghostMapAuth_halves (GF := GF) γa X.acks).2; iframe Ha Ha'
    isplitl [Hc Hc']
    · iapply (ghostMapAuth_halves (GF := GF) γc X.camps).2; iframe Hc Hc'
    isplitl [Hl Hl']
    · iapply (ghostMapAuth_halves (GF := GF) γl X.vlogs).2; iframe Hl Hl'
    · iapply (evs_halves γe X.evs).2; iframe He He'
  · iintro ⟨%γv, %γa, %γc, %γl, %γe, %Hn, Hv, Ha, Hc, Hl, He⟩
    icases (auth_halves_q γv (1 : Qp).half X.voted).1 $$ Hv with ⟨Hv, Hv'⟩
    icases (ghostMapAuth_halves (GF := GF) γa X.acks).1 $$ Ha with ⟨Ha, Ha'⟩
    icases (ghostMapAuth_halves (GF := GF) γc X.camps).1 $$ Hc with ⟨Hc, Hc'⟩
    icases (ghostMapAuth_halves (GF := GF) γl X.vlogs).1 $$ Hl with ⟨Hl, Hl'⟩
    icases (evs_halves γe X.evs).1 $$ He with ⟨He, He'⟩
    isplitl [Hv Ha Hc Hl He]
    · iexists γv, γa, γc, γl, γe; iframe Hv Ha Hc Hl He; ipureintro; exact Hn
    · iexists γv, γa, γc, γl, γe; iframe Hv' Ha' Hc' Hl' He'; ipureintro; exact Hn

/-- Entering one promise: minted in the authorities from its justification, with its fragments
(a vote through the vote table, with its vote-time log and its event first). -/
theorem mint_one (Em : CoPset) (γ : RaftNames) (id : w64) (X : DurMaps) (p : Prom) :
    ↑(raftLogN γ) ⊆ Em → PromFresh X p → AcksEvs X → EvSorted (X.add p).evs →
    ⊢ raftCommitInv (GF := GF) γ -∗ durShares γ id 1 X -∗ durFrags γ id X -∗ promJust γ id X p
      ={Em}=∗ durShares γ id 1 (X.add p) ∗ durFrags γ id (X.add p) := by
  intro HlE Hfresh Hae Hsort
  iintro #Hci Hsh #Hfr #Hj
  iunfold promJust at Hj
  ihave #Hneed := Hj $$ []
  · iapply durFrags_campFrags $$ Hfr
  unfold durShares
  icases Hsh with ⟨%γv, %γa, %γc, %γl, %γe, %Hn, Hv, Ha, Hc, Hl, He⟩
  obtain ⟨Hγv, Hγa, Hγc, Hγl, Hγe⟩ := Hn
  iunfold durFrags at Hfr
  icases Hfr with ⟨#Hfv, #Hfa, #Hfc, #Hfl, %γe', %Hγe', #Hlb⟩
  rw [Hγe] at Hγe'; cases Hγe'
  cases p with
  | camp T F k =>
    simp only [PromFresh] at Hfresh
    iunfold promNeed at Hneed
    icases Hneed with ⟨%Hck, #Hcm⟩
    imod ghost_map_insert_persist T ((F, k) : List EntryM × w64) Hfresh $$ Hc with ⟨Hc, #Hf⟩
    imodintro
    simp only [DurMaps.add]
    isplitl [Hv Ha Hc Hl He]
    · iexists γv, γa, γc, γl, γe
      iframe Hv Ha Hc Hl He
      ipureintro; exact ⟨Hγv, Hγa, Hγc, Hγl, Hγe⟩
    unfold durFrags
    iframe Hfv Hfa Hfl
    isplitr
    · iapply (BigSepM.bigSepM_insert (Φ := fun t (x : List EntryM × w64) =>
        campFrag (GF := GF) γ id t x) Hfresh).2
      iframe Hfc
      unfold campFrag
      ileft
      unfold isCampK
      iexists γc
      iframe Hf Hcm
      ipureintro; exact ⟨Hγc, Hck⟩
    iexists γe; iframe Hlb; ipureintro; exact Hγe
  | close T =>
    simp only [PromFresh] at Hfresh
    imod ghost_map_insert_persist T campNone Hfresh $$ Hc with ⟨Hc, #Hf⟩
    imodintro
    simp only [DurMaps.add]
    isplitl [Hv Ha Hc Hl He]
    · iexists γv, γa, γc, γl, γe
      iframe Hv Ha Hc Hl He
      ipureintro; exact ⟨Hγv, Hγa, Hγc, Hγl, Hγe⟩
    unfold durFrags
    iframe Hfv Hfa Hfl
    isplitr
    · iapply (BigSepM.bigSepM_insert (Φ := fun t (x : List EntryM × w64) =>
        campFrag (GF := GF) γ id t x) Hfresh).2
      iframe Hfc
      unfold campFrag
      iright
      isplitr; · ipureintro; rfl
      unfold isCampNone
      iexists γc
      iframe Hf
      ipureintro; exact Hγc
    iexists γe; iframe Hlb; ipureintro; exact Hγe
  | ack T i =>
    imod monoListAuthOwn_update_app [Aev.ack T i] $$ He with ⟨He, #Hlbn⟩
    have Hsort' : EvSorted (X.evs ++ [Aev.ack T i]) := Hsort
    ihave #Hackn : ackEv (GF := GF) γ id T i $$ []
    · unfold ackEv
      iexists γe, (X.evs ++ [Aev.ack T i])
      iframe Hlbn
      isplitr; · ipureintro; exact ⟨Hγe, by simp, Hsort'⟩
      iintro %T' %d' %F' %Hm
      have Hm' : Aev.vote T' d' F' ∈ X.evs := by
        rcases List.mem_append.mp Hm with Hm | Hm
        · exact Hm
        · simp at Hm
      obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (Hae.2 T' d' F' Hm')
      iexists c'
      iapply (BigSepM.bigSepM_lookup (Φ := fun (t : w64) (c : w64) => isVote (GF := GF) γ id t c)
        hc') $$ Hfv
    cases hk : X.acks !! (T, i) with
    | none =>
      imod ghost_map_insert_persist (T, i) () hk $$ Ha with ⟨Ha, #Hf⟩
      imodintro
      simp only [DurMaps.add]
      isplitl [Hv Ha Hc Hl He]
      · iexists γv, γa, γc, γl, γe
        iframe Hv Ha Hc Hl He
        ipureintro; exact ⟨Hγv, Hγa, Hγc, Hγl, Hγe⟩
      unfold durFrags
      iframe Hfv Hfc Hfl
      isplitr
      · iapply (BigSepM.bigSepM_insert (Φ := fun (k : w64 × w64) (_ : Unit) =>
          iprop(isAcked (GF := GF) γ id k.1 k.2 ∗ ackFrag γ id k.1 k.2)) hk).2
        iframe Hfa
        isplitl
        · unfold isAcked
          iright
          iframe Hackn
          iexists γa; iframe Hf; ipureintro; exact Hγa
        · unfold ackFrag
          iexists γa; iframe Hf; ipureintro; exact Hγa
      iexists γe; iframe Hlbn; ipureintro; exact Hγe
    | some u =>
      have Hid : Std.insert X.acks (T, i) () = X.acks := by
        cases u; exact GMap.insert_id _ _ _ hk
      imodintro
      simp only [DurMaps.add]
      rw [show (<[(T, i) := ()]> X.acks : GMap (w64 × w64) Unit) = X.acks from Hid]
      isplitl [Hv Ha Hc Hl He]
      · iexists γv, γa, γc, γl, γe
        iframe Hv Ha Hc Hl He
        ipureintro; exact ⟨Hγv, Hγa, Hγc, Hγl, Hγe⟩
      unfold durFrags
      iframe Hfv Hfa Hfc Hfl
      iexists γe; iframe Hlbn; ipureintro; exact Hγe
  | vote T c d Fv =>
    simp only [PromFresh] at Hfresh
    have Hsort' : EvSorted (X.evs ++ [Aev.vote T d Fv]) := Hsort
    iunfold promNeed at Hneed
    icases Hneed with ⟨%Fc, #Hcamp, #Hrec, %Hwfu, #Hd, #Hdyn, #Hhs⟩
    imod ghost_map_insert_persist (vlogKey X.vlogs) (((T, d), Fv) : (w64 × Bool) × List EntryM)
      (vlogKey_fresh X.vlogs) $$ Hl with ⟨Hl, #Hvlf⟩
    imod monoListAuthOwn_update_app [Aev.vote T d Fv] $$ He with ⟨He, #Hlbn⟩
    ihave #Hvlog : isVlog (GF := GF) γ id (vlogKey X.vlogs) T d Fv $$ []
    · unfold isVlog; iexists γl; iframe Hvlf; ipureintro; exact Hγl
    ihave #Hvev : voteEv (GF := GF) γ id T d Fv $$ []
    · unfold voteEv
      iexists γe, X.evs
      iframe Hlbn
      isplitr; · ipureintro; exact Hγe
      isplitr; · ipureintro; exact Hsort'
      iintro %t %i %Hti
      obtain ⟨Hm, Hlt⟩ := Hti
      obtain ⟨u, hu⟩ : ∃ u, X.acks !! (t, i) = some u := by
        have := Hae.1 t i Hm
        cases h : X.acks !! (t, i) with
        | none => rw [h] at this; cases this
        | some u => exact ⟨u, rfl⟩
      ihave Hh := BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
        iprop(∀ (_ : uint.Z k.1 < uint.Z T), hist (GF := GF) γ Fv k.1 k.2 (vbnd T d))) hu $$ Hhs
      iapply Hh $$ %Hlt
    ihave #Hvj : voteJust (GF := GF) γ id T c $$ []
    · unfold voteJust
      iexists (vlogKey X.vlogs), d, Fv, Fc
      iframe Hvlog Hcamp Hrec Hvev Hdyn
      isplitr; · ipureintro; exact Hwfu
      cases d with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      | true =>
        simp only [↓reduceIte]
        icases Hd with (%Hf | #Hw)
        · cases Hf
        · iexact Hw
    -- the vote, into the vote table
    ihave #Hli := raftCommitInv_log γ $$ Hci
    unfold raftLogInv
    have HlE' := HlE
    iinv Hli with H Hclose
    iunfold raftLogInvBody at H
    icases H with ⟨%l, >Hauth, >Hjust, >Htbl, >Hwt, >Hrest⟩
    imod votesTbl_insert γ id γv X.voted T c Hγv Hfresh $$ Hvj Htbl Hv with ⟨Htbl, Hv, #Hvf⟩
    imod Hclose $$ [Hauth Hjust Htbl Hwt Hrest] with -
    · inext; unfold raftLogInvBody; iexists l; iframe Hauth Hjust Htbl Hwt Hrest
    imodintro
    simp only [DurMaps.add]
    isplitl [Hv Ha Hc Hl He]
    · iexists γv, γa, γc, γl, γe
      iframe Hv Ha Hc Hl He
      ipureintro; exact ⟨Hγv, Hγa, Hγc, Hγl, Hγe⟩
    unfold durFrags
    iframe Hfa Hfc
    isplitr
    · iapply (BigSepM.bigSepM_insert (Φ := fun (t : w64) (c : w64) => isVote (GF := GF) γ id t c)
        Hfresh).2
      iframe Hfv
      unfold isVote; iexists γv; iframe Hvf; ipureintro; exact Hγv
    isplitr
    · iapply (BigSepM.bigSepM_insert (Φ := fun (n : Nat) (x : (w64 × Bool) × List EntryM) =>
        isVlog (GF := GF) γ id n x.1.1 x.1.2 x.2) (vlogKey_fresh X.vlogs)).2
      iframe Hfl Hvlog
    iexists γe; iframe Hlbn; ipureintro; exact Hγe

variable [CrashGS GF] in
/-- Entering a pending list, in order. -/
theorem mint_list (Em : CoPset) (γ : RaftNames) (id : w64) :
    ∀ (π : List Prom) (X : DurMaps),
    ↑(raftLogN γ) ⊆ Em → PromsFresh X π → AcksEvs X → EvSorted (virt X π).evs →
    ⊢ raftCommitInv (GF := GF) γ -∗ durShares γ id 1 X -∗ durFrags γ id X -∗ promsJust γ id X π
      ={Em}=∗ durShares γ id 1 (virt X π) ∗ durFrags γ id (virt X π)
  | [], X, _, _, _, _ => by
    iintro #_ Hsh #Hfr #_
    imodintro
    rw [virt_nil]
    iframe Hsh Hfr
  | p :: π, X, HlE, Hfr, Hae, Hsort => by
    rw [PromsFresh_cons] at Hfr
    obtain ⟨Hf1, Hf2⟩ := Hfr
    rw [virt_cons] at Hsort ⊢
    have Hs1 : EvSorted (X.add p).evs :=
      EvSorted_prefix _ _ (DurLe_virt (X.add p) π Hf2).2.2.2.2 Hsort
    iintro #Hci Hsh #Hfrg #Hj
    icases (promsJust_cons γ id X p π).1 $$ Hj with ⟨#Hj1, #Hj2⟩
    imod mint_one Em γ id X p HlE Hf1 Hae Hs1 $$ Hci Hsh Hfrg Hj1 with ⟨Hsh, #Hfrg'⟩
    iapply mint_list Em γ id π (X.add p) HlE Hf2 (AcksEvs_add X p Hae) Hsort
      $$ Hci Hsh Hfrg' Hj2

variable [CrashGS GF] in
/-- **Entering a batch**, the core (2026-11-22): `raft_enter`'s proof, with the generation checked
against the slot's by `Hag`, from a resource `R`. In `raft_enter`, `R` is the live generation's view
with the crash token; in `raft_crash_enter`, the slot's generation itself, out of the arm's crash
invariant. -/
theorem raft_enter_core (E : CoPset) (γ : RaftNames) (id : w64) (S : RaftState) (g n : Nat)
    (S' : RaftState) (W : DurMaps) (R : IProp GF)
    (HsE : (↑(slotN γ id) : CoPset) ⊆ E) (HlE : (↑(raftLogN γ) : CoPset) ⊆ E \ ↑(slotN γ id))
    (Hag : ∀ (γs : SlotNames) (g0 : Nat), γ.reSlot !! id = some γs →
      ⊢ R -∗ ghostVar γs.2.2 (1 : Qp).half g0 ={E \ ↑(slotN γ id)}=∗
        R ∗ ghostVar γs.2.2 (1 : Qp).half g0 ∗ ⌜g = g0⌝) :
    ⊢ R -∗ ownDurGhost (GF := GF) γ id S -∗ pendBatchAt γ id g n S' W -∗ slotHeadW γ id g n ={E}=∗
      R ∗ ownDurGhost γ id S' ∗ slotHeadW γ id g (n + 1) ∗ durFrags γ id W := by
  iintro HR Hdur Hpend #Hhd
  unfold ownDurGhost
  icases Hdur with ⟨%E1, Hsh1, #Hdp, #Hsinv⟩
  iunfold pendBatchAt at Hpend
  icases Hpend with ⟨%γs, %Ep, %Hγs, Hpf, #Hbo⟩
  ihave #Hsi := Hsinv
  iunfold slotInv at Hsi
  iinv Hsi with H Hclose
  iunfold slotBody at H
  icases H with ⟨%γs', %E0, %g0, %hd, %Q, %Mq, >%Hγs', >Hsh0, #>Hfr0, #>Hai0, #>Hav, >Hv0, >Hg0, >Hq,
    >%Hok⟩
  rw [Hγs] at Hγs'; cases Hγs'
  imod Hag γs g0 Hγs $$ HR Hg0 with ⟨HR, Hg0, %Hgg⟩
  subst Hgg
  icombine Hq Hpf gives %HMq
  have HMq' : Mq !! (g, n) = some (SlotEnt.queued ((S', W, Ep) : RaftBatch)) := HMq
  icases slotHeadW_lookup γ id γs g n Mq Hγs $$ Hq Hhd with ⟨Hq, %Hh⟩
  obtain ⟨Hok1, Hch⟩ := Hok
  obtain ⟨Hnh, Q', HQ⟩ := Hok1.queued_head HMq' Hh
  subst HQ
  rw [← Hnh] at Hok1
  have Hch' : Ep = E0 ∧ DurLe E0 W ∧ QChain W Q' := Hch
  obtain ⟨HEp, -, HchQ⟩ := Hch'
  subst Ep
  iunfold batchOk at Hbo
  icases Hbo with ⟨%π, %Hπ, #Hj, #Hdp'⟩
  obtain ⟨HW, Hfresh⟩ := Hπ
  simp only at HW Hfresh
  icases durShares_agree γ id _ _ E0 E1 $$ Hsh0 Hsh1 with ⟨Hsh0, Hsh1, %HE1⟩
  subst HE1
  ihave #Hdp0 := Hdp
  iunfold durPers at Hdp0
  icases Hdp0 with ⟨%kd, %fp0, %Hp0, -, -, -, -, -, -, -, -, -, #Hci, -⟩
  have Hae : AcksEvs E0 := Hp0.2.2.2.1.2.2
  ihave #Hdp'' := Hdp'
  iunfold durPers at Hdp''
  icases Hdp'' with ⟨%kd', %fp', %Hp', -, -, -, -, -, -, -, -, -, -, #HaiW, -⟩
  have Hsort : EvSorted (virt E0 π).evs := by rw [← HW]; exact Hp'.2.2.2.1.1
  icases (durShares_combine γ id E0).1 $$ [Hsh0 Hsh1] with Hsh
  · iframe Hsh0 Hsh1
  imod mint_list (E \ ↑(slotN γ id)) γ id π E0 HlE Hfresh Hae Hsort $$ Hci Hsh Hfr0 Hj
    with ⟨Hsh, #HfrW⟩
  rw [← HW]
  ihave #HaiW' := HaiW $$ HfrW
  icases (durShares_combine γ id W).2 $$ Hsh with ⟨Hsh0, Hsh1⟩
  imod ghost_map_update SlotEnt.entered $$ Hq Hpf with ⟨Hq, Hent⟩
  imod ghostMapElem_persist $$ Hent with #Hent
  rw [show virtL E0 (((S', W, E0) : RaftBatch) :: Q') = virtL W Q' from rfl]
  imod Hclose $$ [Hsh0 Hv0 Hg0 Hq] with -
  · inext
    unfold slotBody
    iexists γs, W, g, n + 1, Q', Mq.insert (g, n) SlotEnt.entered
    iframe Hsh0 HfrW HaiW' Hav Hv0 Hg0 Hq
    ipureintro
    exact ⟨Hγs, Hok1.enter, HchQ⟩
  imodintro
  iframe HR
  isplitl [Hsh1]
  · iexists W; iframe Hsh1 Hdp' Hsinv
  isplitr
  · unfold slotHeadW; iright; iexists γs; rw [Nat.add_sub_cancel]; iframe Hent; ipureintro; exact Hγs
  iexact HfrW

variable [CrashGS GF] in
/-- **Entering the queue's head** (the client's *enter*, under the node's generation; 2026-11-27, B2:
the batches of a generation enter in order, `slotHeadW`): its promises minted
in order in the authorities (`vote_insert`, `ghost_map_insert_persist` of the acknowledgements,
campaign records and vote-time logs, the event history's appends), from their justifications; the
durable half moved to the batch's state; the batch's fragments out, which discharge its drained
messages' wands; the receipt that it is entered. -/
theorem raft_enterQ (E : CoPset) (γ : RaftNames) (id : w64) (S : RaftState) (x : CrashNames) (q : Qp)
    (g n : Nat) (S' : RaftState) (W : DurMaps) :
    ↑(raftN γ) ⊆ E →
    ⊢ notCrashed -∗ ownDurGhost (GF := GF) γ id S -∗ genView γ id x q g -∗ pendBatchAt γ id g n S' W -∗
      slotHeadW γ id g n ={E}=∗
      notCrashed ∗ ownDurGhost γ id S' ∗ genView γ id x q g ∗ slotHeadW γ id g (n + 1) ∗
        durFrags γ id W := by
  intro HE
  have HsE : (↑(slotN γ id) : CoPset) ⊆ E := fun p hp => HE p (slotN_raftN γ id p hp)
  have HC : (↑(crashNs γ id) : CoPset) ⊆ E := fun p hp => HE p (crashNs_raftN γ id p hp)
  have HlE : (↑(raftLogN γ) : CoPset) ⊆ E \ ↑(slotN γ id) := by
    intro p hp
    rw [Iris.Std.LawfulSet.mem_diff]
    refine ⟨raftLogN_of HE p hp, fun h => ?_⟩
    have h1 := nclose_subseteq (raftN γ .@ "slot") id p h
    exact ndot_ne_disjoint (raftN γ) (show "log" ≠ "slot" by decide) p ⟨hp, h1⟩
  iintro Hnc Hdur Hlive Hpend #Hhd
  imod raft_enter_core E γ id S g n S' W iprop(notCrashed ∗ genView γ id x q g) HsE HlE
      (fun γs g0 Hγs => by
        iintro ⟨Hnc, Hlive⟩ Hg0
        imod genView_slot_agree (E \ ↑(slotN γ id)) γ id x q g g0 γs Hγs
          (crashNs_diff_slot E γ id HC) $$ Hnc Hlive Hg0 with ⟨Hnc, Hlive, Hg0, %Hgg⟩
        imodintro
        iframe Hnc Hlive Hg0
        ipureintro; exact Hgg)
    $$ [Hnc Hlive] Hdur Hpend Hhd with ⟨⟨Hnc, Hlive⟩, Hdur, #Hhd', #Hfr⟩
  · iframe Hnc Hlive
  imodintro
  iframe Hnc Hdur Hlive Hhd' Hfr

variable [CrashGS GF] in
/-- **Entering a batch** (the synchronous client's *enter*): `raft_enterQ` on the generation's one
batch; the generation's queue free again. -/
theorem raft_enter (E : CoPset) (γ : RaftNames) (id : w64) (S : RaftState) (x : CrashNames) (q : Qp)
    (g : Nat) (S' : RaftState) (W : DurMaps) :
    ↑(raftN γ) ⊆ E →
    ⊢ notCrashed -∗ ownDurGhost (GF := GF) γ id S -∗ genView γ id x q g -∗ pendBatch γ id g S' W ={E}=∗
      notCrashed ∗ ownDurGhost γ id S' ∗ genView γ id x q g ∗ slotFree γ id g ∗ durFrags γ id W := by
  intro HE
  iintro Hnc Hdur Hlive Hpend
  unfold pendBatch
  icases Hpend with ⟨%n, Hpa, #Hhd, Htl⟩
  imod raft_enterQ E γ id S x q g n S' W HE $$ Hnc Hdur Hlive Hpa Hhd
    with ⟨Hnc, Hdur, Hlive, #Hhd', #Hfr⟩
  imodintro
  iframe Hnc Hdur Hlive Hfr
  unfold slotFree
  iexists n + 1
  iframe Htl Hhd'

/-- (2026-11-24, the campaign map's closure) **The entered maps' fragments**, from the durable half's
share of the authorities and the slot, which holds them. -/
theorem durShares_frags (E : CoPset) (γ : RaftNames) (id : w64) (E1 : DurMaps) :
    ↑(slotN γ id) ⊆ E →
    ⊢ durShares (GF := GF) γ id (1 : Qp).half E1 -∗ slotInv γ id ={E}=∗
      durShares γ id (1 : Qp).half E1 ∗ durFrags γ id E1 := by
  intro HsE
  iintro Hsh1 #Hsinv
  ihave #Hsi := Hsinv
  iunfold slotInv at Hsi
  iinv Hsi with H Hclose
  iunfold slotBody at H
  icases H with ⟨%γs', %E0, %g0, %hd, %Q, %Mq, >%Hγs', >Hsh0, #>Hfr0, #>Hai0, #>Hav, >Hv0, >Hg0,
    >Hq, >%Hok⟩
  icases durShares_agree γ id _ _ E0 E1 $$ Hsh0 Hsh1 with ⟨Hsh0, Hsh1, %HE1⟩
  subst HE1
  imod Hclose $$ [Hsh0 Hv0 Hg0 Hq] with -
  · inext
    unfold slotBody
    iexists γs', E0, g0, hd, Q, Mq
    iframe Hsh0 Hfr0 Hai0 Hav Hv0 Hg0 Hq
    ipureintro; exact ⟨Hγs', Hok⟩
  imodintro
  iframe Hsh1 Hfr0

/-- (stage II helper) **`durPers` re-based** at a base `b` within `S`'s log and a lower commit `c`:
the same full log, cut at `b` (`fp ++ S.entsFrom b`), with `S.commit`'s certificate lowered to `c`
(R4's first half), and the rest of the durable invariants unchanged. -/
theorem durPers_rebase (γ : RaftNames) (id : w64) (S : RaftState) (Ed : DurMaps)
    (b : entryID) (c : w64) :
    uint.Z S.base.index' ≤ uint.Z b.index' → uint.Z b.index' ≤ uint.Z c →
    uint.Z c ≤ uint.Z S.commit →
    plogTermAt S.base S.ents b.index' = some b.term' →
    ⊢ durPers (GF := GF) γ id S Ed -∗
      ∃ (kd : Option w64) (fp : List EntryM),
        ⌜VoteHistOkD Ed.voted S ∧
          (∀ k, (Ed.acks !! k).isSome → uint.Z k.1 ≤ uint.Z S.term) ∧
          (∀ T, (Ed.camps !! T).isSome → uint.Z T ≤ uint.Z S.term) ∧
          EvsOk S.term Ed ∧
          FullOk b fp ∧ PlogWf b (S.entsFrom b) ∧
          (∀ (j x : w64), plogTermAt base0 (fp ++ S.entsFrom b) j = some x →
            uint.Z x ≤ uint.Z S.term) ∧
          uint.Z c ≤ plogLastIndexZ b (S.entsFrom b)⌝ ∗
        logRecs γ b (S.entsFrom b) ∗ baseOk γ b ∗ logRecs γ base0 fp ∗
        ([∗map] x ∈ Ed.vlogs, ⌜uint.Z x.1.1 ≤ uint.Z S.term⌝ ∗
          [∗map] k ↦ _u ∈ Ed.acks, ∀ (_ : uint.Z k.1 < uint.Z x.1.1),
            hist γ x.2 k.1 k.2 (vbnd x.1.1 x.1.2)) ∗
        ([∗map] k ↦ _u ∈ Ed.acks, hist γ (fp ++ S.entsFrom b) k.1 k.2 (bndD S kd)) ∗
        klOkD γ id S kd ∗
        commitIn γ (fp ++ S.entsFrom b) c S.term ∗
        isCommitted γ ((fp ++ S.entsFrom b).take (uint.Z c).toNat) ∗
        raftCommitInv γ ∗
        campLink γ id Ed.camps S.term (fp ++ S.entsFrom b) := by
  intro Hb1 Hb2 Hb3 Hbt
  iintro #Hd
  unfold durPers
  icases Hd with ⟨%kd, %fp0, %Hp, #HrS, -, #Hfp0, #Hvl, #Hhs, #Hkl, -, #Hci, #Hc, #Hinv, -, #Hcl, -⟩
  obtain ⟨Hvh, Hak, Hcp, Hev, HfullS, HwfS, Hterms, -, HcL⟩ := Hp
  have HwfF : PlogWf base0 (fp0 ++ S.ents) := full_wf _ _ _ HfullS HwfS
  ihave #HrF := logRecs_full γ S.base fp0 S.ents HfullS $$ Hfp0 HrS
  have Hbt' : plogTermAt base0 (fp0 ++ S.ents) b.index' = some b.term' := by
    rw [full_term_at _ _ _ _ HfullS Hb1]; exact Hbt
  have HlastF : plogLastIndexZ base0 (fp0 ++ S.ents) = plogLastIndexZ S.base S.ents :=
    full_last_index _ _ _ HfullS
  generalize HF : fp0 ++ S.ents = F at HwfF Hbt' Hterms HlastF
  have HbZ := uint_Z_nonneg b.index'
  obtain ⟨m, Hm⟩ : ∃ m : Nat, (m : Int) = uint.Z b.index' := ⟨_, Int.toNat_of_nonneg HbZ⟩
  have HfB : FullOk b (F.take m) := by
    have := FullOk_take F b.term' b.index' HwfF Hbt'
    rw [show (uint.Z b.index').toNat = m by omega] at this
    cases b; exact this
  have Hlen0 : (fp0.length : Int) = uint.Z S.base.index' := HfullS.1
  have Hdrop : F.drop m = S.entsFrom b := by
    unfold RaftState.entsFrom
    rw [← HF, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 1; omega
  have Hfeq : F.take m ++ S.entsFrom b = F := by rw [← Hdrop, List.take_append_drop]
  have Hwfb : PlogWf b (S.entsFrom b) := by
    rw [← Hdrop]
    intro k e Hk
    rw [List.getElem?_drop] at Hk
    have := HwfF _ _ Hk
    rw [base0_index] at this
    push_cast at this ⊢; omega
  have HlenTake : (F.take m).length = m := by
    have := HfB.1; rw [← Hm] at this; omega
  have Hlastb : plogLastIndexZ b (S.entsFrom b) = plogLastIndexZ base0 F := by
    rw [← full_last_index b (F.take m) (S.entsFrom b) HfB, Hfeq]
  iexists kd, F.take m
  rw [Hfeq]
  isplitr
  · ipureintro
    refine ⟨Hvh, Hak, Hcp, Hev, HfB, Hwfb, Hterms, ?_⟩
    rw [Hlastb, HlastF]; omega
  isplitr
  · rw [← Hdrop]; iapply logRecs_drop γ F b m HfB Hm.symm $$ HrF
  isplitr
  · unfold baseOk
    by_cases H0 : uint.Z b.index' = 0
    · ileft; ipureintro; exact H0
    · iright
      obtain ⟨e, He, Hei, Het⟩ := plogTermAt_some_entry base0 F b.index' b.term'
        (PlogWf_wfR _ _ HwfF) Hbt' (by rw [base0_index]; omega)
      rw [base0_index] at He
      ihave ⟨%pt, -, #Her⟩ := logRecs_lookup γ F _ e He
        (by have := uint_Z_lt b.index'; omega) $$ HrF
      unfold isSnapMeta
      iexists e
      isplitr
      · unfold isEntry; iexists pt; iexact Her
      ipureintro; exact ⟨Het, Hei⟩
  isplitr; · iapply logRecs_take γ F m $$ HrF
  iframe Hvl Hhs Hkl Hinv
  isplitr
  · iapply commitIn_le γ F S.commit c S.term HwfF Hb3 $$ HrF Hci
  isplitr
  · iapply isCommitted_mono γ (F.take (uint.Z c).toNat) (F.take (uint.Z S.commit).toNat)
      (List.take_prefix_take_left (by omega)) $$ Hc
  · iexact Hcl

/-- **R4, the commit at a restart**: `S.commit`'s certificate gives one of a lower stored commit
`c` at a base `b` within `S`'s log, at `S.term` (in `S`'s full log, as the restarted node's). -/
theorem durPers_restart_commit (γ : RaftNames) (id : w64) (S : RaftState) (Ed : DurMaps)
    (b : entryID) (c : w64) :
    uint.Z S.base.index' ≤ uint.Z b.index' → uint.Z b.index' ≤ uint.Z c →
    uint.Z c ≤ uint.Z S.commit →
    plogTermAt S.base S.ents b.index' = some b.term' →
    ⊢ durPers (GF := GF) γ id S Ed -∗
      ∃ fp, ⌜FullOk b fp⌝ ∗ logRecs γ base0 fp ∗ logRecs γ b (S.entsFrom b) ∗ baseOk γ b ∗
        commitIn γ (fp ++ S.entsFrom b) c S.term ∗
        isCommitted γ ((fp ++ S.entsFrom b).take (uint.Z c).toNat) := by
  intro Hb1 Hb2 Hb3 Hbt
  iintro #Hd
  icases durPers_rebase γ id S Ed b c Hb1 Hb2 Hb3 Hbt $$ Hd with
    ⟨%kd, %fp, %Hp, #Hr, #Hb, #Hfp, -, -, -, #Hci, #Hc, -, -⟩
  iexists fp
  iframe Hr Hb Hfp Hci Hc
  ipureintro; exact Hp.2.2.2.2.1

/-- (stage II helper) A cut of `S`'s full log at a base `b` within its log: the same full log. -/
private theorem entsFrom_full (S : RaftState) (fp0 : List EntryM) (b : entryID) :
    FullOk S.base fp0 → PlogWf S.base S.ents → uint.Z S.base.index' ≤ uint.Z b.index' →
    plogTermAt S.base S.ents b.index' = some b.term' →
    ∃ fpb, FullOk b fpb ∧ fpb ++ S.entsFrom b = fp0 ++ S.ents := by
  intro HfullS HwfS Hb1 Hbt
  have HwfF : PlogWf base0 (fp0 ++ S.ents) := full_wf _ _ _ HfullS HwfS
  have Hbt' : plogTermAt base0 (fp0 ++ S.ents) b.index' = some b.term' := by
    rw [full_term_at _ _ _ _ HfullS Hb1]; exact Hbt
  generalize HF : fp0 ++ S.ents = F at HwfF Hbt'
  have HbZ := uint_Z_nonneg b.index'
  obtain ⟨m, Hm⟩ : ∃ m : Nat, (m : Int) = uint.Z b.index' := ⟨_, Int.toNat_of_nonneg HbZ⟩
  have HfB : FullOk b (F.take m) := by
    have := FullOk_take F b.term' b.index' HwfF Hbt'
    rw [show (uint.Z b.index').toNat = m by omega] at this
    cases b; exact this
  have Hlen0 : (fp0.length : Int) = uint.Z S.base.index' := HfullS.1
  have Hdrop : F.drop m = S.entsFrom b := by
    unfold RaftState.entsFrom
    rw [← HF, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 1; omega
  exact ⟨F.take m, HfB, by rw [← Hdrop, List.take_append_drop]⟩

/-- (stage II helper) A resource threaded through a map of persistent facts, element by element. -/
theorem bigSepM_keep (R : IProp GF) (Φ Ψ : w64 × w64 → Unit → IProp GF)
    [∀ k x, Persistent (Φ k x)] [∀ k x, Persistent (Ψ k x)] :
    ∀ m : GMap (w64 × w64) Unit, (∀ k x, R ∗ Φ k x ⊢ R ∗ Ψ k x) →
      R ∗ ([∗map] k ↦ x ∈ m, Φ k x) ⊢ R ∗ [∗map] k ↦ x ∈ m, Ψ k x := by
  intro m Hstep
  induction m using GMap.map_ind with
  | h0 =>
    iintro ⟨HR, -⟩
    iframe HR
    iapply (BigSepM.bigSepM_empty).2; iempintro
  | hins k v m Hk IH =>
    iintro ⟨HR, Hm⟩
    icases (BigSepM.bigSepM_insert (Φ := Φ) Hk).1 $$ Hm with ⟨#H1, #Hm⟩
    icases Hstep k v $$ [$HR $H1] with ⟨HR, #H1'⟩
    icases IH $$ [$HR $Hm] with ⟨HR, #Hm'⟩
    iframe HR
    iapply (BigSepM.bigSepM_insert (Φ := Ψ) Hk).2
    iframe H1' Hm'

/-- (stage II helper) **One acknowledgement at a restart** (R4, repair 1): an acknowledgement
`(S.term, i)` above the stored commit `c` agrees with the restarted log `(b, es)` (a cut of the full
log `F`): above `S.commit` by `durPers`'s `ackAgree`; in `(c, S.commit]` because its leader's log
(`ackInF`) holds the committed prefix up to `S.commit` -- by `S.commit`'s certificate: the
bootstrap log; a commit fact of `S.term` (the same leader's log, `leadPrefix_agree`); or a commit
fact of an earlier term, which Leader Completeness (`lc_core`, the vote table) puts in it. -/
theorem restart_ack_one (γ : RaftNames) (S : RaftState) (F : List EntryM) (b : entryID)
    (es : List EntryM) (c : w64) (k : w64 × w64) :
    PlogWf base0 F → uint.Z S.commit ≤ plogLastIndexZ base0 F →
    uint.Z S.base.index' ≤ uint.Z S.commit →
    (∀ j, uint.Z S.base.index' ≤ uint.Z j → plogTermAt S.base S.ents j = plogTermAt base0 F j) →
    plogLastIndexZ S.base S.ents = plogLastIndexZ base0 F →
    (∀ j, uint.Z b.index' ≤ uint.Z j → plogTermAt b es j = plogTermAt base0 F j) →
    plogLastIndexZ b es = plogLastIndexZ base0 F →
    uint.Z b.index' ≤ uint.Z c →
    iprop(votesTbl (GF := GF) γ ∗ logRecs γ base0 F ∗ commitIn γ F S.commit S.term) ∗
      iprop((∀ (_ : k.1 = S.term ∧ uint.Z S.commit < uint.Z k.2), ackAgree γ S.base S.ents k.1 k.2) ∗
        ackInF γ k.1 k.2) ⊢
    iprop(votesTbl γ ∗ logRecs γ base0 F ∗ commitIn γ F S.commit S.term) ∗
      iprop(∀ (_ : k.1 = S.term ∧ uint.Z c < uint.Z k.2), ackAgree γ b es k.1 k.2) := by
  intro HwF HcF HsC HtS HlS HtB HlB Hbc
  iintro ⟨⟨Htbl, #HrF, #Hci⟩, ⟨#Hag, #Hai⟩⟩
  by_cases Hk : ¬ (k.1 = S.term ∧ uint.Z c < uint.Z k.2)
  · iframe Htbl HrF Hci
    iintro %h; exact absurd h Hk
  obtain ⟨Hk1, Hk2⟩ := Classical.not_not.mp Hk
  by_cases Hhi : uint.Z S.commit < uint.Z k.2
  · -- above `S.commit`: `durPers`'s own agreement, re-based
    ihave #Ha := Hag $$ %(And.intro Hk1 Hhi)
    iunfold ackAgree at Ha
    icases Ha with ⟨%Hi, %X, #HX, %HagE⟩
    iframe Htbl HrF Hci
    iintro %_
    unfold ackAgree
    isplitr; · ipureintro; rw [HlB, ← HlS]; exact Hi
    iexists X
    iframe HX
    ipureintro
    refine ⟨HagE.1, ?_⟩
    rw [HagE.2, HtS k.2 (by omega), HtB k.2 (by omega)]
  -- in `(c, S.commit]`: the acknowledgement's leader's full log
  iunfold ackInF at Hai
  icases Hai with (%H0 | ⟨%X, #HX, %HiX⟩)
  · exfalso; have := uint_Z_nonneg c; omega
  icases leadFull_wf γ _ _ $$ HX with ⟨%HwL, #HrL⟩
  have HlenL : plogLastIndexZ base0 X = (X.length : Int) := by
    unfold plogLastIndexZ; rw [base0_index]; simp
  have HlenF : plogLastIndexZ base0 F = (F.length : Int) := by
    unfold plogLastIndexZ; rw [base0_index]; simp
  have HsX : (plogTermAt base0 X k.2).isSome :=
    plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _, HiX⟩
  -- the leader's full log agrees with `F` at the index, by `S.commit`'s certificate
  ihave Hagr : iprop(votesTbl (GF := GF) γ ∗
      ⌜plogTermAt base0 X k.2 = plogTermAt base0 F k.2⌝) $$ [Htbl]
  · ihave #Hcj := commitIn_j γ F S.commit S.term $$ Hci
    unfold commitJ
    icases Hcj with (%Hb0 | ⟨%t', %n, %G, #Hq, %Hcn⟩)
    · -- the bootstrap log, which both start with
      iframe Htbl
      icases logRecs_boot_termAt γ F HwF $$ HrF with %HbF
      icases logRecs_boot_termAt γ _ HwL.1 $$ HrL with %HbL
      ipureintro
      rw [← HbL k.2 (by omega) (by omega), ← HbF k.2 (by omega) (by omega)]
    obtain ⟨Hcn, Htt, HGF⟩ := Hcn
    icases cq_base γ t' n G $$ Hq with ⟨%HGn, #HGl⟩
    icases leadFull_wf γ t' G $$ HGl with ⟨%HwG, #HrG⟩
    have Hn := (plogTermAt_some_range _ _ _ _ HGn).2
    icases full_match γ G F S.commit HwG.1 HwF
        (plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _, by omega⟩) HGF
        $$ HrG HrF with %HGFall
    by_cases Hne : t' = S.term
    · -- a commit fact of `S.term`: two full logs of the same leader
      have Ht' : t' = k.1 := Hne.trans Hk1.symm
      subst Ht'
      icases leadFull_agree γ k.1 X G k.2 HsX
          (plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _, by omega⟩)
          $$ HX HGl with %HXG
      iframe Htbl
      ipureintro
      rw [HXG, HGFall k.2 (by omega)]
    · -- a commit fact of an earlier term: Leader Completeness
      have Hlt : uint.Z t' < uint.Z k.1 := by
        have : uint.Z t' ≠ uint.Z S.term := fun h => Hne (uint_Z_inj.mp h)
        rw [Hk1]; omega
      icases leadFull_camp γ k.1 X $$ HX with ⟨%ldr2, %F0, #Hl2, #Hc0, %Hpre⟩
      icases isCamp_ok γ ldr2 k.1 F0 $$ Hc0 with %Hcok
      have Hcl := camp_last k.1 F0 Hcok
      icases lc_core γ ((uint.Z k.1).toNat + 1) k.1 t' n G ldr2 F0 X
          (by have := uint_Z_nonneg k.1; omega) Hlt HwL.1
          (by rw [plogTermAt_prefix _ F0 _ _ Hpre (by rw [Hcl]; rfl)]; exact Hcl)
          $$ Htbl Hq Hl2 Hc0 HrL with %HnL
      have Hnr := (plogTermAt_some_range _ _ _ _ HnL).2
      icases full_match γ X G n HwL.1 HwG.1 (by rw [HnL]; rfl) (by rw [HnL, HGn])
          $$ HrL HrG with %HLG
      iframe Htbl
      ipureintro
      rw [HLG k.2 (by omega), HGFall k.2 (by omega)]
  icases Hagr with ⟨Htbl, %Hagr⟩
  iframe Htbl HrF Hci
  iintro %_
  unfold ackAgree
  isplitr; · ipureintro; rw [HlB]; omega
  iexists X
  iframe HX
  ipureintro
  refine ⟨HsX, ?_⟩
  rw [Hagr, HtB k.2 (by omega)]

/-- **R4, the acknowledgements at a restart**: every acknowledgement of `S.term` above a lower
stored commit `c` agrees with the restarted log -- above `S.commit` by `durPers`, in
`(c, S.commit]` by Leader Completeness (the committed prefix is in the log of `S.term`'s leader,
which the acknowledgement's `ackInF`, kept by `durPers`, names: repair 1, 2026-11-01). -/
theorem durPers_restart_acks (E : CoPset) (γ : RaftNames) (id : w64) (S : RaftState) (Ed : DurMaps)
    (b : entryID) (c : w64) :
    ↑(raftN γ) ⊆ E →
    uint.Z S.base.index' ≤ uint.Z b.index' → uint.Z b.index' ≤ uint.Z c →
    uint.Z c ≤ uint.Z S.commit →
    plogTermAt S.base S.ents b.index' = some b.term' →
    ⊢ durPers (GF := GF) γ id S Ed -∗ durFrags γ id Ed ={E}=∗
      [∗map] k ↦ _u ∈ Ed.acks, ∀ (_ : k.1 = S.term ∧ uint.Z c < uint.Z k.2),
        ackAgree γ b (S.entsFrom b) k.1 k.2 := by
  intro HE Hb1 Hb2 Hb3 Hbt
  have HlE : (↑(raftLogN γ) : CoPset) ⊆ E := raftLogN_of HE
  iintro #Hd #Hfr
  iunfold durPers at Hd
  icases Hd with ⟨%kd, %fp0, %Hp, #HrS, -, #Hfp0, -, -, -, #Hag, #Hci, -, #Hinv, #HaiW, -⟩
  obtain ⟨-, -, -, -, HfullS, HwfS, -, HsC, HcL⟩ := Hp
  ihave #Hai := HaiW $$ Hfr
  obtain ⟨fpb, Hfb, Hfeq⟩ := entsFrom_full S fp0 b HfullS HwfS Hb1 Hbt
  have HwF : PlogWf base0 (fp0 ++ S.ents) := full_wf _ _ _ HfullS HwfS
  ihave #HrF := logRecs_full γ S.base fp0 S.ents HfullS $$ Hfp0 HrS
  have HlS : plogLastIndexZ S.base S.ents = plogLastIndexZ base0 (fp0 ++ S.ents) :=
    (full_last_index _ _ _ HfullS).symm
  have HlB : plogLastIndexZ b (S.entsFrom b) = plogLastIndexZ base0 (fp0 ++ S.ents) := by
    rw [← full_last_index _ _ _ Hfb, Hfeq]
  have HtS : ∀ j, uint.Z S.base.index' ≤ uint.Z j →
      plogTermAt S.base S.ents j = plogTermAt base0 (fp0 ++ S.ents) j :=
    fun j hj => (full_term_at _ _ _ _ HfullS hj).symm
  have HtB : ∀ j, uint.Z b.index' ≤ uint.Z j →
      plogTermAt b (S.entsFrom b) j = plogTermAt base0 (fp0 ++ S.ents) j := by
    intro j hj; rw [← full_term_at _ _ _ _ Hfb hj, Hfeq]
  -- the vote table, for Leader Completeness
  ihave #Hli := raftCommitInv_log γ $$ Hinv
  unfold raftLogInv
  iinv Hli with H Hclose
  iunfold raftLogInvBody at H
  icases H with ⟨%l, >Hauth, >Hjust, >Htbl, >Hwt, >Hrest⟩
  icases bigSepM_keep (iprop(votesTbl (GF := GF) γ ∗ logRecs γ base0 (fp0 ++ S.ents) ∗
      commitIn γ (fp0 ++ S.ents) S.commit S.term))
      (fun k _ => iprop((∀ (_ : k.1 = S.term ∧ uint.Z S.commit < uint.Z k.2),
        ackAgree (GF := GF) γ S.base S.ents k.1 k.2) ∗ ackInF γ k.1 k.2))
      (fun k _ => iprop(∀ (_ : k.1 = S.term ∧ uint.Z c < uint.Z k.2),
        ackAgree (GF := GF) γ b (S.entsFrom b) k.1 k.2))
      Ed.acks (fun k _ => restart_ack_one γ S (fp0 ++ S.ents) b (S.entsFrom b) c k HwF
        (by rw [← HlS]; exact HcL) HsC HtS HlS HtB HlB Hb2)
      $$ [Htbl] with ⟨⟨Htbl, -, -⟩, #Hres⟩
  · iframe Htbl HrF Hci
    iapply BigSepM.bigSepM_forall.2
    iintro %k %u %hk
    isplitr
    · iapply (BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
        iprop(∀ (_ : k.1 = S.term ∧ uint.Z S.commit < uint.Z k.2),
          ackAgree (GF := GF) γ S.base S.ents k.1 k.2)) hk) $$ Hag
    · iapply (BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
        ackInF (GF := GF) γ k.1 k.2) hk) $$ Hai
  imod Hclose $$ [Hauth Hjust Htbl Hwt Hrest] with -
  · inext; unfold raftLogInvBody; iexists l; iframe Hauth Hjust Htbl Hwt Hrest
  imodintro
  iexact Hres

variable [CrashGS GF] in
/-- (stage II helper) Every key of a map whose fragments carry `campKey` is an entered campaign's
term. -/
theorem keys_camps {V : Type} (γ : RaftNames) (id : w64) (q : Qp) (E : DurMaps)
    (Φ : w64 → V → IProp GF) :
    ∀ m : GMap w64 V,
      durShares (GF := GF) γ id q E ∗ ([∗map] t ↦ x ∈ m, Φ t x ∗ campKey γ id t) ⊢
        durShares γ id q E ∗ ⌜∀ t, (m !! t).isSome → (E.camps !! t).isSome⌝ := by
  intro m
  induction m using GMap.map_ind with
  | h0 =>
    iintro ⟨H, -⟩
    iframe H
    ipureintro; intro t h; simp at h
  | hins k v m Hk IH =>
    iintro ⟨Hsh, Hm⟩
    icases (BigSepM.bigSepM_insert (Φ := fun t x => iprop(Φ t x ∗ campKey (GF := GF) γ id t)) Hk).1
      $$ Hm with ⟨⟨-, Hck⟩, Hm⟩
    iunfold campKey at Hck
    icases Hck with ⟨%F, %kk, Hck⟩
    iunfold isCampK at Hck
    icases Hck with ⟨%γc, %Hc, #Hf, -⟩
    icases durShares_camp γ id q E γc k F kk Hc.1 $$ Hsh Hf with ⟨%HE, Hsh⟩
    icases IH $$ [Hsh Hm] with ⟨Hsh, %HIH⟩
    · iframe Hsh; iexact Hm
    iframe Hsh
    ipureintro
    intro t ht
    by_cases htk : k = t
    · subst htk; rw [HE]; rfl
    · rw [GMap.lookup_insert_ne _ _ htk] at ht
      exact HIH t ht

variable [CrashGS GF] in
/-- (stage II helper) A key bounded by the entered campaigns, at a follower of `S.term`. -/
private theorem key_ok_follower (S : RaftState) (E : DurMaps) (s : PState) (t : w64) :
    (∀ T, (E.camps !! T).isSome → uint.Z T ≤ uint.Z S.term) → s.term = S.term →
    s.role = .follower → (E.camps !! t).isSome →
    uint.Z t < uint.Z s.term ∨ (t = s.term ∧ s.role ≠ .candidate) := by
  intro Hc Ht Hr Hs
  have := Hc t Hs
  rw [Ht, Hr]
  by_cases h : uint.Z t < uint.Z S.term
  · left; exact h
  · right; exact ⟨uint_Z_inj.mp (by omega), by decide⟩

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- **A restart** (in `RestartNode`, when its update fires; R8: the durable half given back,
unchanged): the vacant slot and the durable half at `S` give the volatile half of a follower of
`S.term` restarted from a storage holding `S` from the base `b` with the commit `c`
(`restartP`: `kl` forgotten, the durable `kd` taken; an empty outbox and tally), with the whole
generation and its free queue slot. Amendment 1: the bootstrap log within the durable log
(2026-11-26, #33 parity B1: `S.last`; until then within the stored commit, which now only a traced
cluster needs). (2026-11-22, ledger `RestartNode`) The accessor (the client's update) is given the generation's
`notCrashed` and gives it back, so that it may open a crash invariant. -/
theorem raft_restart_lag (E : CoPset) (γ : RaftNames) (id : w64) {md : Bool} (x : CrashNames)
    (b : entryID) (c : w64) (Φ : RaftState → Prop) (R : RaftState → IProp GF)
    -- (2026-12-28) whether the node is a joiner that may not have the whole bootstrap log
    (jn : Prop) :
    ↑(raftN γ) ⊆ E →
    γ.reDyn.isSome = md →
    (jn → LagMode.lag = true ∧ γ.reTrace = none ∧ γ.reNoSnap = false) →
    (∀ S, Φ S → uint.Z S.base.index' ≤ uint.Z b.index' ∧ uint.Z b.index' ≤ uint.Z c ∧
      uint.Z c ≤ uint.Z S.commit ∧ plogTermAt S.base S.ents b.index' = some b.term' ∧
      -- (2026-11-26, #33 parity B1) the durable log reaches the bootstrap log's end (or, as
      -- until then, the commit `c` is past it, which the durable log reaches)
      ((γ.reBoot.length : Int) ≤ uint.Z c ∨ γ.reBoot.length ≤ S.last ∨ jn)) →
    (γ.reTrace ≠ none → (γ.reBoot.length : Int) ≤ uint.Z c) →
    ⊢ □ (⌜jn⌝ -∗ noBootVoter γ id) -∗ notCrashed -∗ raftArmed (GF := GF) γ id x -∗
      (notCrashed -∗ |={E \ ↑(slotN γ id), ∅}=> ∃ S, ownDurGhost γ id S ∗ ⌜Φ S⌝ ∗
        (ownDurGhost γ id S ={∅, E \ ↑(slotN γ id)}=∗ notCrashed ∗ R S)) ={E}=∗
      notCrashed ∗ ∃ S, ⌜Φ S⌝ ∗ R S ∗ ownRaftGhost γ id (restartP S b c) md ∗
        -- (2026-11-30, T2 step 2b) the `RawNode`'s view of the last cut state, at `S`
        cview γ id CrashNames.d (1 : Qp).half S ∗
        ∃ g, genView γ id x 1 g ∗ slotFree γ id g ∗
        -- (2026-11-02, stage II (p)) the restarted log is `S`'s full log (`durFull_rebase`;
        -- 2026-11-29, #64: until then with I1 at the commit, from `S.wcommit ≤ c`)
        □ (∀ fp, ⌜FullOk b fp⌝ -∗ logRecs γ base0 fp -∗ ⌜DurFull S (fp ++ S.entsFrom b)⌝) := by
  intro HE Hmd Hjn HΦ Hboot
  have HC : (↑(crashNs γ id) : CoPset) ⊆ E := fun p hp => HE p (crashNs_raftN γ id p hp)
  iintro #Hnbv Hnc Hslot Hacc
  unfold raftArmed
  icases Hslot with ⟨%V, %g, %terms, %wins, %lcm, %rqm, %D, %Hnz, Hxv, Hxg, Hxt, Hxw, Hxl, Hxq, Hxd,
    Hfree, #Hinv, #Hsinv, #Hcinv, #Hrci⟩
  iunfold slotFree at Hfree
  icases Hfree with ⟨%n, Htl, #Hhd⟩
  iunfold slotTail at Htl
  icases Htl with ⟨%γs, %Hγs, Hfr⟩
  -- the slot: the queue is free, so the virtual half is the entered maps, the durable half's
  -- (2026-11-21: the slot's halves of the virtual maps and the generation, with the leader-side
  -- maps, in the crash invariant: read through the views)
  have HsE : (↑(slotN γ id) : CoPset) ⊆ E := fun p hp => HE p (slotN_raftN γ id p hp)
  ihave #Hsi := Hsinv
  iunfold slotInv at Hsi
  iinv Hsi with H Hclose
  iunfold slotBody at H
  icases H with ⟨%γs', %E0, %g0, %hd, %Q, %Mq, >%Hγs', >Hsh0, #>Hfr0, #>Hai0, #>Hav, >Hv0, >Hg0, >Hq,
    >%Hok⟩
  rw [Hγs] at Hγs'; cases Hγs'
  imod armed_read (E \ ↑(slotN γ id)) γ id x V g terms wins lcm rqm γs _ _ Hγs
      (crashNs_diff_slot E γ id HC) $$ Hnc Hinv Hxv Hxg Hxt Hxw Hxl Hxq Hv0 Hg0
    with ⟨Hnc, Hxv, Hxg, Hxt, Hxw, Hxl, Hxq, Hv0, Hg0, %Heq, ⟨%γm, %Htm, #Htf⟩,
      ⟨%γw, %Hwn, #Hwf⟩, ⟨%γl, %Hln, #Hlf⟩, ⟨%γq, %Hqn, #Hqf⟩⟩
  obtain ⟨HV, Hgg⟩ := Heq
  subst Hgg
  icombine Hq Hfr gives %HMq
  have HMq' : Mq !! (g, n) = some SlotEnt.free := HMq
  icases slotHeadW_lookup γ id γs g n Mq Hγs $$ Hq Hhd with ⟨Hq, %Hh⟩
  obtain ⟨HQ, -⟩ := Hok.1.free_head HMq' Hh
  subst HQ
  rw [virtL_nil] at HV
  subst HV
  ihave Hvirt : cview γ id CrashNames.v (1 : Qp).half V $$ [Hxv]
  · unfold cview; iexists x; iframe Hinv Hxv
  ihave Hterms : cview γ id CrashNames.t (1 : Qp).half terms $$ [Hxt]
  · unfold cview; iexists x; iframe Hinv Hxt
  ihave Hwins : cview γ id CrashNames.w (1 : Qp).half wins $$ [Hxw]
  · unfold cview; iexists x; iframe Hinv Hxw
  ihave Hlcm : cview γ id CrashNames.l (1 : Qp).half lcm $$ [Hxl]
  · unfold cview; iexists x; iframe Hinv Hxl
  ihave Hrqm : cview γ id CrashNames.q (1 : Qp).half rqm $$ [Hxq]
  · unfold cview; iexists x; iframe Hinv Hxq
  -- the durable half, through the accessor (the client's update: `RestartNode`'s), while the slot
  -- is open
  imod Hacc $$ Hnc with ⟨%S, Hdur, %HS, Hcl⟩
  obtain ⟨Hb1, Hb2, Hb3, Hbt, HbL⟩ := HΦ S HS
  -- (2026-11-30, T2 step 2b) the last cut state, `S`
  imod dview_start γ id x D S $$ Hinv Hxd with ⟨Hdw0, Hdr⟩
  unfold ownDurGhost
  icases Hdur with ⟨%E1, Hsh1, #Hdp, #Hsinv1⟩
  icases durShares_agree γ id _ _ V E1 $$ Hsh0 Hsh1 with ⟨Hsh0, Hsh1, %HE1⟩
  subst HE1
  -- the leader-side keys: entered campaigns' terms
  icases keys_camps γ id _ V (fun t (x : TermRec) => iprop(t ↪[γm]□ x)) terms $$ [$Hsh1 $Htf]
    with ⟨Hsh1, %Ktm⟩
  icases keys_camps γ id _ V (fun t (x : GSet w64) => iprop(t ↪[γw]□ x)) wins $$ [$Hsh1 $Hwf]
    with ⟨Hsh1, %Kwn⟩
  icases keys_camps γ id _ V (fun t (x : GName) => iprop(t ↪[γl]□ x)) lcm $$ [$Hsh1 $Hlf]
    with ⟨Hsh1, %Kln⟩
  icases keys_camps γ id _ V (fun t (x : GName) => iprop(t ↪[γq]□ x)) rqm $$ [$Hsh1 $Hqf]
    with ⟨Hsh1, %Kqn⟩
  ihave #HI1r := durFull_rebase γ id S V b Hb1 Hbt $$ Hdp
  imod Hcl $$ [Hsh1] with ⟨Hnc, HR⟩
  · iexists V; iframe Hsh1 Hdp Hsinv1
  imod Hclose $$ [Hsh0 Hv0 Hg0 Hq] with -
  · inext
    unfold slotBody
    iexists γs, V, g, hd, ([] : List RaftBatch), Mq
    iframe Hsh0 Hfr0 Hai0 Hav Hv0 Hg0 Hq
    ipureintro; exact ⟨Hγs, Hok⟩
  -- the durable invariants, re-based at `b` and `c`
  icases durPers_rebase γ id S V b c Hb1 Hb2 Hb3 Hbt $$ Hdp with
    ⟨%kd, %fp, %Hp, #Hrb, #Hbb, #Hfp, #Hvl, #Hhs, #Hkl, #Hci, #Hcm, -, #Hcl⟩
  obtain ⟨Hvh, Hak, Hcp, Hev, HfB, Hwfb, Hterms_le, HcL⟩ := Hp
  -- (2026-11-26, #33 parity B1) the restored full log is `S`'s, so it starts with the bootstrap log
  ihave #HrFb := logRecs_full γ b fp (S.entsFrom b) HfB $$ Hfp Hrb
  icases logRecs_boot_prefix γ (fp ++ S.entsFrom b) (full_wf _ _ _ HfB Hwfb) $$ HrFb with %Hbp
  ihave #HbpS : bootIn (GF := GF) γ id (restartP S b c) (fp ++ S.entsFrom b) $$ []
  · unfold bootIn
    by_cases Hlong : γ.reBoot.length ≤ (fp ++ S.entsFrom b).length
    · ileft; ipureintro; exact ⟨Hbp Hlong, Hboot⟩
    iright; unfold joinLag
    have HJ : jn := by
      apply Classical.byContradiction
      intro Hnj
      apply Hlong
      have HbL' : (γ.reBoot.length : Int) ≤ uint.Z c ∨ γ.reBoot.length ≤ S.last :=
        HbL.imp_right (fun h => h.resolve_right Hnj)
      have HL := full_last_index b fp (S.entsFrom b) HfB
      have Hr := (plogTermAt_some_range _ _ _ _ Hbt).2
      have Hd : (S.entsFrom b).length =
          S.ents.length - (uint.Z b.index' - uint.Z S.base.index').toNat := by
        unfold RaftState.entsFrom; rw [List.length_drop]
      unfold plogLastIndexZ at HL Hr HcL; rw [base0_index] at HL
      unfold RaftState.last at HbL'
      have := uint_nat_eq S.base.index'
      rcases HbL' with HbL' | HbL' <;> omega
    isplitr
    · ipureintro; exact ⟨(Hjn HJ).1, (Hjn HJ).2.1, (Hjn HJ).2.2, rfl, by omega⟩
    iapply Hnbv $$ %HJ
  iclear HrFb
  imod durPers_restart_acks E γ id S V b c HE Hb1 Hb2 Hb3 Hbt $$ Hdp Hfr0 with #Hacks
  imod rdCred_zero (GF := GF) γ with Hcr0
  have Hterm : (restartP S b c).term = S.term := rfl
  have Hrole : (restartP S b c).role = .follower := rfl
  have Hbase : (restartP S b c).base = b := rfl
  have Hlog : (restartP S b c).log = S.entsFrom b := rfl
  have Hcommit : (restartP S b c).commit = c := rfl
  have Hvote : (restartP S b c).vote = S.vote := rfl
  imodintro
  iframe Hnc
  iexists S
  isplitr; · ipureintro; exact HS
  iframe HR
  isplitr [Hxg Hfr Hdr]

  rotate_left
  · iframe Hdr
    iexists g
    isplitl [Hxg]
    · unfold genView; iframe Hinv Hxg
    isplitl [Hfr]
    · unfold slotFree slotTail; iexists n; iframe Hhd; iexists γs; iframe Hfr; ipureintro; exact Hγs
    iexact HI1r
  unfold ownRaftGhost
  iexists γs, V, [], kd
  simp only [virt_nil]
  isplitr; · ipureintro; exact Hγs
  isplitr; · iexact Hsinv
  isplitl [Hvirt]; · iexact Hvirt
  isplitr; · unfold promsJust; iapply (BigSepL.bigSepL_nil).2; iempintro
  isplitr; · ipureintro; exact PromsFresh_nil V
  isplitr; · ipureintro; exact Hnz
  isplitr
  · ipureintro; unfold VoteHistOk; rw [Hterm, Hvote]; exact Hvh
  isplitr
  · rw [show (restartP S b c).outbox = [] from rfl]
    iapply (BigSepL.bigSepL_nil).2; iempintro
  isplitr
  · rw [show (restartP S b c).votes = ∅ from rfl, granted_empty]
    iapply (BigSepM.bigSepM_empty).2; iempintro
  isplitr; · unfold leaderWit; rw [Hrole]; itrivial
  isplitl [Hterms Hwins]
  · unfold ownLogGhost
    iexists γm, terms, fp, γw, wins
    iframe Hterms Hwins Htf Hwf Hcinv
    isplitr; · ipureintro; exact Htm
    isplitr
    · ipureintro; intro t ht; exact key_ok_follower S V _ t Hcp Hterm Hrole (Ktm t ht)
    isplitr; · unfold leadLogOwn; rw [Hrole]; itrivial
    isplitr; · ipureintro; intro k hk; rw [Hterm]; exact Hak k hk
    isplitr
    · unfold acksOk; rw [Hrole]
      unfold ackOk; rw [Hterm, Hcommit, Hbase, Hlog]
      iexact Hacks
    isplitr
    · ipureintro; unfold LogOk; rw [Hbase, Hlog, Hcommit]
      exact ⟨PlogWf_wfR _ _ Hwfb, Hb2, HcL⟩
    isplitr; · rw [Hbase, Hlog]; iexact Hrb
    isplitr; · unfold matchedOk; rw [Hrole]; itrivial
    isplitr; · rw [Hlog, Hcommit, Hterm]; iexact Hci
    isplitr; · rw [Hbase]; iexact Hbb
    isplitr
    · ipureintro
      rw [Hbase, Hlog]
      refine ⟨HfB, Hwfb, fun j x Hx => ⟨by rw [Hterm]; exact Hterms_le j x Hx, ?_⟩⟩
      intro h; rw [Hrole] at h; cases h
    isplitr; · iexact Hfp
    isplitr; · ipureintro; intro T hT; rw [Hterm]; exact Hcp T hT
    isplitr; · unfold campOwn; rw [Hrole]; itrivial
    isplitr; · rw [Hterm, Hlog]; iexact Hcl
    isplitr; · unfold vlogsOk; rw [Hterm]; iexact Hvl
    isplitr
    · unfold histsOk; rw [Hlog]
      have Hbnd : bnd (restartP S b c) kd = bndD S kd := by cases kd <;> rfl
      rw [Hbnd]; iexact Hhs
    isplitr; · ipureintro; exact Hwn
    isplitr
    · ipureintro; intro t ht; exact key_ok_follower S V _ t Hcp Hterm Hrole (Kwn t ht)
    isplitr
    · unfold klOk
      cases kd with
      | none => ipureintro; rw [Hrole]; decide
      | some ldr =>
        iunfold klOkD at Hkl
        isplitr
        · rw [Hterm, Hvote]; iexact Hkl
        · ipureintro; intro h; rw [Hrole] at h; cases h
    isplitr; · ipureintro; rw [Hterm]; exact Hev
    isplitr; · unfold cprefix; rw [Hlog, Hcommit]; iexact Hcm
    isplitr
    · ipureintro
      unfold LeadAcksOk
      exact ⟨fun h => (by rw [Hrole] at h; cases h), fun h => (by rw [Hrole] at h; cases h)⟩
    · rw [Hlog]; iexact HbpS
  isplitr; · ipureintro; intro _ h; exact Hnz h.symm
  isplitr; · ipureintro; intro _; rfl
  isplitr
  · ipureintro
    unfold RoleOk
    exact ⟨fun h => absurd Hrole h, fun h => (by rw [Hrole] at h; cases h)⟩
  isplitl [Hlcm]
  · unfold lcmOwn
    iexists γl, lcm
    iframe Hlcm Hlf
    isplitr; · ipureintro; exact Hln
    isplitr
    · ipureintro; intro t ht; exact key_ok_follower S V _ t Hcp Hterm Hrole (Kln t ht)
    unfold lcmLead; rw [Hrole]; itrivial
  isplitl [Hrqm Hcr0]
  · unfold rdOwn
    iexists γq, rqm
    iframe Hrqm Hqf Hrci
    isplitr; · ipureintro; exact Hqn
    isplitr
    · ipureintro; intro t ht; exact key_ok_follower S V _ t Hcp Hterm Hrole (Kqn t ht)
    isplitr; · unfold rdLead; rw [Hrole]; ipureintro; rfl
    isplitr
    · rw [show (restartP S b c).rd.states = [] from rfl]; iapply (BigSepL.bigSepL_nil).2; iempintro
    isplitr
    · rw [show (restartP S b c).rd.pend = [] from rfl]; iapply (BigSepL.bigSepL_nil).2; iempintro
    isplitl [Hcr0]
    · rw [show (restartP S b c).rd.pend.length + rdCount (restartP S b c).outbox = 0 from rfl]
      iexact Hcr0
    rw [show (restartP S b c).outbox = [] from rfl]; iapply msgsTks_nil
  isplitr; · ipureintro; exact Hmd
  -- (2026-11-30, T2 step 2a) the volatile divergence clause, reset against the restored state
  ihave %HD := HI1r $$ %fp %HfB Hfp
  iapply durWit_reset γ id (restartP S b c) S fp HD HfB Hwfb (by rw [Hterm]; exact Int.le_refl _)
    $$ Hdw0

/-- (stage II helper) Every entry of the bootstrap log is of term `1`: the commit invariant's boot
arm records it, and a commit fact's log starts with the boot log, whose records say so. -/
private theorem boot_terms (E : CoPset) (γ : RaftNames) :
    ↑(raftN γ) ⊆ E → ⊢ raftCommitInv (GF := GF) γ ={E}=∗ ⌜∀ e ∈ γ.reBoot, e.Term' = W64 1⌝ := by
  intro HE
  iintro #Hci
  ihave #Hli := raftCommitInv_log γ $$ Hci
  have HlE : (↑(raftLogN γ) : CoPset) ⊆ E := raftLogN_of HE
  unfold raftLogInv
  iinv Hli with H Hclose
  unfold raftLogInvBody
  icases H with ⟨%l, >Hauth, >Hj, >Htbl, >Hwt, >Hrest⟩
  icases Hj with #Hj
  ihave #Hj' := Hj
  iunfold committedJust at Hj'
  imod Hclose $$ [Hauth Hj Htbl Hwt Hrest] with -
  · inext; iexists l; iframe Hauth Hj Htbl Hwt Hrest
  imodintro
  icases Hj' with (%Ha | ⟨%t, %n, %G, %ldr, #Hq, -, -, -⟩)
  · ipureintro; exact Ha.2.2
  · icases cq_boot γ t n G $$ Hq with %Hb
    icases cq_full γ t n G $$ Hq with ⟨%HwG, #HrG⟩
    icases logRecs_boot_wf γ G HwG $$ HrG with %Hw
    ipureintro; exact (Hw Hb.1).2

/-- (stage II helper) -/
instance committedJust_persistent' (γ : RaftNames) (l : List EntryM) :
    Persistent (committedJust (GF := GF) γ l) := by
  unfold committedJust; infer_instance

variable [CrashGS GF] in
/-- (stage II helper) The bootstrap log is committed, well-formed and has its records. -/
private theorem boot_facts (E : CoPset) (γ : RaftNames) :
    ↑(raftN γ) ⊆ E →
    ⊢ raftCommitInv (GF := GF) γ ={E}=∗
      isCommitted γ γ.reBoot ∗ logRecs γ base0 γ.reBoot ∗
      ⌜PlogWf base0 γ.reBoot ∧ ∀ e ∈ γ.reBoot, e.Term' = W64 1⌝ := by
  intro HE
  iintro #Hci
  imod boot_terms E γ HE $$ Hci with %Hones
  ihave #Hli := raftCommitInv_log γ $$ Hci
  have HlE : (↑(raftLogN γ) : CoPset) ⊆ E := raftLogN_of HE
  unfold raftLogInv
  iinv Hli with H Hclose
  unfold raftLogInvBody
  icases H with ⟨%l, >Hauth, >Hj, >Htbl, >Hwt, >Hrest⟩
  icases (persistent_entails_left (P := ownCommitted (GF := GF) γ l) (Q := isCommitted γ l)
    (by iintro H; iapply ownCommitted_lb $$ H)) $$ Hauth with ⟨Hauth, #Hcl⟩
  icases Hj with #Hj
  ihave #Hj' := Hj
  iunfold committedJust at Hj'
  icases Hj' with (%Ha | ⟨%t, %n, %G, %ldr, #Hq, %HlG, -, -⟩)
  · obtain ⟨Hl, Hwf, -⟩ := Ha
    subst Hl
    have Hlen : (γ.reBoot.length : Int) < 2 ^ 64 := by
      have := PlogWf_range _ _ Hwf; unfold plogLastIndexZ at this; rw [base0_index] at this; omega
    iunfold logRest at Hrest
    icases Hrest with ⟨#Hd, Hrl⟩
    ihave #Hrecs : logRecs γ base0 γ.reBoot $$ []
    · iapply logRecs_boot_intro γ γ.reBoot rfl Hwf Hlen Hones
      unfold entsData
      icases Hd with ⟨%ods, #Hds⟩
      iapply BigSepL.bigSepL_forall_elim
      iintro %k %e Hk
      ipure Hk
      icases entsData_lookup γ γ.reBoot ods k e Hk $$ Hds with ⟨%o, -, #Ho⟩
      unfold entData; iexists o; iexact Ho
    imod Hclose $$ [Hauth Hj Htbl Hwt Hd Hrl] with -
    · inext; iexists γ.reBoot
      iframe Hauth Hj Htbl Hwt
      unfold logRest; iframe Hd Hrl
    imodintro
    iframe Hcl Hrecs
    ipureintro; exact ⟨Hwf, Hones⟩
  · icases cq_boot γ t n G $$ Hq with %Hb
    icases cq_cqAt γ t n G $$ Hq with ⟨%a, %cc, %qq, #Hqa⟩
    icases cqAt_parts γ t n G a cc qq $$ Hqa with ⟨%MH, %Hpq, -, #Hlf, -⟩
    have Hnt := Hpq.1
    icases leadFull_wf γ t G $$ Hlf with ⟨%HG, #HrG⟩
    obtain ⟨Gt, HGt⟩ := Hb.1
    have Hpre : γ.reBoot <+: l := by
      rw [HlG]
      by_cases Hb0 : γ.reBoot = []
      · rw [Hb0]; exact List.nil_prefix
      have Ht2 := Hb.2 Hb0
      have Hn0' := uint_Z_nonneg n
      have Hgt : (γ.reBoot.length : Int) < uint.Z n := by
        refine Int.not_le.mp (fun Hle => ?_)
        by_cases Hn0 : uint.Z n = 0
        · have Hn : n = (base0 : entryID).index' := uint_Z_inj.mp (by rw [base0_index]; exact Hn0)
          rw [Hn, plogTermAt_base] at Hnt
          cases Hnt
          rw [show uint.Z (base0 : entryID).term' = 0 from rfl] at Ht2; omega
        · obtain ⟨e, He, -, Het⟩ := plogTermAt_some_entry _ _ _ _ (PlogWf_wfR _ _ HG.1) Hnt
            (by rw [base0_index]; omega)
          rw [base0_index, ← HGt, List.getElem?_append_left (by omega)] at He
          have := Hones e (List.mem_of_getElem? He)
          rw [← Het, this, show uint.Z (W64 1) = 1 from rfl] at Ht2; omega
      rw [← HGt, List.take_append, List.take_of_length_le (by omega)]
      exact List.prefix_append _ _
    have Hwf : PlogWf base0 γ.reBoot := by
      intro k e Hk
      exact HG.1 k e (by rw [← HGt, List.getElem?_append_left (List.getElem?_eq_some_iff.mp Hk).1]; exact Hk)
    ihave #Hcb := isCommitted_mono γ γ.reBoot l Hpre $$ Hcl
    ihave #Hrecs : logRecs γ base0 γ.reBoot $$ []
    · have Ht : G.take γ.reBoot.length = γ.reBoot := by rw [← HGt]; simp
      rw [← Ht]; iapply logRecs_take γ G _ $$ HrG
    imod Hclose $$ [Hauth Hj Htbl Hwt Hrest] with -
    · inext; iexists l
      iframe Hauth Hj Htbl Hwt Hrest
    imodintro
    iframe Hcb Hrecs
    ipureintro; exact ⟨Hwf, Hones⟩

variable [CrashGS GF] in
/-- **A first start from the bootstrap log** (`StartNode`, I-7): a node that has stored nothing
starts at the cluster's bootstrap state (`bootPState`: term `1`, the bootstrap log committed), which
its first `Ready` writes. -/
theorem raft_start_boot (E : CoPset) (γ : RaftNames) (id : w64) {md : Bool} (x : CrashNames)
    (R : IProp GF) :
    ↑(raftN γ) ⊆ E →
    γ.reDyn.isSome = md →
    ⊢ notCrashed -∗ raftArmed (GF := GF) γ id x -∗
      -- ((hNS H4, 2026-12-07) the accessor given the generation's `notCrashed`, which it gives back,
      -- as `raft_restart`'s: `StartNode`'s update in the crash-aware form)
      (notCrashed -∗ |={E \ ↑(slotN γ id), ∅}=> ownDurGhost γ id RaftState.init ∗
        (ownDurGhost γ id RaftState.init ={∅, E \ ↑(slotN γ id)}=∗ notCrashed ∗ R)) ={E}=∗
      notCrashed ∗ R ∗ ownRaftGhost γ id (bootPState γ.reBoot) md ∗
      -- (2026-11-30, T2 step 2b) the `RawNode`'s view of the last cut state, at `RaftState.init`
      cview γ id CrashNames.d (1 : Qp).half RaftState.init ∗
      ∃ g, genView γ id x 1 g ∗ slotFree γ id g := by
  intro HE Hmd
  have HC : (↑(crashNs γ id) : CoPset) ⊆ E := fun p hp => HE p (crashNs_raftN γ id p hp)
  iintro Hnc Hslot Hacc
  unfold raftArmed
  icases Hslot with ⟨%V, %g, %terms, %wins, %lcm, %rqm, %D, %Hnz, Hxv, Hxg, Hxt, Hxw, Hxl, Hxq, Hxd,
    Hfree, #Hinv, #Hsinv, #Hcinv, #Hrci⟩
  iunfold slotFree at Hfree
  icases Hfree with ⟨%n, Htl, #Hhd⟩
  iunfold slotTail at Htl
  icases Htl with ⟨%γs, %Hγs, Hfr⟩
  have HsE : (↑(slotN γ id) : CoPset) ⊆ E := fun p hp => HE p (slotN_raftN γ id p hp)
  ihave #Hsi := Hsinv
  iunfold slotInv at Hsi
  iinv Hsi with H Hclose
  iunfold slotBody at H
  icases H with ⟨%γs', %E0, %g0, %hd, %Q, %Mq, >%Hγs', >Hsh0, #>Hfr0, #>Hai0, #>Hav, >Hv0, >Hg0, >Hq,
    >%Hok⟩
  rw [Hγs] at Hγs'; cases Hγs'
  imod armed_read (E \ ↑(slotN γ id)) γ id x V g terms wins lcm rqm γs _ _ Hγs
      (crashNs_diff_slot E γ id HC) $$ Hnc Hinv Hxv Hxg Hxt Hxw Hxl Hxq Hv0 Hg0
    with ⟨Hnc, Hxv, Hxg, Hxt, Hxw, Hxl, Hxq, Hv0, Hg0, %Heq, ⟨%γm, %Htm, #Htf⟩,
      ⟨%γw, %Hwn, #Hwf⟩, ⟨%γl, %Hln, #Hlf⟩, ⟨%γq, %Hqn, #Hqf⟩⟩
  obtain ⟨HV, Hgg⟩ := Heq
  subst Hgg
  icombine Hq Hfr gives %HMq
  have HMq' : Mq !! (g, n) = some SlotEnt.free := HMq
  icases slotHeadW_lookup γ id γs g n Mq Hγs $$ Hq Hhd with ⟨Hq, %Hh⟩
  obtain ⟨HQ, -⟩ := Hok.1.free_head HMq' Hh
  subst HQ
  rw [virtL_nil] at HV
  subst HV
  ihave Hvirt : cview γ id CrashNames.v (1 : Qp).half V $$ [Hxv]
  · unfold cview; iexists x; iframe Hinv Hxv
  ihave Hterms : cview γ id CrashNames.t (1 : Qp).half terms $$ [Hxt]
  · unfold cview; iexists x; iframe Hinv Hxt
  ihave Hwins : cview γ id CrashNames.w (1 : Qp).half wins $$ [Hxw]
  · unfold cview; iexists x; iframe Hinv Hxw
  ihave Hlcm : cview γ id CrashNames.l (1 : Qp).half lcm $$ [Hxl]
  · unfold cview; iexists x; iframe Hinv Hxl
  ihave Hrqm : cview γ id CrashNames.q (1 : Qp).half rqm $$ [Hxq]
  · unfold cview; iexists x; iframe Hinv Hxq
  -- the durable half, through the accessor (the client's update: `StartNode`'s), while the slot
  -- is open
  imod Hacc $$ Hnc with ⟨Hdur, Hcl⟩
  -- (2026-11-30, T2 step 2b) the last cut state, `RaftState.init`
  imod dview_start γ id x D RaftState.init $$ Hinv Hxd with ⟨Hdw0, Hdr⟩
  unfold ownDurGhost
  icases Hdur with ⟨%E1, Hsh1, #Hdp, #Hsinv1⟩
  icases durShares_agree γ id _ _ V E1 $$ Hsh0 Hsh1 with ⟨Hsh0, Hsh1, %HE1⟩
  subst HE1
  -- the leader-side keys: entered campaigns' terms
  icases keys_camps γ id _ V (fun t (x : TermRec) => iprop(t ↪[γm]□ x)) terms $$ [$Hsh1 $Htf]
    with ⟨Hsh1, %Ktm⟩
  icases keys_camps γ id _ V (fun t (x : GSet w64) => iprop(t ↪[γw]□ x)) wins $$ [$Hsh1 $Hwf]
    with ⟨Hsh1, %Kwn⟩
  icases keys_camps γ id _ V (fun t (x : GName) => iprop(t ↪[γl]□ x)) lcm $$ [$Hsh1 $Hlf]
    with ⟨Hsh1, %Kln⟩
  icases keys_camps γ id _ V (fun t (x : GName) => iprop(t ↪[γq]□ x)) rqm $$ [$Hsh1 $Hqf]
    with ⟨Hsh1, %Kqn⟩
  imod Hcl $$ [Hsh1] with ⟨Hnc, HR⟩
  · iexists V; iframe Hsh1 Hdp Hsinv1
  imod Hclose $$ [Hsh0 Hv0 Hg0 Hq] with -
  · inext
    unfold slotBody
    iexists γs, V, g, hd, ([] : List RaftBatch), Mq
    iframe Hsh0 Hfr0 Hai0 Hav Hv0 Hg0 Hq
    ipureintro; exact ⟨Hγs, Hok⟩
  -- the initial state's durable invariants: every promise at term `0`
  ihave #Hdp' := Hdp
  iunfold durPers at Hdp'
  icases Hdp' with ⟨%kd, %fp0, %Hp, -, -, -, #Hvl, #Hhs, -, -, -, -, -⟩
  obtain ⟨Hvh, Hak, Hcp, Hev, Hfull0, -, -, -, -⟩ := Hp
  have Hfp0 : fp0 = [] := by
    have := Hfull0.1
    rw [show uint.Z RaftState.init.base.index' = 0 from rfl] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst Hfp0
  have Hi0 : uint.Z RaftState.init.term = 0 := rfl
  -- the bootstrap log
  imod boot_facts E γ HE $$ Hcinv with ⟨#Hcb, #Hrb, %Hbt⟩
  obtain ⟨Hwfb, Hones⟩ := Hbt
  have Hlenb : (γ.reBoot.length : Int) < 2 ^ 64 := by
    have := PlogWf_range _ _ Hwfb; unfold plogLastIndexZ at this; rw [base0_index] at this; omega
  have HWL : uint.Z (W64 (γ.reBoot.length : Int)) = γ.reBoot.length := uint_Z_W64 _ (by omega) Hlenb
  imod rdCred_zero (GF := GF) γ with Hcr0
  have Hterm : (bootPState γ.reBoot).term = W64 1 := rfl
  have Hrole : (bootPState γ.reBoot).role = .follower := rfl
  have Hbase : (bootPState γ.reBoot).base = base0 := rfl
  have Hlog : (bootPState γ.reBoot).log = γ.reBoot := rfl
  have Hcommit : (bootPState γ.reBoot).commit = W64 (γ.reBoot.length : Int) := rfl
  have Hvote : (bootPState γ.reBoot).vote = W64 0 := rfl
  have H1 : uint.Z (W64 1) = 1 := rfl
  have Hkey : ∀ t, (V.camps !! t).isSome →
      uint.Z t < uint.Z (bootPState γ.reBoot).term ∨
        (t = (bootPState γ.reBoot).term ∧ (bootPState γ.reBoot).role ≠ .candidate) := by
    intro t ht; left; have := Hcp t ht; rw [Hi0] at this; rw [Hterm, H1]; omega
  imodintro
  iframe Hnc HR
  isplitr [Hxg Hfr Hdr]
  rotate_left
  · iframe Hdr
    iexists g
    isplitl [Hxg]
    · unfold genView; iframe Hinv Hxg
    · unfold slotFree slotTail; iexists n; iframe Hhd; iexists γs; iframe Hfr; ipureintro; exact Hγs
  unfold ownRaftGhost
  iexists γs, V, [], none
  simp only [virt_nil]
  isplitr; · ipureintro; exact Hγs
  isplitr; · iexact Hsinv
  isplitl [Hvirt]; · iexact Hvirt
  isplitr; · unfold promsJust; iapply (BigSepL.bigSepL_nil).2; iempintro
  isplitr; · ipureintro; exact PromsFresh_nil V
  isplitr; · ipureintro; exact Hnz
  isplitr
  · ipureintro
    unfold VoteHistOk; rw [Hterm, Hvote]
    refine ⟨fun t ht => ?_, ?_⟩
    · have := Hvh.1 t ht; rw [Hi0] at this; rw [H1]; omega
    · simp only [↓reduceIte]
      cases h : V.voted !! W64 1 with
      | none => rfl
      | some _ => have := Hvh.1 (W64 1) (by rw [h]; rfl); rw [Hi0, H1] at this; omega
  isplitr
  · rw [show (bootPState γ.reBoot).outbox = [] from rfl]
    iapply (BigSepL.bigSepL_nil).2; iempintro
  isplitr
  · rw [show (bootPState γ.reBoot).votes = ∅ from rfl, granted_empty]
    iapply (BigSepM.bigSepM_empty).2; iempintro
  isplitr; · unfold leaderWit; rw [Hrole]; itrivial
  isplitl [Hterms Hwins]
  · unfold ownLogGhost
    iexists γm, terms, [], γw, wins
    iframe Hterms Hwins Htf Hwf Hcinv
    isplitr; · ipureintro; exact Htm
    isplitr; · ipureintro; intro t ht; exact Hkey t (Ktm t ht)
    isplitr; · unfold leadLogOwn; rw [Hrole]; itrivial
    isplitr
    · ipureintro; intro k hk; have := Hak k hk; rw [Hi0] at this; rw [Hterm, H1]; omega
    isplitr
    · unfold acksOk; rw [Hrole]
      iapply (BigSepM.bigSepM_forall (Φ := fun k (_ : Unit) => ackOk (GF := GF) γ (bootPState γ.reBoot) k)).2
      iintro %k %u %hk
      unfold ackOk
      iintro %Hc
      exfalso
      have := Hak k (by rw [show V.acks !! k = some u from hk]; rfl)
      rw [Hi0, Hc.1, Hterm, H1] at this; omega
    isplitr
    · ipureintro; unfold LogOk plogLastIndexZ; rw [Hbase, Hlog, Hcommit, base0_index, HWL]
      exact ⟨PlogWf_wfR _ _ Hwfb, Int.natCast_nonneg _, by omega⟩
    isplitr; · rw [Hbase, Hlog]; iexact Hrb
    isplitr; · unfold matchedOk; rw [Hrole]; itrivial
    isplitr
    · unfold commitIn
      isplitr
      · unfold commitJ; ileft; ipureintro
        rw [Hlog, Hcommit, HWL, List.nil_append]; exact ⟨Int.le_refl _, rfl⟩
      · unfold dynOn
        iright; unfold witsB; iintro %k %Hk %Hb; exfalso
        have := Hk.2
        rw [Hcommit, HWL] at this
        simp at this
        omega
    isplitr; · rw [Hbase]; unfold baseOk; ileft; ipureintro; rfl
    isplitr
    · ipureintro
      rw [Hlog, Hbase]
      refine ⟨FullOk_base0, Hwfb, ?_⟩
      intro j x Hx
      rw [List.nil_append] at Hx
      refine ⟨?_, fun h => by rw [Hrole] at h; cases h⟩
      rw [Hterm, H1]
      have := uint_Z_nonneg j
      by_cases Hj0 : uint.Z j = 0
      · have Hj : j = base0.index' := uint_Z_inj.mp (by rw [base0_index]; exact Hj0)
        subst Hj
        rw [plogTermAt_base] at Hx
        cases Hx
        rw [show uint.Z (base0 : entryID).term' = 0 from rfl]; omega
      · obtain ⟨e, He, -, Hxt⟩ := plogTermAt_some_entry _ _ _ _ (PlogWf_wfR _ _ Hwfb) Hx
          (by rw [base0_index]; omega)
        rw [← Hxt, Hones e (List.mem_of_getElem? He), H1]; omega
    isplitr; · unfold logRecs; iapply (BigSepL.bigSepL_nil).2; iempintro
    isplitr
    · ipureintro; intro T hT; have := Hcp T hT; rw [Hi0] at this; rw [Hterm, H1]; omega
    isplitr; · unfold campOwn; rw [Hrole]; itrivial
    isplitr
    · iapply campLink_none
      exact Option.not_isSome_iff_eq_none.mp (fun h => by
        have := Hcp _ h; rw [Hi0, Hterm, H1] at this; omega)
    isplitr
    · unfold vlogsOk
      iapply BigSepM.bigSepM_impl $$ Hvl
      imodintro
      iintro %k %x %_ ⟨%Hx, #Hr⟩
      iframe Hr
      ipureintro; rw [Hi0] at Hx; rw [Hterm, H1]; omega
    isplitr
    · unfold histsOk
      rw [Hlog, List.nil_append]
      iapply BigSepM.bigSepM_impl $$ Hhs
      imodintro
      iintro %k %u %_ #Hh
      rw [List.nil_append]
      iapply hist_mono γ γ.reBoot k.1 k.2 (bndD RaftState.init kd) (bnd (bootPState γ.reBoot) none)
        (by unfold bnd bndD; rw [Hterm, H1, Hi0]; split <;> omega)
      iapply hist_keep γ _ γ.reBoot k.1 k.2 _ ?_ $$ Hh
      intro j Hj Hs
      exfalso
      have Hn : plogTermAt base0 RaftState.init.ents j = none := by
        unfold plogTermAt
        rw [base0_index]
        simp only [show ¬ (uint.Z j < 0) by omega, show ¬ (uint.Z j = 0) by omega, ↓reduceIte]
        rfl
      rw [Hn] at Hs; cases Hs
    isplitr; · ipureintro; exact Hwn
    isplitr; · ipureintro; intro t ht; exact Hkey t (Kwn t ht)
    isplitr; · unfold klOk; ipureintro; rw [Hrole]; decide
    isplitr; · ipureintro; exact EvsOk_mono _ _ V (by rw [Hi0, Hterm, H1]; omega) Hev
    isplitr
    · unfold cprefix; rw [Hlog, Hcommit, HWL]
      simp only [Int.toNat_natCast, List.nil_append, List.take_length]; iexact Hcb
    isplitr
    · ipureintro
      unfold LeadAcksOk
      exact ⟨fun h => (by rw [Hrole] at h; cases h), fun h => (by rw [Hrole] at h; cases h)⟩
    · unfold bootIn; ileft; ipureintro
      exact ⟨by rw [Hlog]; exact List.prefix_refl _, fun _ => by rw [Hcommit, HWL]; exact Int.le_refl _⟩
  isplitr; · ipureintro; intro _ h; exact Hnz h.symm
  isplitr; · ipureintro; intro _; rfl
  isplitr
  · ipureintro
    unfold RoleOk
    exact ⟨fun h => absurd Hrole h, fun h => (by rw [Hrole] at h; cases h)⟩
  isplitl [Hlcm]
  · unfold lcmOwn
    iexists γl, lcm
    iframe Hlcm Hlf
    isplitr; · ipureintro; exact Hln
    isplitr; · ipureintro; intro t ht; exact Hkey t (Kln t ht)
    unfold lcmLead; rw [Hrole]; itrivial
  isplitl [Hrqm Hcr0]
  · unfold rdOwn
    iexists γq, rqm
    iframe Hrqm Hqf Hrci
    isplitr; · ipureintro; exact Hqn
    isplitr; · ipureintro; intro t ht; exact Hkey t (Kqn t ht)
    isplitr; · unfold rdLead; rw [Hrole]; ipureintro; rfl
    isplitr
    · rw [show (bootPState γ.reBoot).rd.states = [] from rfl]
      iapply (BigSepL.bigSepL_nil).2; iempintro
    isplitr
    · rw [show (bootPState γ.reBoot).rd.pend = [] from rfl]
      iapply (BigSepL.bigSepL_nil).2; iempintro
    isplitl [Hcr0]
    · rw [show (bootPState γ.reBoot).rd.pend.length + rdCount (bootPState γ.reBoot).outbox = 0
        from rfl]
      iexact Hcr0
    rw [show (bootPState γ.reBoot).outbox = [] from rfl]; iapply msgsTks_nil
  isplitr; · ipureintro; exact Hmd
  -- (2026-11-30, T2 step 2a; step 2b) the volatile divergence clause, against `RaftState.init`
  iapply durWit_boot γ id (bootPState γ.reBoot) Hbase Hlog (by rw [Hlog]; exact Hwfb) $$ Hdw0

variable [CrashGS GF] in
/-- **The slot moved to the next generation** (a stop's and a crash's): the virtual maps reset to
the entered ones, the generation bumped, the next generation's queue free -- so that a batch cut in
the old generation and not entered can no longer be. -/
theorem slot_bump (E : CoPset) (γ : RaftNames) (id : w64) (γs : SlotNames) (V : DurMaps) (g : Nat) :
    γ.reSlot !! id = some γs → ↑(slotN γ id) ⊆ E →
    ⊢ slotInv (GF := GF) γ id -∗ ghostVar γs.1 (1 : Qp).half V -∗ ghostVar γs.2.2 (1 : Qp).half g ={E}=∗
      ∃ E0 : DurMaps, ghostVar γs.1 (1 : Qp).half E0 ∗ ghostVar γs.2.2 (1 : Qp).half (g + 1) ∗
        slotFree γ id (g + 1) := by
  intro Hsname HsE
  iintro #Hslot Hvirt Hgen
  unfold slotInv
  iinv Hslot with H Hclose
  unfold slotBody
  icases H with ⟨%γs', %E0, %g0, %hd, %Q, %Mq, >%Hγs', >Hsh, #>Hfr, #>Hai, -, >Hv', >Hg', >Hq,
    >%Hok⟩
  rw [Hsname] at Hγs'; cases Hγs'
  ihave %Hgg := ghostVar_agree _ _ _ _ _ $$ Hgen Hg'
  subst Hgg
  imod ghostVar_update_halves E0 γs.1 _ _ $$ Hvirt Hv' with ⟨Hvirt, Hv'⟩
  imod ghostVar_update_halves (g + 1) γs.2.2 _ _ $$ Hgen Hg' with ⟨Hgen, Hg'⟩
  obtain ⟨Hfresh, Hok'⟩ := Hok.1.bump
  imod ghost_map_insert (g + 1, 0) SlotEnt.free (by exact Hfresh) $$ Hq with ⟨Hq, Hfree⟩
  imod Hclose $$ [Hsh Hv' Hg' Hq] with -
  · inext
    iexists γs, E0, g + 1, 0, ([] : List RaftBatch), Mq.insert (g + 1, 0) SlotEnt.free
    rw [virtL_nil]
    isplitr; · ipureintro; exact Hsname
    isplitl [Hsh]; · iexact Hsh
    isplitr; · iexact Hfr
    isplitr; · iexact Hai
    isplitr; · imodintro; iintro -; iexact Hai
    isplitl [Hv']; · iexact Hv'
    isplitl [Hg']; · iexact Hg'
    isplitl [Hq]; · iexact Hq
    ipureintro; exact ⟨Hok', trivial⟩
  imodintro
  iexists E0
  iframe Hvirt Hgen
  unfold slotFree slotTail slotHeadW
  iexists 0
  isplitl [Hfree]
  · iexists γs; iframe Hfree; ipureintro; exact Hsname
  ileft; ipureintro; rfl

variable [CrashGS GF] in
variable [CrashGS GF] in
/-- **A stop** (R8; review 1's N6: the read credits and proposal tickets the volatile half holds
are dropped; 2026-11-21, the crash invariant): the volatile half and the whole generation (the
client's and `run`'s shares of its view) give back the armed vacancy, the pieces staying in the
arm's crash invariant -- the virtual maps reset to the entered ones, the generation bumped
(`slot_bump`). With the generation running (`notCrashed`): the views' names are the arm's.
(2026-11-30, T2 step 2b) With the `RawNode`'s view of the last cut state, which joins the volatile
half's into the arm's variable. -/
theorem raft_stop (E : CoPset) (γ : RaftNames) (id : w64) (s : PState) {md : Bool} (x : CrashNames)
    (g : Nat) :
    ↑(raftN γ) ⊆ E →
    ⊢ notCrashed -∗ genView (GF := GF) γ id x 1 g -∗ ownRaftGhost γ id s md -∗
      (∃ D : RaftState, cview γ id CrashNames.d (1 : Qp).half D) ={E}=∗
      notCrashed ∗ raftArmed γ id x := by
  intro HE
  have HsE : (↑(slotN γ id) : CoPset) ⊆ E := fun p hp => HE p (slotN_raftN γ id p hp)
  have HC : (↑(crashNs γ id) : CoPset) ⊆ E := fun p hp => HE p (crashNs_raftN γ id p hp)
  unfold genView
  iintro Hnc ⟨#Hinv, Hgv⟩ Hg ⟨%Dr, Hdr⟩
  unfold ownRaftGhost
  icases Hg with ⟨%γs, %V, %πc, %kl, %Hsname, #Hslot, Hvirt, -, -, %Hidnz, -, -, -, -, Hlg, -, -, -,
    Hlcm, Hrd, -, Hdw⟩
  -- (2026-11-30, T2 step 2b) the last cut state's two views, joined into the arm's variable
  unfold durWit
  icases Hdw with ⟨%D0, Hdw, -, -⟩
  imod dview_join E γ id x D0 Dr HC $$ Hnc Hinv Hdw Hdr with ⟨Hnc, %Dj, Hxd⟩
  unfold ownLogGhost
  icases Hlg with ⟨%γm, %terms, %fp, %γw, %wins, %Htname, Hterms, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, %Hwname, Hwins, -, -, -, -, #Hcinv, -⟩
  unfold lcmOwn
  icases Hlcm with ⟨%γl, %lcm, %Hγl, Hlcma, -, -, -⟩
  unfold rdOwn
  icases Hrd with ⟨%γq, %rqm, %Hγq, Hrqa, -, -, -, -, -, -, #Hrci, -⟩
  -- the views are the arm's (two live arms of one id would hold two term-map authorities)
  unfold cview
  icases Hvirt with ⟨%x1, #Hi1, Hvirt⟩
  icases Hterms with ⟨%x2, #Hi2, Hterms⟩
  icases Hwins with ⟨%x3, #Hi3, Hwins⟩
  icases Hlcma with ⟨%x4, #Hi4, Hlcma⟩
  icases Hrqa with ⟨%x5, #Hi5, Hrqa⟩
  imod nodeCrashInv_agree E γ id x x1 HC $$ Hnc Hinv Hi1 with ⟨Hnc, %H1⟩
  imod nodeCrashInv_agree E γ id x x2 HC $$ Hnc Hinv Hi2 with ⟨Hnc, %H2⟩
  imod nodeCrashInv_agree E γ id x x3 HC $$ Hnc Hinv Hi3 with ⟨Hnc, %H3⟩
  imod nodeCrashInv_agree E γ id x x4 HC $$ Hnc Hinv Hi4 with ⟨Hnc, %H4⟩
  imod nodeCrashInv_agree E γ id x x5 HC $$ Hnc Hinv Hi5 with ⟨Hnc, %H5⟩
  subst H1 H2 H3 H4 H5
  -- the arm's pieces: the slot moved to the next generation, the views with it
  imod nodeCrashInv_acc E γ id x iprop(∃ E0 : DurMaps, ghostVar x.v (1 : Qp).half E0 ∗
      ghostVar x.g (1 : Qp).half (g + 1) ∗ slotFree γ id (g + 1)) HC
      $$ Hnc Hinv [Hvirt Hgv] with ⟨Hnc, %E0, Hvirt, Hgv, Hfree⟩
  · iintro Hcl
    unfold crashLeft slotLive
    icases Hcl with ⟨%γs', %V1, %g1, %Hs', Hxv, Hsv, Hxg, ⟨%γs'', %Hs'', Hl1⟩, Ht, Hw, Hl, Hq⟩
    rw [Hsname] at Hs'; cases Hs'
    rw [Hsname] at Hs''; cases Hs''
    icases ghostVar_agree _ _ _ _ _ $$ Hvirt Hxv with %HV1
    icases ghostVar_agree _ _ _ _ _ $$ Hgv Hxg with %Hg1
    subst HV1 Hg1
    imod slot_bump (E \ ↑(crashN γ id x)) γ id γs V g Hsname
        (fun p hp => crashNs_diff_sub E γ id x p (slotN_diff_crash E γ id HsE p hp)) $$ Hslot Hsv Hl1
      with ⟨%E0, Hsv, Hl1, Hfree⟩
    imod ghostVar_update_halves E0 x.v _ _ $$ Hvirt Hxv with ⟨Hvirt, Hxv⟩
    imod ghostVar_update_halves (g + 1) x.g _ _ $$ Hgv Hxg with ⟨Hgv, Hxg⟩
    imodintro
    isplitl [Hxv Hsv Hxg Hl1 Ht Hw Hl Hq]
    · iexists γs, E0, g + 1
      isplitr; · ipureintro; exact Hsname
      isplitl [Hxv]; · iexact Hxv
      isplitl [Hsv]; · iexact Hsv
      isplitl [Hxg]; · iexact Hxg
      isplitl [Hl1]; · iexists γs; iframe Hl1; ipureintro; exact Hsname
      iframe Ht Hw Hl Hq
    iexists E0
    isplitl [Hvirt]; · iexact Hvirt
    isplitl [Hgv]; · iexact Hgv
    iexact Hfree
  imodintro
  iframe Hnc
  unfold raftArmed
  iexists E0, g + 1, terms, wins, lcm, rqm, Dj
  isplitr; · ipureintro; exact Hidnz
  iframe Hvirt Hgv Hterms Hwins Hlcma Hrqa Hxd Hfree Hinv Hslot Hcinv Hrci

variable [CrashGS GF] in
/-- **Arming a vacant slot** (2026-11-21, `nodeVacant_arm`): its six timeless pieces go into a fresh
arm's crash invariant, the node keeping their views (the armed vacancy) and the crash token. -/
theorem raft_arm (E : CoPset) (γ : RaftNames) (id : w64) :
    ⊢ raftIdSlot (GF := GF) γ id ={E}=∗ ∃ x, raftArmed γ id x ∗ raftCrashTok γ id x := by
  iintro Hslot
  unfold raftIdSlot
  icases Hslot with ⟨%γs, %V, %g, %Hγs, %Hnz, Hvirt, Hlive, Hfree, #Hsinv, #Hcinv, #Hrci,
    ⟨%γm, %terms, %Htm, Hterms, #Htf⟩, ⟨%γw, %wins, %Hwn, Hwins, #Hwf⟩,
    ⟨%γl, %lcm, %Hln, Hlcm, #Hlf⟩, ⟨%γq, %rqm, %Hqn, Hrqm, #Hqf⟩⟩
  imod ghostVar_alloc (GF := GF) V with ⟨%xv, Hxv⟩
  imod ghostVar_alloc (GF := GF) g with ⟨%xg, Hxg⟩
  imod ghostVar_alloc (GF := GF) terms with ⟨%xt, Hxt⟩
  imod ghostVar_alloc (GF := GF) wins with ⟨%xw, Hxw⟩
  imod ghostVar_alloc (GF := GF) lcm with ⟨%xl, Hxl⟩
  imod ghostVar_alloc (GF := GF) rqm with ⟨%xq, Hxq⟩
  imod dghostVar_alloc (GF := GF) () with ⟨%xk, Htok⟩
  imod ghostVar_alloc (GF := GF) RaftState.init with ⟨%xd, Hxd⟩
  icases (ghostVar_split_half xv 1 V).1 $$ Hxv with ⟨Hxv, Hxv'⟩
  icases (ghostVar_split_half xg 1 g).1 $$ Hxg with ⟨Hxg, Hxg'⟩
  icases (ghostVar_split_half xt 1 terms).1 $$ Hxt with ⟨Hxt, Hxt'⟩
  icases (ghostVar_split_half xw 1 wins).1 $$ Hxw with ⟨Hxw, Hxw'⟩
  icases (ghostVar_split_half xl 1 lcm).1 $$ Hxl with ⟨Hxl, Hxl'⟩
  icases (ghostVar_split_half xq 1 rqm).1 $$ Hxq with ⟨Hxq, Hxq'⟩
  imod inv_alloc (crashN γ id ⟨xv, xg, xt, xw, xl, xq, xk, xd⟩) E
      iprop(crashLeft γ id ⟨xv, xg, xt, xw, xl, xq, xk, xd⟩ ∨
        (crashed ∗ dghostVar (⟨xv, xg, xt, xw, xl, xq, xk, xd⟩ : CrashNames).tok (DFrac.own 1) ()))
    $$ [Hxv' Hvirt Hxg' Hlive Hxt' Hterms Hxw' Hwins Hxl' Hlcm Hxq' Hrqm] with #Hinv
  · inext
    ileft
    unfold crashLeft leadPiece
    iexists γs, V, g
    isplitr; · ipureintro; exact Hγs
    isplitl [Hxv']; · iexact Hxv'
    isplitl [Hvirt]; · iexact Hvirt
    isplitl [Hxg']; · iexact Hxg'
    isplitl [Hlive]; · iexact Hlive
    isplitl [Hxt' Hterms]; · iexists terms, γm; iframe Hxt' Hterms Htf; ipureintro; exact Htm
    isplitl [Hxw' Hwins]; · iexists wins, γw; iframe Hxw' Hwins Hwf; ipureintro; exact Hwn
    isplitl [Hxl' Hlcm]; · iexists lcm, γl; iframe Hxl' Hlcm Hlf; ipureintro; exact Hln
    iexists rqm, γq; iframe Hxq' Hrqm Hqf; ipureintro; exact Hqn
  imodintro
  iexists ⟨xv, xg, xt, xw, xl, xq, xk, xd⟩
  isplitl [Hxv Hxg Hxt Hxw Hxl Hxq Hxd Hfree]
  · unfold raftArmed
    iexists V, g, terms, wins, lcm, rqm, RaftState.init
    isplitr; · ipureintro; exact Hnz
    iframe Hxv Hxg Hxt Hxw Hxl Hxq Hxd Hfree Hsinv Hcinv Hrci
    unfold nodeCrashInv; iexact Hinv
  unfold raftCrashTok
  iframe Htok Hsinv Hcinv Hrci
  isplitr; · unfold nodeCrashInv; iexact Hinv
  ipureintro; exact Hnz

variable [CrashGS GF] in
/-- **A crash** (2026-11-21, `nodeCrash`): the dead generation's `crashed` and the arm's token take
the pieces out of the arm's crash invariant (which keeps `crashed` and the token) and give the
vacant slot back, at the next generation (`slot_bump`, as a stop). -/
theorem raft_crash (E : CoPset) (γ : RaftNames) (id : w64) (x : CrashNames) :
    ↑(raftN γ) ⊆ E →
    ⊢ crashed -∗ raftCrashTok (GF := GF) γ id x ={E}=∗ raftIdSlot γ id := by
  intro HE
  have HsE : (↑(slotN γ id) : CoPset) ⊆ E := fun p hp => HE p (slotN_raftN γ id p hp)
  have HC : (↑(crashN γ id x) : CoPset) ⊆ E :=
    fun p hp => HE p (crashNs_raftN γ id p (crashN_sub γ id x p hp))
  iintro #Hc Htok
  unfold raftCrashTok
  icases Htok with ⟨Htok, #Hinv, #Hslot, #Hcinv, #Hrci, %Hnz⟩
  unfold nodeCrashInv
  imod inv_acc (E := E) HC $$ Hinv with ⟨Hi, Hclose⟩
  icases Hi with (>Hcl | ⟨-, >Htok'⟩)
  rotate_left
  · iexfalso
    ihave %Hv := dghostVar_valid_2 x.tok () (DFrac.own 1) () (DFrac.own 1) $$ Htok Htok'
    exact absurd Hv.1 (dfrac_own_one_op_invalid _)
  imod Hclose $$ [Htok] with -
  · inext; iright; iframe Hc Htok
  unfold crashLeft slotLive leadPiece
  icases Hcl with ⟨%γs, %V, %g, %Hs, -, Hsv, -, ⟨%γs', %Hs', Hl1⟩,
    ⟨%terms, %γm, %Htm, -, Hterms, #Htf⟩, ⟨%wins, %γw, %Hwn, -, Hwins, #Hwf⟩,
    ⟨%lcm, %γl, %Hln, -, Hlcm, #Hlf⟩, ⟨%rqm, %γq, %Hqn, -, Hrqm, #Hqf⟩⟩
  rw [Hs] at Hs'; cases Hs'
  imod slot_bump E γ id γs V g Hs HsE $$ Hslot Hsv Hl1 with ⟨%E0, Hsv, Hl1, Hfree⟩
  imodintro
  unfold raftIdSlot
  iexists γs, E0, g + 1
  isplitr; · ipureintro; exact Hs
  isplitr; · ipureintro; exact Hnz
  isplitl [Hsv]; · iexact Hsv
  isplitl [Hl1]; · unfold slotLive; iexists γs; iframe Hl1; ipureintro; exact Hs
  isplitl [Hfree]; · iexact Hfree
  iframe Hslot Hcinv Hrci
  isplitl [Hterms]; · iexists γm, terms; iframe Hterms Htf; ipureintro; exact Htm
  isplitl [Hwins]; · iexists γw, wins; iframe Hwins Hwf; ipureintro; exact Hwn
  isplitl [Hlcm]; · iexists γl, lcm; iframe Hlcm Hlf; ipureintro; exact Hln
  iexists γq, rqm; iframe Hrqm Hqf; ipureintro; exact Hqn

variable [CrashGS GF] in
/-- **A crash that enters the queue's head** (2026-11-27, B2; `raft_crash_enter`'s first half): the
dead generation's `crashed` and the arm's token, with a share of the generation's view (at the
batch's generation `g`) and the batch cut in it, enter the batch (as `raft_enter`, the generation checked against the slot's
`slotLive` in the arm's crash invariant, which the token keeps live), keeping the token: a client
whose storage kept a prefix of the queue enters it batch by batch, then `raft_crash`. -/
theorem raft_crash_enterQ (E : CoPset) (γ : RaftNames) (id : w64) (S : RaftState) (x : CrashNames)
    (q : Qp) (g n : Nat) (S' : RaftState) (W : DurMaps) :
    ↑(raftN γ) ⊆ E →
    ⊢ crashed -∗ raftCrashTok (GF := GF) γ id x -∗ ownDurGhost γ id S -∗ genView γ id x q g -∗
      pendBatchAt γ id g n S' W -∗ slotHeadW γ id g n ={E}=∗
      raftCrashTok γ id x ∗ ownDurGhost γ id S' ∗ genView γ id x q g ∗ slotHeadW γ id g (n + 1) := by
  intro HE
  have HC : (↑(crashN γ id x) : CoPset) ⊆ E :=
    fun p hp => HE p (crashNs_raftN γ id p (crashN_sub γ id x p hp))
  -- the slot's and the log's namespaces are outside the crash invariant's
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
  iintro #Hc Htok Hdur Hgv Hpend #Hhd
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
  -- enter, the generation checked against the slot's (`slotLive`, from the crash invariant)
  imod raft_enter_core (E \ ↑(crashN γ id x)) γ id S g n S' W (slotLive γ id 1 g) HsE HlE
      (fun γs' g0 Hγs' => by
        unfold slotLive
        iintro ⟨%γs'', %Hs'', Hl⟩ Hg0
        rw [Hγs'] at Hs''; cases Hs''
        icases ghostVar_agree _ _ _ _ _ $$ Hl Hg0 with %Hgg
        imodintro
        iframe Hg0
        isplitl [Hl]
        · iexists γs'; iframe Hl; ipureintro; exact Hγs'
        ipureintro; exact Hgg)
    $$ Hl1 Hdur Hpend Hhd with ⟨Hl1, Hdur, #Hhd', -⟩
  imod Hclose $$ [Hxv Hsv Hxg Hl1 Hlt Hlw Hll Hlq] with -
  · inext; ileft
    iunfold crashLeft
    iexists γs, V, g
    isplitr; · ipureintro; exact Hs
    iframe Hxv Hsv Hxg Hl1 Hlt Hlw Hll Hlq
  imodintro
  iframe Hdur Hhd'
  isplitl [Htok]
  · iframe Htok Hslot Hcinv Hrci
    isplitr; · iexact Hinv
    ipureintro; exact Hnz
  iframe Hgi Hgv

variable [CrashGS GF] in
/-- **A crash that enters the pending batch** (2026-11-22, `readyCrashEnter`): `raft_crash_enterQ`
on the generation's one batch, then the vacant slot given back (`raft_crash`). A client whose
storage kept the batch's state after the crash restarts from it. -/
theorem raft_crash_enter (E : CoPset) (γ : RaftNames) (id : w64) (S : RaftState) (x : CrashNames)
    (q : Qp) (g : Nat) (S' : RaftState) (W : DurMaps) :
    ↑(raftN γ) ⊆ E →
    ⊢ crashed -∗ raftCrashTok (GF := GF) γ id x -∗ ownDurGhost γ id S -∗ genView γ id x q g -∗
      pendBatch γ id g S' W ={E}=∗ ownDurGhost γ id S' ∗ raftIdSlot γ id := by
  intro HE
  iintro #Hc Htok Hdur Hgv Hpend
  unfold pendBatch
  icases Hpend with ⟨%n, Hpa, #Hhd, -⟩
  imod raft_crash_enterQ E γ id S x q g n S' W HE $$ Hc Htok Hdur Hgv Hpa Hhd
    with ⟨Htok, Hdur, -, -⟩
  imod raft_crash E γ id x HE $$ Hc Htok with Hslot'
  imodintro
  iframe Hdur Hslot'

variable [CrashGS GF] in
/-- (2026-11-30, #66/#67 S0) **The pending promises minted at the vacancy**: with no node of `id`
running (`raftIdSlot`: the generation's queue free), the durable half with promises pending
(`ownDurGhostR`, `durPersR`'s `πp`: campaign records and votes) becomes the standard one
(`ownDurGhost`): `πp` minted in the promise authorities from their justifications (`mint_list`, the
vote through the vote table), the entered maps and the virtual maps (the slot's and the vacancy's
halves) moved to `virt E πp`, whose acknowledgements are `E`'s. What the crash cut at a write point
with the term and vote (`readyEnterAtI_crashCut`) does after `raft_crash`. -/
theorem raft_vacant_mint (E : CoPset) (γ : RaftNames) (id : w64) (S : RaftState) :
    ↑(raftN γ) ⊆ E →
    ⊢ raftIdSlot (GF := GF) γ id -∗ ownDurGhostR γ id S ={E}=∗ raftIdSlot γ id ∗ ownDurGhost γ id S := by
  intro HE
  have HsE : (↑(slotN γ id) : CoPset) ⊆ E := fun p hp => HE p (slotN_raftN γ id p hp)
  have HlE : (↑(raftLogN γ) : CoPset) ⊆ E \ ↑(slotN γ id) := by
    intro p hp
    rw [Iris.Std.LawfulSet.mem_diff]
    refine ⟨raftLogN_of HE p hp, fun h => ?_⟩
    have h1 := nclose_subseteq (raftN γ .@ "slot") id p h
    exact ndot_ne_disjoint (raftN γ) (show "log" ≠ "slot" by decide) p ⟨hp, h1⟩
  iintro Hslot Hdur
  unfold raftIdSlot
  icases Hslot with ⟨%γs, %V, %g, %Hγs, %Hnz, Hv, Hlive, Hfree, #Hsinv, #Hci, #Hrci, Ht, Hw, Hl, Hq'⟩
  iunfold slotFree at Hfree
  icases Hfree with ⟨%n, Htl, #Hhd⟩
  iunfold slotTail at Htl
  icases Htl with ⟨%γs1, %Hγs1, Hfr⟩
  rw [Hγs] at Hγs1; cases Hγs1
  iunfold slotLive at Hlive
  icases Hlive with ⟨%γs2, %Hγs2, Hlv⟩
  rw [Hγs] at Hγs2; cases Hγs2
  unfold ownDurGhostR
  icases Hdur with ⟨%E1, Hsh1, #HdpR, -⟩
  ihave #Hsi := Hsinv
  iunfold slotInv at Hsi
  iinv Hsi with H Hclose
  iunfold slotBody at H
  icases H with ⟨%γs', %E0, %g0, %hd, %Q, %Mq, >%Hγs', >Hsh0, #>Hfr0, #>Hai0, #>Hav, >Hv0, >Hg0, >Hq,
    >%Hok⟩
  rw [Hγs] at Hγs'; cases Hγs'
  icases ghostVar_agree _ _ _ _ _ $$ Hlv Hg0 with %Hgg
  subst Hgg
  icombine Hq Hfr gives %HMq
  have HMq' : Mq !! (g, n) = some SlotEnt.free := HMq
  icases slotHeadW_lookup γ id γs g n Mq Hγs $$ Hq Hhd with ⟨Hq, %Hh⟩
  obtain ⟨HQ, -⟩ := Hok.1.free_head HMq' Hh
  subst HQ
  icases ghostVar_agree _ _ _ _ _ $$ Hv Hv0 with %HV
  rw [virtL_nil] at HV
  subst HV
  icases durShares_agree γ id _ _ V E1 $$ Hsh0 Hsh1 with ⟨Hsh0, Hsh1, %HE1⟩
  subst HE1
  -- the pending promises, none an acknowledgement, and the durable invariants over them
  iunfold durPersR at HdpR
  icases HdpR with ⟨%πp, %Hπp, #Hj, #HdpD⟩
  obtain ⟨Hfp, Hna, Hvv⟩ := Hπp
  ihave %HevP : ⌜EvsOk S.term (virt V πp)⌝ $$ []
  · icases HdpD with (#Hdp0 | ⟨%Hc, -⟩)
    · iunfold durPers at Hdp0
      icases Hdp0 with ⟨%kd, %fp0, %Hp0, -⟩
      ipureintro; exact Hp0.2.2.2.1
    · ipureintro; exact Hc.2.2
  have Hsort : EvSorted (virt V πp).evs := HevP.1
  have Hae : AcksEvs V := AcksEvs_of_virt V πp Hna HevP.2.2 Hvv
  have Hacks : (virt V πp).acks = V.acks := virt_acks_noAck V πp Hna
  -- (2026-11-30, #66 tier 2) the winning-quorum map's keys: entered campaigns' terms
  icases Hw with ⟨%γw, %wins, %Hγw, Hwa, #Hwf⟩
  icases keys_camps γ id _ V (fun t (x : GSet w64) => iprop(t ↪[γw]□ x)) wins $$ [$Hsh0 $Hwf]
    with ⟨Hsh0, %Hwk⟩
  -- mint
  icases (durShares_combine γ id V).1 $$ [Hsh0 Hsh1] with Hsh
  · iframe Hsh0 Hsh1
  imod mint_list (E \ ↑(slotN γ id)) γ id πp V HlE Hfp Hae Hsort $$ Hci Hsh Hfr0 Hj
    with ⟨Hsh, #HfrW⟩
  -- (2026-11-30, #66 tier 2) a pending campaign of the durable term, never sent: the win mark
  ihave Hres : |={E \ ↑(slotN γ id)}=> iprop((∃ (γw : GName) (wins : GMap w64 (GSet w64)),
      ⌜γ.reWins !! id = some γw⌝ ∗ ghostMapAuth γw 1 wins ∗
        [∗map] t ↦ q ∈ wins, t ↪[γw]□ q ∗ campKey (GF := GF) γ id t) ∗
      durPers γ id S (virt V πp)) $$ [Hwa]
  · icases HdpD with (#Hdp | ⟨%Hc, #Hwd⟩)
    · imodintro
      isplitl [Hwa]
      · iexists γw, wins; iframe Hwa Hwf; ipureintro; exact Hγw
      iexact Hdp
    · obtain ⟨HcV, ⟨x, Hx, Hxn⟩, -⟩ := Hc
      have Hfw : wins !! S.term = none := by
        cases h : wins !! S.term with
        | none => rfl
        | some _ => have := Hwk S.term (by rw [h]; rfl); rw [HcV] at this; cases this
      imod ghost_map_insert_persist S.term ({[W64 0]} : GSet w64) Hfw $$ Hwa with ⟨Hwa, #Hf⟩
      ihave #Hm : winMark (GF := GF) γ id S.term $$ []
      · unfold winMark; iexists γw; iframe Hf; ipureintro; exact Hγw
      ihave #Hck : campKey (GF := GF) γ id S.term $$ []
      · iunfold durFrags at HfrW
        icases HfrW with ⟨-, -, #Hfc, -⟩
        ihave #Hx := BigSepM.bigSepM_lookup (Φ := fun (t : w64) (x : List EntryM × w64) =>
          campFrag (GF := GF) γ id t x) Hx $$ Hfc
        ihave #HK := campFrag_campK γ id S.term x Hxn $$ Hx
        unfold campKey; iexists x.1, x.2; iexact HK
      ihave Hdu := Hwd $$ Hm
      ihave Hdu2 := fupd_mask_mono (E2 := E \ ↑(slotN γ id)) HlE $$ Hdu
      imod Hdu2 with #Hdp
      imodintro
      isplitl [Hwa]
      · iexists γw, (<[S.term := ({[W64 0]} : GSet w64)]> wins)
        isplitr; · ipureintro; exact Hγw
        iframe Hwa
        iapply (BigSepM.bigSepM_insert (Φ := fun (t : w64) (q : GSet w64) =>
          iprop(t ↪[γw]□ q ∗ campKey (GF := GF) γ id t)) Hfw).2
        iframe Hwf Hf Hck
      iexact Hdp
  imod Hres with ⟨Hw, #Hdp⟩
  icases (durShares_combine γ id (virt V πp)).2 $$ Hsh with ⟨Hsh0, Hsh1⟩
  imod ghostVar_update_halves (virtL (virt V πp) ([] : List RaftBatch)) γs.1 _ _ $$ Hv Hv0
    with ⟨Hv, Hv0⟩
  have HacksL : (virtL (virt V πp) ([] : List RaftBatch)).acks = V.acks := Hacks
  ihave #HaiW : ([∗map] k ↦ _u ∈ (virt V πp).acks, ackInF (GF := GF) γ k.1 k.2) $$ []
  · rw [Hacks]; iexact Hai0
  imod Hclose $$ [Hsh0 Hv0 Hg0 Hq] with -
  · inext
    unfold slotBody
    iexists γs, (virt V πp), g, hd, ([] : List RaftBatch), Mq
    isplitr; · ipureintro; exact Hγs
    isplitl [Hsh0]; · iexact Hsh0
    isplitr; · iexact HfrW
    isplitr; · iexact HaiW
    isplitr; · imodintro; iintro -; rw [HacksL]; iexact Hai0
    isplitl [Hv0]; · iexact Hv0
    iframe Hg0 Hq
    ipureintro; exact ⟨Hok.1, trivial⟩
  imodintro
  isplitl [Hv Hlv Hfr Ht Hw Hl Hq']
  · iexists γs, (virtL (virt V πp) ([] : List RaftBatch)), g
    iframe Hv Ht Hw Hl Hq' Hsinv Hci Hrci
    isplitr; · ipureintro; exact Hγs
    isplitr; · ipureintro; exact Hnz
    isplitl [Hlv]; · unfold slotLive; iexists γs; iframe Hlv; ipureintro; exact Hγs
    unfold slotFree slotTail; iexists n; iframe Hhd; iexists γs; iframe Hfr; ipureintro; exact Hγs
  unfold ownDurGhost
  iexists (virt V πp)
  iframe Hsh1 Hdp Hsinv

/-- (keepfix (c), N2, 2026-11-27) **Closing a campaign key in the slot, its queue free**: with the
generation `g`'s queue free (`g ↪ none`), the slot's virtual maps are its entered ones `Ed`; the key
`T`, not in `Ed.camps`, is closed (`Prom.close`) in the promise authorities (both halves), the
fragments and the virtual maps (the slot's half and the caller's `V`, returned equal to `Ed`). -/
theorem slot_close (E : CoPset) (γ : RaftNames) (id : w64) (γs : SlotNames) (V : DurMaps) (g n : Nat)
    (Ed : DurMaps) (T : w64) :
    γ.reSlot !! id = some γs → ↑(slotN γ id) ⊆ E → Ed.camps !! T = none →
    ⊢ slotInv (GF := GF) γ id -∗ ghostVar γs.1 (1 : Qp).half V -∗ ghostVar γs.2.2 (1 : Qp).half g -∗
      (g, n) ↪[γs.2.1] SlotEnt.free -∗ slotHeadW γ id g n -∗ durShares γ id (1 : Qp).half Ed ={E}=∗
      ⌜V = Ed⌝ ∗ ghostVar γs.1 (1 : Qp).half (Ed.add (.close T)) ∗ ghostVar γs.2.2 (1 : Qp).half g ∗
      (g, n) ↪[γs.2.1] SlotEnt.free ∗ durShares γ id (1 : Qp).half (Ed.add (.close T)) ∗
      isCampNone γ id T := by
  intro Hsname HsE Hfresh
  iintro #Hslot Hvirt Hgen Hfree #Hhd Hsh1
  unfold slotInv
  iinv Hslot with H Hclose
  unfold slotBody
  icases H with ⟨%γs', %E0, %g0, %hd, %Q, %Mq, >%Hγs', >Hsh0, #>Hfr, #>Hai, #>Hav, >Hv', >Hg', >Hq,
    >%Hok⟩
  rw [Hsname] at Hγs'; cases Hγs'
  ihave %Hgg := ghostVar_agree _ _ _ _ _ $$ Hgen Hg'
  subst Hgg
  icombine Hq Hfree gives %HMq
  have HMq' : Mq !! (g, n) = some SlotEnt.free := HMq
  icases slotHeadW_lookup γ id γs g n Mq Hsname $$ Hq Hhd with ⟨Hq, %Hhd'⟩
  have hn := Hok.1.free_at HMq'
  -- (the B2 merge) the queue free: the next cut's place right after the entered ones
  have hQ : Q = [] := by
    rcases Hhd' with h0 | he
    · exact List.eq_nil_of_length_eq_zero (by omega)
    · refine Classical.byContradiction fun hne => ?_
      have hpos : 0 < Q.length := List.length_pos_iff.mpr hne
      obtain ⟨_, _, Hqq, _, _⟩ := Hok.1
      have hq := Hqq (Q.length - 1) (Q[Q.length - 1]'(by omega))
        (List.getElem?_eq_getElem (by omega))
      rw [show hd + (Q.length - 1) = n - 1 by omega] at hq
      rw [hq] at he; cases he
  subst hQ
  have Hok1 := Hok.1
  rw [virtL_nil]
  ihave %HV := ghostVar_agree _ _ _ _ _ $$ Hvirt Hv'
  icases durShares_agree γ id _ _ E0 Ed $$ Hsh0 Hsh1 with ⟨Hsh0, Hsh1, %HE⟩
  subst E0
  subst V
  icases (durShares_combine γ id Ed).1 $$ [Hsh0 Hsh1] with Hsh
  · iframe Hsh0 Hsh1
  iunfold durShares at Hsh
  icases Hsh with ⟨%γv, %γa, %γc, %γl, %γe, %Hn, Hv, Ha, Hc, Hl, He⟩
  obtain ⟨Hγv, Hγa, Hγc, Hγl, Hγe⟩ := Hn
  imod ghost_map_insert_persist T campNone Hfresh $$ Hc with ⟨Hc, #Hf⟩
  ihave #Hcn : isCampNone (GF := GF) γ id T $$ []
  · unfold isCampNone; iexists γc; iframe Hf; ipureintro; exact Hγc
  ihave Hsh : durShares (GF := GF) γ id 1 (Ed.add (.close T)) $$ [Hv Ha Hc Hl He]
  · unfold durShares
    simp only [DurMaps.add]
    iexists γv, γa, γc, γl, γe
    iframe Hv Ha Hc Hl He
    ipureintro; exact ⟨Hγv, Hγa, Hγc, Hγl, Hγe⟩
  icases (durShares_combine γ id (Ed.add (.close T))).2 $$ Hsh with ⟨Hsh0, Hsh1⟩
  ihave #Hfr' : durFrags (GF := GF) γ id (Ed.add (.close T)) $$ []
  · iunfold durFrags at Hfr
    icases Hfr with ⟨#Hfv, #Hfa, #Hfc, #Hfl, %γe', %Hγe', #Hlb⟩
    unfold durFrags
    simp only [DurMaps.add]
    iframe Hfv Hfa Hfl
    isplitr
    · iapply (BigSepM.bigSepM_insert (Φ := fun t (x : List EntryM × w64) =>
        campFrag (GF := GF) γ id t x) Hfresh).2
      iframe Hfc
      unfold campFrag
      iright
      isplitr; · ipureintro; rfl
      iexact Hcn
    iexists γe'; iframe Hlb; ipureintro; exact Hγe'
  imod ghostVar_update_halves (Ed.add (.close T)) γs.1 _ _ $$ Hvirt Hv' with ⟨Hvirt, Hv'⟩
  imod Hclose $$ [Hsh0 Hv' Hg' Hq] with -
  · inext
    iexists γs, Ed.add (.close T), g, hd, ([] : List RaftBatch), Mq
    rw [virtL_nil]
    rw [show (Ed.add (.close T)).acks = Ed.acks from rfl]
    iframe Hsh0 Hfr' Hai Hv' Hg' Hq
    isplitr; · ipureintro; exact Hsname
    isplitr
    · iintro !> -
      first | itrivial | iexact Hai
    ipureintro; exact ⟨Hok1, trivial⟩
  imodintro
  isplitr; · ipureintro; rfl
  iframe Hvirt Hgen Hfree Hsh1 Hcn

variable [CrashGS GF] in
/-- (keepfix (c), N2, 2026-11-27) **Closing a campaign key of a vacant node** (`raftArmed`: its
generation's queue free, so its virtual maps are the entered ones): the vacant analogue of the cut's
`cutClose`, for a term raised with no node running (the boot law, `raftBootFix.law`). With the
generation running (`notCrashed`): the arm's crash invariant holds the virtual maps' other half. -/
theorem raft_vacant_close (E : CoPset) (γ : RaftNames) (id : w64) (x : CrashNames) (Ed : DurMaps)
    (T : w64) :
    ↑(raftN γ) ⊆ E → Ed.camps !! T = none →
    ⊢ notCrashed -∗ raftArmed (GF := GF) γ id x -∗ durShares γ id (1 : Qp).half Ed ={E}=∗
        notCrashed ∗ raftArmed γ id x ∗ durShares γ id (1 : Qp).half (Ed.add (.close T)) ∗
        isCampNone γ id T := by
  intro HE Hfresh
  have HsE : (↑(slotN γ id) : CoPset) ⊆ E := fun p hp => HE p (slotN_raftN γ id p hp)
  have HC : (↑(crashNs γ id) : CoPset) ⊆ E := fun p hp => HE p (crashNs_raftN γ id p hp)
  iintro Hnc Harm Hsh
  unfold raftArmed
  icases Harm with ⟨%V, %g, %terms, %wins, %lcm, %rqm, %D, %Hidnz, Hxv0, Hxg0, Hxt, Hxw, Hxl, Hxq,
    Hxd, Hfree, #Hinv, #Hslot, #Hcinv, #Hrci⟩
  unfold slotFree
  icases Hfree with ⟨%n, Hfree, #Hhd⟩
  iunfold slotTail at Hfree
  icases Hfree with ⟨%γs, %Hsname, Hfree⟩
  imod nodeCrashInv_acc E γ id x iprop(ghostVar x.v (1 : Qp).half (Ed.add (.close T)) ∗
      ghostVar x.g (1 : Qp).half g ∗ (g, n) ↪[γs.2.1] SlotEnt.free ∗
      durShares γ id (1 : Qp).half (Ed.add (.close T)) ∗ isCampNone γ id T) HC
      $$ Hnc Hinv [Hxv0 Hxg0 Hfree Hsh] with ⟨Hnc, Hxv0, Hxg0, Hfree, Hsh, #Hcn⟩
  · iintro Hcl
    unfold crashLeft slotLive
    icases Hcl with ⟨%γs', %V1, %g1, %Hs', Hxv, Hsv, Hxg, ⟨%γs'', %Hs'', Hl1⟩, Ht, Hw, Hl, Hq⟩
    rw [Hsname] at Hs'; cases Hs'
    rw [Hsname] at Hs''; cases Hs''
    icases ghostVar_agree _ _ _ _ _ $$ Hxv0 Hxv with %HV1
    icases ghostVar_agree _ _ _ _ _ $$ Hxg0 Hxg with %Hg1
    subst HV1 Hg1
    imod slot_close (E \ ↑(crashN γ id x)) γ id γs V g n Ed T Hsname
        (fun p hp => crashNs_diff_sub E γ id x p (slotN_diff_crash E γ id HsE p hp)) Hfresh
        $$ Hslot Hsv Hl1 Hfree Hhd Hsh with ⟨%HVE, Hsv, Hl1, Hfree, Hsh, #Hcn⟩
    subst V
    imod ghostVar_update_halves (Ed.add (.close T)) x.v _ _ $$ Hxv0 Hxv with ⟨Hxv0, Hxv⟩
    imodintro
    isplitl [Hxv Hsv Hxg Hl1 Ht Hw Hl Hq]
    · iexists γs, Ed.add (.close T), g
      isplitr; · ipureintro; exact Hsname
      isplitl [Hxv]; · iexact Hxv
      isplitl [Hsv]; · iexact Hsv
      isplitl [Hxg]; · iexact Hxg
      isplitl [Hl1]; · iexists γs; iframe Hl1; ipureintro; exact Hsname
      iframe Ht Hw Hl Hq
    iframe Hxv0 Hxg0 Hfree Hsh Hcn
  imodintro
  iframe Hnc Hsh Hcn
  iexists Ed.add (.close T), g, terms, wins, lcm, rqm, D
  isplitr; · ipureintro; exact Hidnz
  iframe Hxv0 Hxg0 Hxt Hxw Hxl Hxq Hxd Hinv Hslot Hcinv Hrci
  iexists n
  iframe Hhd
  unfold slotTail
  iexists γs; iframe Hfree; ipureintro; exact Hsname

end enter

section lagOff
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

variable [CrashGS GF] in
/-- `raft_restart_lag` of a node whose durable log or commit covers the bootstrap log, its mode off. -/
theorem raft_restart (E : CoPset) (γ : RaftNames) (id : w64) {md : Bool} (x : CrashNames)
    (b : entryID) (c : w64) (Φ : RaftState → Prop) (R : RaftState → IProp GF) :
    ↑(raftN γ) ⊆ E →
    γ.reDyn.isSome = md →
    (∀ S, Φ S → uint.Z S.base.index' ≤ uint.Z b.index' ∧ uint.Z b.index' ≤ uint.Z c ∧
      uint.Z c ≤ uint.Z S.commit ∧ plogTermAt S.base S.ents b.index' = some b.term' ∧
      -- (2026-11-26, #33 parity B1) the durable log reaches the bootstrap log's end (or, as
      -- until then, the commit `c` is past it, which the durable log reaches)
      ((γ.reBoot.length : Int) ≤ uint.Z c ∨ γ.reBoot.length ≤ S.last)) →
    (γ.reTrace ≠ none → (γ.reBoot.length : Int) ≤ uint.Z c) →
    ⊢ notCrashed -∗ raftArmed (GF := GF) γ id x -∗
      (notCrashed -∗ |={E \ ↑(slotN γ id), ∅}=> ∃ S, ownDurGhost γ id S ∗ ⌜Φ S⌝ ∗
        (ownDurGhost γ id S ={∅, E \ ↑(slotN γ id)}=∗ notCrashed ∗ R S)) ={E}=∗
      notCrashed ∗ ∃ S, ⌜Φ S⌝ ∗ R S ∗ ownRaftGhost γ id (restartP S b c) md ∗
        -- (2026-11-30, T2 step 2b) the `RawNode`'s view of the last cut state, at `S`
        cview γ id CrashNames.d (1 : Qp).half S ∗
        ∃ g, genView γ id x 1 g ∗ slotFree γ id g ∗
        -- (2026-11-02, stage II (p)) the restarted log is `S`'s full log (`durFull_rebase`;
        -- 2026-11-29, #64: until then with I1 at the commit, from `S.wcommit ≤ c`)
        □ (∀ fp, ⌜FullOk b fp⌝ -∗ logRecs γ base0 fp -∗ ⌜DurFull S (fp ++ S.entsFrom b)⌝) := by
  intro HE Hmd HΦ Hboot
  iintro Hnc
  iapply raft_restart_lag E γ id x b c Φ R False HE Hmd (fun h => h.elim)
    (fun S h => ⟨(HΦ S h).1, (HΦ S h).2.1, (HΦ S h).2.2.1, (HΦ S h).2.2.2.1, (HΦ S h).2.2.2.2.imp_right .inl⟩)
    Hboot $$ [] Hnc
  imodintro; iintro %h; exact h.elim

end lagOff

section
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF]


/-- I-R. A positive term has entered this member's campaign map, possibly
as a closed key. Either value excludes the initial durable state. -/
def enteredPositive (γ : RaftNames) (id : w64) : IProp GF :=
  iprop(∃ (t : w64) (x : List EntryM × w64), ⌜0 < uint.Z t⌝ ∗ campFrag γ id t x)

instance enteredPositive_persistent (γ : RaftNames) (id : w64) :
    Persistent (enteredPositive (GF := GF) γ id) := by
  unfold enteredPositive
  infer_instance

instance enteredPositive_timeless (γ : RaftNames) (id : w64) :
    Timeless (enteredPositive (GF := GF) γ id) := by
  unfold enteredPositive
  infer_instance

/-- I-R. **Evidence that the peer `k` entered at a positive term** (codex-1's `FounderCfg8`, W02 `hBF`): its entered
certificate, or two different committed configurations (so the cluster's configuration changed, which the server's
fixed configuration excludes: `nodePeerEvidence_fixed`). What a leader's `MsgSnap` to `k` carries (`wirePeer`). (Moved here from `InvRawnodeReady` so that `ghostRest`'s `peW` can name it.) -/
def peerEvidence (γ : RaftNames) (k : w64) : IProp GF :=
  iprop(enteredPositive γ k ∨ ∃ a b : CfgM, cfgCommitted γ a ∗ cfgCommitted γ b ∗ ⌜a ≠ b⌝)

instance peerEvidence_pers (γ : RaftNames) (k : w64) : Persistent (peerEvidence (GF := GF) γ k) := by
  unfold peerEvidence
  infer_instance

/-- I-R. A populated positive key suffices, even when its value is the closing marker. -/
theorem enteredPositive_of_durFrags (γ : RaftNames) (id : w64) (W : DurMaps) (t : w64) :
    0 < uint.Z t → (W.camps !! t).isSome →
    ⊢ durFrags (GF := GF) γ id W -∗ enteredPositive γ id := by
  intro Ht Hs
  obtain ⟨x, Hx⟩ := Option.isSome_iff_exists.mp Hs
  unfold durFrags
  iintro ⟨-, -, #Hc, -⟩
  unfold enteredPositive
  iexists t, x
  isplitr
  · ipureintro; exact Ht
  iapply (BigSepM.bigSepM_lookup (Φ := fun (T : w64) (y : List EntryM × w64) =>
    campFrag (GF := GF) γ id T y) Hx) $$ Hc

/-- I-R. Use the precise maps at the cut. Their fragments become available at enter. -/
theorem enteredPositive_of_cutClose (γ : RaftNames) (id : w64) (V : DurMaps) (πc : List Prom) (t : w64) :
    0 < uint.Z t →
    ⊢ durFrags (GF := GF) γ id (virt V (cutClose V πc t)) -∗
      enteredPositive γ id := by
  intro Ht
  exact enteredPositive_of_durFrags γ id (virt V (cutClose V πc t)) t Ht (cutClose_set V πc t)

/-- I-R. The leader fast path supplies a campaign record without using the new batch. -/
theorem enteredPositive_of_isLeader (γ : RaftNames) (id term : w64) :
    γ.reBoot ≠ [] →
    ⊢ isLeader (GF := GF) γ id term -∗ enteredPositive γ id := by
  intro Hboot
  unfold isLeader isWin isWinCore
  iintro ⟨%q, %c, ⟨%γw, %F0, %k, %M, -, #HcK, -, -, -⟩, -⟩
  ihave #Hcopy := HcK
  iunfold isCampK at Hcopy
  icases Hcopy with ⟨%γc, %H, -⟩
  unfold enteredPositive
  iexists term, (F0, k)
  isplitr
  · ipureintro
    exact Int.lt_of_lt_of_le (by decide : (0 : Int) < 2) (H.2.2.2.2 Hboot)
  unfold campFrag
  ileft
  iexact HcK

/-- I-R. A campaign record or closed key belongs to the member's entered map. -/
theorem campFrag_entered_key (γ : RaftNames) (id t : w64) (x : List EntryM × w64)
    (E : DurMaps) (q : Qp) :
    ⊢ durShares (GF := GF) γ id q E -∗ campFrag γ id t x -∗
      ⌜(E.camps !! t).isSome⌝ := by
  unfold durShares campFrag
  iintro ⟨%γv, %γa, %γc, %γl, %γe, %Hnames, -, -, Hc, -, -⟩ (#Hf | ⟨-, #Hf⟩)
  · iunfold isCampK at Hf
    icases Hf with ⟨%γc', %Hn, #He, -⟩
    have he := Hn.1
    rw [Hnames.2.2.1] at he
    cases he
    ihave %Hl := ghost_map_lookup $$ Hc He
    ipureintro; rw [Hl]; rfl
  · iunfold isCampNone at Hf
    icases Hf with ⟨%γc', %Hn, #He⟩
    rw [Hnames.2.2.1] at Hn
    cases Hn
    ihave %Hl := ghost_map_lookup $$ Hc He
    ipureintro; rw [Hl]; rfl

variable [ReceiptGS GF] [InvGS GF]

/-- I-R. The member's durable term bounds every entered campaign key, even closed keys. -/
theorem ownDurGhost_campFrag_term (γ : RaftNames) (id t : w64) (x : List EntryM × w64) (S : RaftState) :
    ⊢ ownDurGhost (GF := GF) γ id S -∗ campFrag γ id t x -∗ ⌜uint.Z t ≤ uint.Z S.term⌝ := by
  unfold ownDurGhost
  iintro ⟨%E, Hsh, #Hd, -⟩ #Hf
  ihave %Hkey := campFrag_entered_key γ id t x E _ $$ Hsh Hf
  iunfold durPers at Hd
  icases Hd with ⟨%kd, %fp, %Hp, -⟩
  ipureintro; exact Hp.2.2.1 t Hkey

/-- I-R. A snapshot for a member that has already entered a positive term contradicts
that member's initial durable state, including across a crash and rearm. -/
theorem ownDurGhost_init_no_enteredPositive (γ : RaftNames) (id : w64) :
    ⊢ ownDurGhost (GF := GF) γ id RaftState.init -∗
      enteredPositive γ id -∗ ⌜False⌝ := by
  unfold enteredPositive
  iintro Hdur ⟨%t, %x, %Hpos, #Hf⟩
  ihave %Hle := ownDurGhost_campFrag_term γ id t x RaftState.init $$ Hdur Hf
  have hzero : uint.Z RaftState.init.term = 0 := rfl
  ipureintro
  exact (Int.not_lt_of_ge (hzero ▸ Hle : uint.Z t ≤ 0)) Hpos

variable [CrashGS GF] in
/-- I-R. A crash cut with pending promises regains the ordinary durable state
at the actual vacant slot, before rearm. -/
theorem ownDurGhostR_init_no_enteredPositive (E : CoPset) (γ : RaftNames) (id : w64)
    (HE : ↑(raftN γ) ⊆ E) :
    ⊢ raftIdSlot (GF := GF) γ id -∗ ownDurGhostR γ id RaftState.init -∗
      enteredPositive γ id ={E}=∗ ⌜False⌝ := by
  iintro Hslot Hdur Hw
  imod raft_vacant_mint E γ id RaftState.init HE $$ Hslot Hdur with ⟨-, Hdur⟩
  imodintro
  iapply ownDurGhost_init_no_enteredPositive γ id $$ Hdur Hw

end

end EtcdGrove
end Perennial
