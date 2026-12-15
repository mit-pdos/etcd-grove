-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/InvRawnodeReady.lean` (etc/copy-part.py; rerun it, do not edit).
/-
**Raft v3.7 (2026-10-16, stage R5 of the retarget, `notes/decisions.md`, "The node layer over
pointer messages", D8).** Ported from the old proof's file. What changed: `readyWithoutAccept`
**hands the messages out** (D8): `rd.Messages` (a `[]*pb.Message` aliasing `r.msgs`, extended by
the `msgsAfterAppend` messages to others) with the messages' ownership, so `ownRaftPhysReady`
keeps the queues' slices and the *pure* outbox relation (`outboxRelP`), the self-addressed
`msgsAfterAppend` messages owned (`selfOwn`, which `acceptReady` moves to `stepsOnAdvance`), and
**half** of the messages to others (`otherHalf`): `acceptReady` runs after `node.go` sent the
`Ready` and reads `m.GetTo()` of every `msgsAfterAppend` message, so the application gets those
responses at half (`readyDq`, by type: every `MsgAppResp`/`MsgVoteResp`/`MsgPreVoteResp`
handed out goes at half, the other half kept -- `msgsAfterAppend`'s in `otherHalf`, `r.msgs`'s
inside `Hundo`), every other message whole. `Hundo` takes the handed-out messages back and gives
`r.msgs`' slice, its messages and the others' halves (the way back, `ownRawNodeReady_abandon`).
The handed-out messages are `ms : List QMsg` (pointer and state: the way back needs the
pointers). `Ready`'s fields: `HardState` a `hsOpt` (`nil` or `hardState()`'s fresh one),
`Snapshot` `nil`, `ReadStates` `readStatesPts`, `Entries`/`CommittedEntries` `entsRO` (the
latter's capacity owned, for the queued `MsgStorageApplyResp`). A read state's context is its
bytes (D6), so `readStateOk_readOk` takes the bytes' equality (no `isPropData`).

**A `Ready` computed but not yet accepted (2026-10-10)**

`node.go`'s `run` does not call `RawNode.Ready`: it calls its two halves,
`readyWithoutAccept` (when `HasReady`), hands the `Ready` to the application
(`readyc <- rd`), and only then `acceptReady(rd)`, with no raft step in between.
`ownRawNodeReady γ rn id rs rd ce es` is the node between the two: `ownRawNode γ rn id rs`
with the outbox `r.msgs`' slice given up to `rd.Messages` (`readyWithoutAccept` builds
`rd.Messages` in place from `r.msgs`, and `acceptReady` only sets the field to `nil`), and
what `acceptReady` reads of `rd` recorded: the soft state pointer read-only (or `nil`), no
snapshot, the read states (2026-10-13: below), the committed entries `ce` (read-only, with the slice's capacity,
which `acceptReady` hands to the queued `MsgStorageApplyResp`) and the entries `es` handed
out for the storage. The node itself is as `readyWithoutAccept` found it (it only reads);
`acceptReady` takes the predicate back to `ownRawNode` at the post-`Ready` state.

`ownRaftPhysReady` is `ownRaftPhys` opened as `ownRaftPhysC_view` opens it, without the
contents of `r.msgs`' slice (the field is kept): what `acceptReady` needs to close it with
empty queues.

**Abandoning a `Ready` (2026-10-10).** `node.go` recomputes `rd` when its `select` takes
another case, and steps the node meanwhile: the computed `Ready` is dropped, and the node
must be whole again. `ownRawNodeReady_abandon` gives it back, `ownRawNode γ rn id rs`, for
the messages handed out (`rd.Messages ↦* ms` with its capacity). The messages are built by
appending onto `r.msgs`, which Go may do in place (into `r.msgs`' capacity) or by copying
into a new array (leaving the old one untouched); either way `r.msgs`' slice and capacity
can be recovered from the new ones (Perennial's `wp_slice_append_undo`). So
`ownRaftPhysReady` keeps a wand `Hundo` from `rd.Messages`' contents and capacity back to
`r.msgs`' (indexed by the slice and the list it was built for, `ms`, a parameter of
`ownRawNodeReady`), and the queues' term bound (`OutTermOk`) for the wand `Hclose`.

**Read states (2026-10-13).** `readyWithoutAccept` sets `rd.ReadStates = r.readStates`
when it is not empty, and `acceptReady` sets `r.readStates = nil` when `rd.ReadStates` is
not empty. The slice is read-only in the struct (`ownRaftMisc`), so `readyWithoutAccept`
hands out `rd.ReadStates ↦*□ sts` and each `ReadState`'s `readStateRaw`, persistent facts
it copies out of the ghost state (`ownRaftGhost_readStates`) without a model step: nothing
has to be given back when the `Ready` is abandoned, and a stale `Ready` that `node.go`
sends later still carries them. `acceptReady` takes the model step `Step.takeReads`
(the protocol state's `ReadState`s become `[]`, as the struct's do); what it needs of `rd`
is that an empty `rd.ReadStates` means the node has no `ReadState` (`Hrdrs`): true of a
fresh `Ready` (the slice is the node's when non-empty) and of an idle node (`HasReady`
is `false` only when `r.readStates` is empty, `ownRawNodeIdle`).

**Read credits (2026-10-13).** Each `MsgReadIndex` in the abstract outbox carries a read
credit (`ownRaftGhost`'s `rdOwn`), and `Ready` hands each one out with its message, for the
transport to pass to the receiver's `Step`. The credits come out of the ghost state with
the drain of the abstract outbox (`ownRaftGhost_drain`), which `ownRawNodeReady_handout`
takes -- where the `Ready` is handed out (`node.go`: in the atomic update of `readyc <- rd`)
-- rather than `acceptReady`: `ownRawNodeReady … true`'s ghost state is at the drained
outbox, while the struct's queues are emptied only by `acceptReady`. So
`ownRawNodeReady` records, of the outbox `readyWithoutAccept` found, that its messages were
legitimately sent (`Hout`, which `acceptReady` needs of the self-addressed responses it
queues) and that the messages handed out hold at most as many `MsgReadIndex`s as it had
credits for (`Hrdc`: `rdCountM ms ≤ rdCount ps.outbox`, from `outboxRel`: a physical
message is a `MsgReadIndex` iff its abstraction is a `readIndex`, `msgAbs_rdCount`).
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.LogEntryOrder

public import RaftNoAx.Proof.go_etcd_io.raft.v3.ApiVocab
import RaftNoAx.Proof.go_etcd_io.raft.v3.InvStorageLaws
-- (2026-11-01, durability stage II (k), fix C) the cut (`ownRaftGhost_cut`)
public import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.Enter
-- (2026-11-30, S0's RawNode staging) the crash cuts (`raft_crash_cutQTV`)
import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.EnterCutLaws
-- (2026-12-01, #66 T3, helper s) the crash law's cut through the drop witness (`raft_crash_cutQB`)
import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.EnterCutDrop
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvRawnode
public import RaftNoAx.Proof.go_etcd_io.raft.v3.LemmasCeFrozen
-- `ownRaftGhost_drain` (2026-10-13)
public import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.Refinement
-- (D22 S-b) the hard state's witness, `hsWit`
public import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.CommitWit

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

/-
I-R. At the Ready boundary, an ordinary reply waits for the batch's fragments.
A leader may release a queued reply immediately using its own entered campaign.
Both proofs concern the sender, even when the queued reply predates its current term.
-/
section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- I-R. (W02 `hBF`, stage 4, 2026-12-13: `wirePeer`) **A released snapshot's destination is a peer**: in a
bootstrapped cluster, a `MsgSnap`'s destination has `peerEvidence`, from the sender's queued record
(`XQOk`'s `SnapPeerQ`: `NGhost.pe`) and its witnesses (`xfW`'s `peW`). What the receiver's half of
`hBF` reads off a sent message (`sentMsg_peer`). -/
def wirePeer (γ : RaftNames) (st : MsgSt) : IProp GF :=
  iprop(□ (⌜γ.reBoot ≠ [] ∧ st.msg.Type' = MsgSnap⌝ -∗ peerEvidence γ st.msg.To'))

instance wirePeer_pers (γ : RaftNames) (st : MsgSt) : Persistent (wirePeer (GF := GF) γ st) := by
  unfold wirePeer; infer_instance

/-- I-R. The ordinary message facts together with the release-time evidence: the reply's sender
entered (`replyEntered`) and (W02 `hBF`, stage 4) a snapshot's destination a peer (`wirePeer`). -/
def releasedRaftMsg (γ : RaftNames) (id : w64) (st : MsgSt) : IProp GF :=
  iprop(isRaftMsg γ id st ∗ replyEntered γ st ∗ wirePeer γ st)

instance releasedRaftMsg_pers (γ : RaftNames) (id : w64) (st : MsgSt) :
    Persistent (releasedRaftMsg (GF := GF) γ id st) := by
  unfold releasedRaftMsg
  infer_instance

/-- I-R. Both replies carry a nonzero term. The ceiling exception for votes
cannot apply to them, so the current cut term is also positive. -/
theorem OutTermOk.reply_pos {st : MsgSt} {t tc : w64}
    (ht : OutTermOk t tc st.msg) (hs : SentMsgShape st)
    (hr : st.msg.Type' = MsgAppResp ∨ st.msg.Type' = MsgHeartbeatResp) : 0 < uint.Z t := by
  have hne : st.msg.Term' ≠ W64 0 := by
    apply hs.2.2.2.1
    rcases hr with h | h <;> rw [h] <;>
      simp [MsgAppResp, MsgHeartbeatResp, MsgProp, MsgReadIndex, MsgTransferLeader]
  have hn : uint.Z st.msg.Term' ≠ 0 := fun hz => hne (uint_Z_inj.1 (by rw [hz]; rfl))
  rcases ht with h | ⟨_, ha, hb⟩
  · have := uint_Z_nonneg st.msg.Term'
    omega
  · exact False.elim (hr.elim ha hb)

variable [CrashGS GF] in
/-- A SoftState reporting its own node as leader comes from a winning campaign.
The winner owns an entered record even before the next Ready is persisted. -/
theorem ownRaftGhost_selfEntered (γ : RaftNames) (id : w64) (s : PState) {md : Bool} :
    ownRaftGhost (GF := GF) γ id s md ⊢
      □ (⌜s.lead = id ∧ γ.reBoot ≠ []⌝ -∗ enteredPositive γ id) := by
  iintro H
  by_cases hl : s.role = .leader
  · ihave #Hlead := ownRaftGhost_isLeader γ id s hl $$ H
    iintro !> %h
    iapply enteredPositive_of_isLeader γ id s.term h.2 $$ Hlead
  · ihave %hok := ownRaftGhost_lead_ok γ id s $$ H
    iintro !> %h
    exact absurd h.1 (hok hl)

variable [CrashGS GF] in
/-- I-R. The actual leader supplies the witness even if a response was queued
before election. No fragments of the outstanding batch are required. -/
theorem ownRaftGhost_leader_entered (γ : RaftNames) (id : w64) (s : PState) {md : Bool} :
    ownRaftGhost (GF := GF) γ id s md ⊢
      □ (⌜s.role = .leader⌝ -∗ □ (⌜γ.reBoot ≠ [] ∧ 0 < uint.Z s.term⌝ -∗
        enteredPositive γ id)) := by
  by_cases h : s.role = .leader
  · iintro H
    ihave #Hl := ownRaftGhost_isLeader γ id s h $$ H
    iintro !> %_ !> %hb
    iapply enteredPositive_of_isLeader γ id s.term hb.1 $$ Hl
  · iintro - !> %hh
    exact absurd hh h

/-- I-R. Stamp each reply using the real source and the current term's bound. -/
theorem releasedRaftMsgs_of_source (γ : RaftNames) (id t tc : w64) (ms : List QMsg)
    (ht : ∀ q ∈ ms, OutTermOk t tc q.st.msg) :
    ⊢ (□ (⌜γ.reBoot ≠ [] ∧ 0 < uint.Z t⌝ -∗ enteredPositive (GF := GF) γ id)) -∗
      ([∗list] q ∈ ms, wirePeer γ q.st) -∗
      ([∗list] q ∈ ms, isRaftMsg γ id q.st) -∗
      [∗list] q ∈ ms, releasedRaftMsg γ id q.st := by
  induction ms with
  | nil =>
    iintro - - -
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | cons q ms ih =>
    iintro #Hsrc Hwp Hms
    icases BigSepL.bigSepL_cons.1 $$ Hms with ⟨#Hq, Hms⟩
    icases BigSepL.bigSepL_cons.1 $$ Hwp with ⟨#Hw, Hwp⟩
    iapply BigSepL.bigSepL_cons.2
    isplitr [Hms Hwp]
    · unfold releasedRaftMsg replyEntered
      isplitr; · iexact Hq
      isplitr; rotate_left; · iexact Hw
      iintro !> %hr
      iunfold isRaftMsg at Hq
      icases Hq with ⟨%hs, -, -, %hf, -⟩
      rw [hf (.inr (.inr hr.2))]
      iapply Hsrc $$ %(And.intro hr.1 ((ht q (by simp)).reply_pos hs hr.2))
    · iapply ih (fun m hm => ht m (List.mem_cons_of_mem _ hm)) $$ Hsrc Hwp Hms

/-- Untraced and traced RawNode clients may forget the extra evidence. -/
theorem releasedRaftMsgs_forget (γ : RaftNames) (id : w64) (ms : List QMsg) :
    ⊢ ([∗list] q ∈ ms, releasedRaftMsg (GF := GF) γ id q.st) -∗
      [∗list] q ∈ ms, isRaftMsg γ id q.st := by
  iintro H
  iapply (BigSepL.bigSepL_mono (Φ := fun _ (q : QMsg) => releasedRaftMsg (GF := GF) γ id q.st)
    fun _ => by unfold releasedRaftMsg; iintro ⟨H, -, -⟩; iexact H) $$ H

end

set_option hygiene false in
/-- Combine two fractions of a field points-to at one value (`icombine` gives the agreement). -/
local macro "pcomb " h:ident h':ident : tactic =>
  `(tactic| (icombine $h:ident $h':ident gives %e; subst e
             icombine $h:ident $h':ident as $h:ident
             ihave $h:ident := ((typedPointsto_dfractional (GF := GF) _ _).dfractional _ _).2 $$ $h:ident))

set_option hygiene false in
/-- Combine two fractions of a slice points-to at one list. -/
local macro "scomb " h:ident h':ident : tactic =>
  `(tactic| (icombine $h:ident $h':ident as $h:ident
             ihave $h:ident := ((ownSlice_dfractional (GF := GF) _ _).dfractional _ _).2 $$ $h:ident))

/-! ## Fractions of a message combine (2026-10-16, stage R5)

The converses of `InvPb.lean`'s `*_split` lemmas, for the halves of the responses a `Ready`
hands out (`ownRaftPhysReady`, the way back). -/

section combine
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- Two fractions of a message at one state combine (2026-10-16, stage R5: the halves of a
response a `Ready` hands out, `InvRawnodeReady.lean`). -/
theorem msgOwn_combine (l : Loc) (dq1 dq2 : DFrac) (ms : MsgSt) :
    msgOwn (GF := GF) l dq1 ms ∗ msgOwn l dq2 ms ⊢ msgOwn l (dq1 • dq2) ms := by
  iintro ⟨H1, H2⟩
  simp only [msgOwn, msgPts]
  iunfold msgPtsC at H1 H2
  icases H1 with ⟨%pty, %pto, %pfr, %pte, %plt, %pix, %pco, %pvo, %prj, %prh, %es, %els, %ps, %cs,
    %rs, %uf, %Hnn, HTy, #cTy, HTo, #cTo, HFr, #cFr, HTe, #cTe, HLt, #cLt, HIx, #cIx, HCo, #cCo,
    HVo, #cVo, HRj, #cRj, HRh, #cRh, HEs, #Hes, #Hents, -, HSn, Hsn, HCx, #Hcs, HRs, Hrs, #Hpb⟩
  icases H2 with ⟨%pty', %pto', %pfr', %pte', %plt', %pix', %pco', %pvo', %prj', %prh', %es',
    %els', %ps', %cs', %rs', %uf', %-, HTy', -, HTo', -, HFr', -, HTe', -, HLt', -, HIx', -, HCo', -,
    HVo', -, HRj', -, HRh', -, HEs', #Hes', -, -, HSn', Hsn', HCx', -, HRs', Hrs', -⟩
  pcomb HTy HTy'
  pcomb HTo HTo'
  pcomb HFr HFr'
  pcomb HTe HTe'
  pcomb HLt HLt'
  pcomb HIx HIx'
  pcomb HCo HCo'
  pcomb HVo HVo'
  pcomb HRj HRj'
  pcomb HRh HRh'
  pcomb HEs HEs'
  pcomb HSn HSn'
  pcomb HCx HCx'
  pcomb HRs HRs'
  scomb Hrs Hrs'
  ihave Hsn := snapOpt_combine _ _ _ _ $$ [Hsn Hsn']
  · iframe Hsn Hsn'
  iunfold msgPtsC
  iexists pty, pto, pfr, pte, plt, pix, pco, pvo, prj, prh, es, els, ps, cs, rs, uf
  isplitr
  · ipureintro; exact Hnn
  simp only [named, Bool.false_eq_true, ↓reduceIte]
  iframe HTy cTy HTo cTo HFr cFr HTe cTe HLt cLt HIx cIx HCo cCo HVo cVo HRj cRj HRh cRh HEs
    Hes Hents HSn Hsn HCx Hcs HRs Hrs Hpb

end combine

section wands
variable {GF : BundledGFunctors}

/-- (2026-11-01, durability stage II (k), fix C) Facts each behind one persistent premise give them
all behind it. -/
theorem bigSepL_wand_pers {A : Type _} (D : IProp GF) [Persistent D] (P : A → IProp GF)
    (l : List A) :
    ([∗list] x ∈ l, □ (D -∗ P x)) ⊢ D -∗ [∗list] x ∈ l, P x := by
  induction l with
  | nil => iintro - -; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons a l ih =>
    iintro H #HD
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨#Ha, H⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl []
    · iapply Ha $$ HD
    · iapply ih $$ H HD

/-- (2026-11-01, durability stage II (k), fix C) ... and back, one by one, for persistent facts. -/
theorem bigSepL_wand_distrib {A : Type _} {D : IProp GF} [Persistent D] {P : A → IProp GF}
    [∀ x, Persistent (P x)] {l : List A} :
    □ (D -∗ [∗list] x ∈ l, P x) ⊢ [∗list] x ∈ l, □ (D -∗ P x) := by
  induction l with
  | nil => iintro -; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons a l ih =>
    iintro #H
    iapply BigSepL.bigSepL_cons.2
    isplitl []
    · iintro !> #HD
      ihave H' := H $$ HD
      icases BigSepL.bigSepL_cons.1 $$ H' with ⟨Ha, -⟩
      iexact Ha
    · iapply ih
      iintro !> #HD
      ihave H' := H $$ HD
      icases BigSepL.bigSepL_cons.1 $$ H' with ⟨-, Hl⟩
      iexact Hl

end wands

section pure
variable [GooseExts]

/-- What `acceptReady` needs of the committed entries `ce` a `Ready` hands out
(2026-10-10): they are the next ones after `applying`, up to at most `committed` -- its
`acceptApplying` moves `applying` to the last one's index, and the queued
`MsgStorageApplyResp` acknowledges them. Until 2026-10-10 `ownRawNodeReady` recorded
`ce <+: logCommittedEnts s.logst`, which implies this (`ceOk_of_prefix`); this weaker fact
survives the steps `node.go` takes after abandoning a `Ready` (they keep `applying` and do
not lower `committed`), so that an abandoned `Ready` can still be accepted
(`ownRawNodeIdle_ready`). -/
def CeOk (ls : LogState) (ce : List EntryM) : Prop :=
  ∀ e, ce.getLast? = some e →
    uint.Z ls.applying < uint.Z e.Index' ∧ uint.Z e.Index' ≤ uint.Z ls.committed ∧
    uint.Z e.Index' = uint.Z ls.applying + (ce.length : Int)

theorem ceOk_of_prefix (ls : LogState) (ce : List EntryM)
    (Hidx : LogIndicesOk ls.prev (ls.sents ++ ls.uents))
    (Hle : uint.Z ls.prev.index' ≤ uint.Z ls.applying ∧ uint.Z ls.applying ≤ uint.Z ls.committed)
    (Hnw : uint.Z ls.committed + 1 < 2 ^ 64)
    (Hce : ce <+: logCommittedEnts ls) : CeOk ls ce := by
  intro e Hl
  unfold logCommittedEnts plogFrom at Hce
  have Hk : (uint.Z (ls.applying + W64 1) - uint.Z ls.prev.index' - 1).toNat
      = (uint.Z ls.applying - uint.Z ls.prev.index').toNat := by word
  rw [Hk] at Hce
  obtain ⟨ce0, rfl⟩ := List.getLast?_eq_some_iff.1 Hl
  have Hlen := Hce.length_le
  simp only [List.length_append, List.length_singleton, List.length_take] at Hlen
  have Hlk : (ce0 ++ [e])[ce0.length]? = some e := by simp
  have H1 := prefix_getElem? Hce Hlk
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at H1
  have H2 := Hidx _ _ H1
  push_cast at H2
  simp only [List.length_append, List.length_singleton]
  omega

/-! ### The outbox, pure (2026-10-16, stage R5)

`outboxRel` (`InvRaftPhys.lean`) owns the queued messages; `outboxRelP` is what it says of their
states, which `ownRaftPhysReady` keeps once the messages are handed out. -/

/-- The pure part of `outboxRel`: the outbox `o` is, up to permutation, what the two queues'
messages contribute (`msgAbs`). -/
def outboxRelP (o : List Msg) (ms1 ms2 : List QMsg) : Prop :=
  ∃ (as1 as2 : List (Option Msg)), o ≡ₚ absList as1 ++ absList as2 ∧
    List.Forall₂ (fun q a => msgAbs q.st a) ms1 as1 ∧ List.Forall₂ (fun q a => msgAbs q.st a) ms2 as2

-- (2026-10-26, raft's signature, stage 1) `RespType` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (2026-10-26, raft's signature, stage 1) `readyDq` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

/-- `msgsAfterAppend`'s messages to the node itself, which `acceptReady` queues. -/
def isSelfQ (id : w64) (q : QMsg) : Bool := decide (q.st.msg.To' = id)

/-- (2026-11-11, trace-check Q8 stage 1 slice 28n) **The messages handed out and the self-addressed
ones are among the queues** (`ownRaftPhysReady`'s `Hmslen`, until then only `ms.length ≤
ms1.length + ms2.length`): `readyWithoutAccept` hands out `ms1` and `msgsAfterAppend`'s messages to
others, and `acceptReady` keeps those to itself; a stale `Ready` hands out none. A traced `Ready`'s
tokens, one per queued message, are split along it (`acceptReady`). -/
def MsSub (id : w64) (ms ms1 ms2 : List QMsg) : Prop :=
  (ms ++ ms2.filter (fun q => isSelfQ id q)).Subperm (ms1 ++ ms2)

theorem MsSub.length_le {id : w64} {ms ms1 ms2 : List QMsg} (h : MsSub id ms ms1 ms2) :
    ms.length ≤ ms1.length + ms2.length := by
  unfold MsSub at h
  have h' : (ms ++ ms2.filter (fun q => isSelfQ id q)).length ≤ (ms1 ++ ms2).length :=
    _root_.List.Subperm.length_le h
  simp only [List.length_append] at h'
  omega

theorem MsSub.nil (id : w64) (ms1 ms2 : List QMsg) : MsSub id [] ms1 ms2 := by
  unfold MsSub
  rw [List.nil_append]
  exact ((List.filter_sublist).trans (List.sublist_append_right ms1 ms2)).subperm

theorem MsSub.ready (id : w64) (ms1 ms2 : List QMsg) :
    MsSub id (ms1 ++ ms2.filter (fun q => !isSelfQ id q)) ms1 ms2 := by
  unfold MsSub
  rw [List.append_assoc]
  refine (List.Perm.append_left ms1 ?_).subperm
  exact (List.perm_append_comm.trans (List.filter_append_perm (fun q => isSelfQ id q) ms2))

/-- (D22 S-d3a, 2026-10-21) The log of a computed `Ready`: as it was, or once handed out (`h`) the
batch recorded as the application's (`logHanded`) and, with a snapshot (`lt`), the storage lent
(`ownRaftLog_lend`); (U8 v2) and the terms of the committed log handed out certified up to `dk`
(`ownRaftLog_certify`). -/
def rdyLog (h lt : Bool) (ls : LogState) (dk : Nat := ls.dtk) : LogState :=
  if h then logHanded (if lt then lendLog { ls with dtk := dk } else { ls with dtk := dk }) else ls

/-- (D22 S-d4; here since U8 v2) The committed log handed out after a `Ready` of the committed
entries `ce` and the loan `L`: `d ++ ce`, or with a snapshot the committed log up to it. -/
def dlvAfter (d ce : List EntryM) : Option SnapLoan → List EntryM
  | none => d ++ ce
  | some l => l.dlv

/-- (D22 S-d3a) What a snapshot `Ready` records of its loan (`SnapLoan`) at the node's state `s`:
the snapshot pending and not in progress, a snapshot the node may send, past index `0`; the
storage's floor; no committed entries handed out (`nextCommittedEnts`), the committed log up to the
snapshot extending `delivered`, `applying` at most the snapshot's index; and the batch handed out
the whole log after the snapshot (`ownRaftLog_snap_next`). -/
def SnapRdy (rs : RNState) (ce : List EntryM) (l : SnapLoan) (s : NState) : Prop :=
  s.logst.snap = some (snapId l.snap) ∧ s.logst.sip = false ∧
  snapTrip l.snap l.snap.Metadata'.ConfState'.lists ∈ s.logst.ksn ∧
  0 < uint.Z l.snap.Metadata'.Index' ∧ l.fl = s.logst.fl ∧ ce = [] ∧
  rs.delivered <+: l.dlv ∧ l.dlv.length = (uint.Z l.snap.Metadata'.Index').toNat ∧
  -- (D22 S-r, 2026-10-21) strictly: `applying` stays below a pending snapshot (`SipOk`)
  uint.Z s.logst.applying < uint.Z l.snap.Metadata'.Index' ∧
  nextUnstable s.logst = s.logst.sents ++ s.logst.uents ∧
  -- (2026-10-28, stage U0) its `ConfState` naming a node (`pendKsn`)
  ∃ x, l.snap.Metadata'.ConfState'.lists.Has x

end pure

section rawnodeReady
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
variable {sz : Bool}

/-- (2026-11-11, trace-check Q8 stage 1 slice 28n) **The trace logger, in either mode**, before a
`Ready` opens the struct (`ownRaftPhysReady`'s `Hf_traceLogger`): untraced, the struct's nil logger
(`ownRaftPhysC_traceLogger`); traced, the capability's field (`rnTrace`), whose contract
`TraceLoggerOkS` does not constrain. -/
theorem ownRaftPhysC_traceLoggerS (γ : RaftNames) (c : CfgM) {V : GSet w64} (r : Loc) (id : w64)
    {dl : List EntryM} (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗ rnTrace γ r id c dl s -∗
      ∃ tl : GoInterface, r.[raft, go!"traceLogger"] ↦□ tl ∗ ⌜TraceLoggerOkS s.gh.tr tl⌝ ∗
        ownRaftPhysCV c V r id s ∗ rnTrace γ r id c dl s := by
  cases htr : s.gh.tr with
  | none =>
    iintro Hphys Htr
    icases ownRaftPhysC_traceLogger (c := c) (V := V) r id s htr $$ Hphys with ⟨%tl, #Htl, %Hok, Hphys⟩
    iexists tl
    iframe Htl Hphys Htr
    ipureintro; exact Hok
  | some γd =>
    iintro Hphys Htr
    iunfold rnTrace at Htr
    rw [htr]
    simp only []
    icases Htr with ⟨%Hpv, %Hpure, #Hcq, #Hns, %b, %hb, Hcap⟩
    iunfold trCapB at Hcap
    icases Hcap with ⟨%tn, %C, %tl, %cs, %P, #Hdir, %Hpf, #Htl, Hrest⟩
    iexists tl
    iframe Htl Hphys
    isplitr
    · ipureintro; trivial
    iunfold rnTrace
    rw [htr]
    simp only []
    iframe Hcq Hns
    isplitr
    · ipureintro; exact Hpv
    isplitr
    · ipureintro; exact Hpure
    iexists b
    isplitr
    · ipureintro; exact hb
    iunfold trCapB
    iexists tn, C, tl, cs, P
    iframe Hdir Htl Hrest
    ipureintro; exact Hpf

/-- (2026-11-11, trace-check Q8 stage 1 slice 28n) **A message a `Ready` hands out, its token**
(`RawNode.acceptReady.spec`'s post): nothing untraced; at a traced cluster the receiver's `recvTokOf`
(the `Ready` line's, `trCap_fire_ready`), which the node API passes to the message's `Step`.
(2026-11-12, trace-check implementation step 3; design §3.6) And its type, one a traced node hands
out (`TrSent`): the same body as `trTokR`'s, the escrow's slots' (`rnTrace`'s clause (b) on the
outbox, `XfOk`'s traced clause on the untyped queued messages). -/
def readyTok (γ : RaftNames) (st : MsgSt) : IProp GF :=
  match γ.reTrace with
  | none => iprop(True)
  | some γd => iprop(⌜TrSent st⌝ ∗ recvTokOf γd st.msg st.ents st.ctx ∗ trFromOk γd st)

theorem readyToks_none {A : Type} (γ : RaftNames) (f : A → MsgSt) (l : List A) (h : γ.reTrace = none) :
    ⊢ [∗list] x ∈ l, readyTok (GF := GF) γ (f x) := by
  induction l with
  | nil => exact BigSepL.bigSepL_nil.2
  | cons x l ih =>
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · unfold readyTok; rw [h]; itrivial
    · iapply ih

/-- A pure fact of every element, out of a big separating conjunction. -/
theorem bigSepL_pure_drop {A : Type} (φ : A → Prop) (P : A → IProp GF) :
    ∀ (l : List A), ([∗list] x ∈ l, iprop(⌜φ x⌝ ∗ P x)) ⊢ [∗list] x ∈ l, P x := by
  intro l
  induction l with
  | nil => iintro _; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons x l ih =>
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨-, Hx⟩, H⟩
    iapply BigSepL.bigSepL_cons.2
    iframe Hx
    iapply ih $$ H

/-- A pure fact of every element, into a big separating conjunction. -/
theorem bigSepL_pure_and {A : Type} (φ : A → Prop) (P : A → IProp GF) :
    ∀ (l : List A), (∀ x ∈ l, φ x) → ([∗list] x ∈ l, P x) ⊢ [∗list] x ∈ l, iprop(⌜φ x⌝ ∗ P x) := by
  intro l
  induction l with
  | nil => intro _; iintro _; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons x l ih =>
    intro hl
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hx, H⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hx]
    · iframe Hx; ipureintro; exact hl x List.mem_cons_self
    · iapply ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) $$ H

/-- (2026-11-12, trace-check step 4) The right conjunct of every element dropped. -/
theorem bigSepL_sep_dropR {A : Type} (P Q : A → IProp GF) :
    ∀ (l : List A), ([∗list] x ∈ l, iprop(P x ∗ Q x)) ⊢ [∗list] x ∈ l, P x := by
  intro l
  induction l with
  | nil => iintro _; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons x l ih =>
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨Hx, -⟩, H⟩
    iapply BigSepL.bigSepL_cons.2
    iframe Hx
    iapply ih $$ H

/-- (2026-11-12, trace-check step 4) A persistent fact of every element, added on the right. -/
theorem bigSepL_sep_addR {A : Type} (P Q : A → IProp GF) (R : IProp GF) [Persistent R] :
    ∀ (l : List A), (∀ x ∈ l, R ⊢ Q x) → R ⊢ ([∗list] x ∈ l, P x) -∗ [∗list] x ∈ l, iprop(P x ∗ Q x) := by
  intro l
  induction l with
  | nil => intro _; iintro _ _; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons x l ih =>
    intro hl
    iintro #HR H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hx, H⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hx]
    · iframe Hx; iapply (hl x List.mem_cons_self) $$ HR
    · iapply (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))) $$ HR H

/-- (U8 v2, 2026-10-29) **Raft's certified terms of the entries `L` at the indices `n+1, n+2, …`**
(persistent; raft-final, 2026-10-29: moved here from `ApiVocab.lean`, internal): the key of `sn.gd` at each index is its entry's term (`raftDL`'s first reading). -/
def dlvKeysAt (sn : StorNames) (n : Nat) (L : List EntryM) : IProp GF :=
  iprop([∗list] j ↦ e ∈ L, (n + j + 1) ↪[sn.gd]□ e.Term')

instance dlvKeysAt_pers (sn : StorNames) (n : Nat) (L : List EntryM) :
    Persistent (dlvKeysAt (GF := GF) sn n L) := by
  unfold dlvKeysAt; infer_instance

/-- ... of a committed log `ds` from its start: what a `Ready` certifies for its committed entries
(`ownRaftLog_certify`), which the driver keeps with the committed log delivered (the API's
`deliveredLogLb`); the storage contract's `DL` is read from it. -/
abbrev dlvKeys (sn : StorNames) (ds : List EntryM) : IProp GF := dlvKeysAt sn 0 ds

theorem dlvKeysAt_nil (sn : StorNames) (n : Nat) : ⊢ dlvKeysAt (GF := GF) sn n [] := by
  unfold dlvKeysAt; iapply (BigSepL.bigSepL_nil (Φ := fun j (e : EntryM) =>
    iprop((n + j + 1) ↪[sn.gd]□ e.Term' : IProp GF))).2; iempintro

theorem dlvKeysAt_app (sn : StorNames) (n : Nat) (a b : List EntryM) :
    dlvKeysAt (GF := GF) sn n (a ++ b) ⊣⊢ dlvKeysAt sn n a ∗ dlvKeysAt sn (n + a.length) b := by
  unfold dlvKeysAt
  refine (BigSepL.bigSepL_append (Φ := fun j (e : EntryM) =>
    iprop((n + j + 1) ↪[sn.gd]□ e.Term' : IProp GF))).trans ?_
  have : (fun j (e : EntryM) => iprop((n + (j + a.length) + 1) ↪[sn.gd]□ e.Term' : IProp GF)) =
      (fun j (e : EntryM) => iprop((n + a.length + j + 1) ↪[sn.gd]□ e.Term' : IProp GF)) := by
    funext j e; rw [show n + (j + a.length) + 1 = n + a.length + j + 1 by omega]
  simp only [this]
  exact .rfl

/-- A key out of the certified terms. -/
theorem dlvKeysAt_lookup (sn : StorNames) (n : Nat) (L : List EntryM) (j : Nat) (e : EntryM)
    (h : L[j]? = some e) :
    dlvKeysAt (GF := GF) sn n L ⊢ (n + j + 1) ↪[sn.gd]□ e.Term' := by
  unfold dlvKeysAt
  iintro #H
  iapply (BigSepL.bigSepL_lookup (Φ := fun j (e : EntryM) =>
    iprop((n + j + 1) ↪[sn.gd]□ e.Term' : IProp GF)) h) $$ H


/-- A queued message's ownership (out_size C3: at a content, `msgOwnZ`, under the node's flag). -/
abbrev qOwn (sz : Bool) (q : QMsg) : IProp GF := msgOwnZ sz q.loc (DFrac.own 1) q.st

/-- A self-addressed `msgsAfterAppend` message, owned (`emp` for any other). -/
def selfOwn (sz : Bool) (id : w64) (q : QMsg) : IProp GF :=
  if isSelfQ id q then qOwn sz q else iprop(emp)

/-- Half of a `msgsAfterAppend` message to another node (`emp` for a self-addressed one):
what the node keeps of the responses a `Ready` hands out. -/
def otherHalf (id : w64) (q : QMsg) : IProp GF :=
  if isSelfQ id q then iprop(emp) else msgOwn q.loc (DFrac.own (1 : Qp).half) q.st

/-- Half of a response (`emp` for any other message): what is kept of a message handed out at
`readyDq`. -/
def respHalf (q : QMsg) : IProp GF :=
  if RespType q.st.msg.Type' then msgOwn q.loc (DFrac.own (1 : Qp).half) q.st else iprop(emp)

theorem dfrac_half_half : (DFrac.own (1 : Qp).half • DFrac.own (1 : Qp).half : DFrac) = DFrac.own 1 := by
  rw [DFrac.op_own, Qp.half_add_half]

/-- A message handed out: at `readyDq`, the other half (`respHalf`) kept. -/
theorem qOwn_ready (q : QMsg) :
    qOwn (GF := GF) sz q ⊢ msgOwnZ sz q.loc (readyDq q.st) q.st ∗ respHalf q := by
  iintro H
  unfold readyDq respHalf
  by_cases h : RespType q.st.msg.Type'
  · simp only [h, ↓reduceIte]
    iapply msgOwnZ_halves sz q.loc q.st $$ H
  · simp only [h, ↓reduceIte]
    iframe H

/-- ... and back. -/
theorem qOwn_unready (q : QMsg) :
    msgOwnZ (GF := GF) sz q.loc (readyDq q.st) q.st ∗ respHalf q ⊢ qOwn sz q := by
  iintro ⟨H1, H2⟩
  unfold readyDq respHalf
  by_cases h : RespType q.st.msg.Type'
  · simp only [h, ↓reduceIte]
    unfold qOwn
    iapply msgOwnZ_unhalves sz q.loc q.st
    iframe H1 H2
  · simp only [h, ↓reduceIte]
    iexact H1

/-- Owning a queue's messages is owning the self-addressed ones and the others (2026-10-16). -/
theorem qOwns_self_split (id : w64) (l : List QMsg) :
    ([∗list] q ∈ l, qOwn (GF := GF) sz q) ⊣⊢
      ([∗list] q ∈ l, selfOwn sz id q) ∗ [∗list] q ∈ l.filter (fun q => !isSelfQ id q), qOwn sz q := by
  induction l with
  | nil => simp only [List.filter_nil]; exact ⟨by iintro -; isplitl <;> iempintro, by iintro -; iempintro⟩
  | cons q l ih =>
    by_cases h : isSelfQ id q = true
    · simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      constructor
      · iintro H
        icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hq, H⟩
        icases ih.1 $$ H with ⟨H1, H2⟩
        iframe H2
        iapply BigSepL.bigSepL_cons.2
        iframe H1
        unfold selfOwn; simp only [h, ↓reduceIte]; iexact Hq
      · iintro ⟨H1, H2⟩
        icases BigSepL.bigSepL_cons.1 $$ H1 with ⟨Hq, H1⟩
        iapply BigSepL.bigSepL_cons.2
        isplitl [Hq]
        · unfold selfOwn; simp only [h, ↓reduceIte]; iexact Hq
        iapply ih.2; iframe H1 H2
    · simp only [List.filter_cons, h, Bool.not_false, ↓reduceIte]
      constructor
      · iintro H
        icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hq, H⟩
        icases ih.1 $$ H with ⟨H1, H2⟩
        isplitl [H1]
        · iapply BigSepL.bigSepL_cons.2
          iframe H1
          unfold selfOwn; simp only [h, Bool.false_eq_true, ↓reduceIte]; iempintro
        iapply BigSepL.bigSepL_cons.2
        iframe Hq H2
      · iintro ⟨H1, H2⟩
        icases BigSepL.bigSepL_cons.1 $$ H1 with ⟨-, H1⟩
        icases BigSepL.bigSepL_cons.1 $$ H2 with ⟨Hq, H2⟩
        iapply BigSepL.bigSepL_cons.2
        iframe Hq
        iapply ih.2; iframe H1 H2

/-- The messages to others, owned, are their halves twice. -/
theorem qOwns_other_halves (id : w64) (l : List QMsg) :
    ([∗list] q ∈ l.filter (fun q => !isSelfQ id q), msgOwnZ (GF := GF) sz q.loc (DFrac.own (1 : Qp).half) q.st) ∗
      ([∗list] q ∈ l, otherHalf id q) ⊣⊢
      [∗list] q ∈ l.filter (fun q => !isSelfQ id q), qOwn sz q := by
  induction l with
  | nil => simp only [List.filter_nil]; exact ⟨by iintro -; iempintro, by iintro -; isplitl <;> iempintro⟩
  | cons q l ih =>
    by_cases h : isSelfQ id q = true
    · simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      constructor
      · iintro ⟨H1, H2⟩
        icases BigSepL.bigSepL_cons.1 $$ H2 with ⟨-, H2⟩
        iapply ih.1; iframe H1 H2
      · iintro H
        icases ih.2 $$ H with ⟨H1, H2⟩
        iframe H1
        iapply BigSepL.bigSepL_cons.2
        iframe H2
        unfold otherHalf; simp only [h, ↓reduceIte]; iempintro
    · simp only [List.filter_cons, h, Bool.not_false, ↓reduceIte]
      have e := dfrac_half_half
      constructor
      · iintro ⟨H1, H2⟩
        icases BigSepL.bigSepL_cons.1 $$ H1 with ⟨Hq1, H1⟩
        icases BigSepL.bigSepL_cons.1 $$ H2 with ⟨Hq2, H2⟩
        iapply BigSepL.bigSepL_cons.2
        isplitl [Hq1 Hq2]
        · unfold otherHalf; simp only [h, Bool.false_eq_true, ↓reduceIte]
          unfold qOwn
          iapply msgOwnZ_unhalves sz q.loc q.st
          iframe Hq1 Hq2
        iapply ih.1; iframe H1 H2
      · iintro H
        icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hq, H⟩
        icases ih.2 $$ H with ⟨H1, H2⟩
        icases msgOwnZ_halves sz q.loc q.st $$ Hq with ⟨Hq1, Hq2⟩
        isplitl [Hq1 H1]
        · iapply BigSepL.bigSepL_cons.2; iframe Hq1 H1
        iapply BigSepL.bigSepL_cons.2
        iframe H2
        unfold otherHalf; simp only [h, Bool.false_eq_true, ↓reduceIte]; iexact Hq2

/-- `msgQ`s are the messages owned and their contributions (out_size C3: at contents, `qOwn`). -/
theorem msgQs_split (l : List QMsg) (as_ : List (Option Msg)) :
    ([∗list] _k ↦ q;a ∈ l;as_, msgQ (GF := GF) sz q a) ⊣⊢
      ⌜List.Forall₂ (fun q a => msgAbs q.st a) l as_⌝ ∗ [∗list] q ∈ l, qOwn sz q := by
  induction l generalizing as_ with
  | nil =>
    cases as_ with
    | nil =>
      constructor
      · iintro -; isplitr
        · ipureintro; exact List.Forall₂.nil
        · iempintro
      · iintro -; iapply (BigSepL2.bigSepL2_nil (Φ := fun _ q a => msgQ (GF := GF) sz q a)).2; iempintro
    | cons a as' =>
      constructor
      · iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl
      · iintro ⟨%H, -⟩; cases H
  | cons q l ih =>
    cases as_ with
    | nil =>
      constructor
      · iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl
      · iintro ⟨%H, -⟩; cases H
    | cons a as' =>
      constructor
      · iintro H
        icases (BigSepL2.bigSepL2_cons (Φ := fun _ q a => msgQ (GF := GF) sz q a)).1 $$ H with ⟨Hq, H⟩
        icases (ih as').1 $$ H with ⟨%Hf, H⟩
        unfold msgQ
        icases Hq with ⟨Hq, %Ha⟩
        isplitr
        · ipureintro; exact List.Forall₂.cons Ha Hf
        iapply BigSepL.bigSepL_cons.2; iframe Hq H
      · iintro ⟨%Hf, H⟩
        icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hq, H⟩
        cases Hf with
        | cons Ha Hf =>
          iapply (BigSepL2.bigSepL2_cons (Φ := fun _ q a => msgQ (GF := GF) sz q a)).2
          isplitl [Hq]
          · unfold msgQ; iframe Hq; ipureintro; exact Ha
          iapply (ih as').2
          isplitr
          · ipureintro; exact Hf
          iframe H

/-- `outboxRel` is its pure part and the messages owned (2026-10-16, stage R5; out_size C3: at
contents). -/
theorem outboxRel_split (o : List Msg) (ms1 ms2 : List QMsg) :
    outboxRel (GF := GF) sz o ms1 ms2 ⊢
      ⌜outboxRelP o ms1 ms2⌝ ∗ ([∗list] q ∈ ms1, qOwn sz q) ∗ [∗list] q ∈ ms2, qOwn sz q := by
  iintro H
  unfold outboxRel
  icases H with ⟨%as1, %as2, %Ho, H1, H2⟩
  icases (msgQs_split ms1 as1).1 $$ H1 with ⟨%Hf1, H1⟩
  icases (msgQs_split ms2 as2).1 $$ H2 with ⟨%Hf2, H2⟩
  iframe H1 H2
  ipureintro; exact ⟨as1, as2, Ho, Hf1, Hf2⟩

theorem outboxRel_join (o : List Msg) (ms1 ms2 : List QMsg) :
    ⌜outboxRelP o ms1 ms2⌝ ∗ ([∗list] q ∈ ms1, qOwn (GF := GF) sz q) ∗ ([∗list] q ∈ ms2, qOwn sz q) ⊢
      outboxRel sz o ms1 ms2 := by
  iintro ⟨%Hp, H1, H2⟩
  obtain ⟨as1, as2, Ho, Hf1, Hf2⟩ := Hp
  unfold outboxRel
  iexists as1, as2
  isplitr
  · ipureintro; exact Ho
  isplitl [H1]
  · iapply (msgQs_split ms1 as1).2; iframe H1; ipureintro; exact Hf1
  · iapply (msgQs_split ms2 as2).2; iframe H2; ipureintro; exact Hf2

omit [StorageModel GF] in
theorem mtypeOf_snap_eq (t : w32) (h : mtypeOf t = some .snap) : t = MsgSnap := by
  have h7 : uint.Z t = 7 := by
    unfold mtypeOf at h
    split at h <;> first | (cases h; done) | assumption | (simp at h)
  show t = W32 7
  word

/-- (D22 S-b′3, 2026-10-20) A queued message's certificate: none but a `MsgSnap`'s, whose
snapshot is certified (`raftSnapCert`); vacuous in the no-snapshot mode. What a `Ready` gets from
the storage's registry (`qSrc`) through the certificate link (`qCert_of_src`). -/
def qCert (γ : RaftNames) (q : QMsg) : IProp GF :=
  iprop(⌜γ.reNoSnap = true⌝ ∨ ⌜q.st.msg.Type' ≠ MsgSnap⌝ ∨ ∃ sv : SnapshotM, ⌜q.st.snap = some sv⌝ ∗
    raftSnapCertD γ (snapTrip sv sv.Metadata'.ConfState'.lists))

instance qCert_pers (γ : RaftNames) (q : QMsg) : Persistent (qCert (GF := GF) γ q) := by
  unfold qCert; infer_instance

/-- The queues' (`ownRaftPhys`'s `Hscert`, through the link). -/
def qCerts (γ : RaftNames) (l : List QMsg) : IProp GF := iprop([∗list] q ∈ l, qCert γ q)

instance qCerts_pers (γ : RaftNames) (l : List QMsg) : Persistent (qCerts (GF := GF) γ l) := by
  unfold qCerts; infer_instance

theorem qCerts_mem (γ : RaftNames) (l : List QMsg) (q : QMsg) (h : q ∈ l) :
    qCerts (GF := GF) γ l ⊢ qCert γ q := by
  unfold qCerts
  iintro #H
  ihave ⟨#Hq, -⟩ := BigSepL.bigSepL_mem_acc h $$ H
  iexact Hq

theorem qCerts_nil (γ : RaftNames) : ⊢ qCerts (GF := GF) γ [] := by
  unfold qCerts; iapply (BigSepL.bigSepL_nil (Φ := fun _ q => qCert (GF := GF) γ q)).2; iempintro

/-- A queued message's certificate's source, through the certificate link (U8 v2: over the
storage's names, `svCert`/`ksnCert`). -/
theorem qCert_of_src (γ : RaftNames) (sn : StorNames) (q : QMsg)
    (E : CoPset) (hE : ↑(raftCertN γ) ⊆ E) :
    ⊢ certLink (GF := GF) γ sn -∗ qSrc sn q ={E}=∗ qCert γ q := by
  iintro #Hok #Hs
  unfold qCert
  iunfold certLink at Hok
  icases Hok with ⟨#Hok, -⟩
  iunfold qSrc at Hs
  iunfold tsSrc at Hs
  icases Hs with (%Hn | ⟨%sv, %Hsv, #Hc⟩)
  · imodintro; iright; ileft; ipureintro; exact Hn
  iunfold storCertOk at Hok
  icases Hok with ⟨#Hsv', #Hks, -⟩
  ihave Hc' : |={E}=> raftSnapCertD γ (snapTrip sv sv.Metadata'.ConfState'.lists) $$ [Hc]
  · icases Hc with (#Hc | ⟨#Hc, -⟩)
    · iapply Hsv' $$ %_ %E %hE Hc
    · iapply Hks $$ %_ %E %hE Hc
  imod Hc' with #Hc'
  imodintro
  iright; iright
  iexists sv
  iframe Hc'
  ipureintro; exact Hsv

theorem qCerts_of_srcs (γ : RaftNames) (sn : StorNames) (l : List QMsg)
    (E : CoPset) (hE : ↑(raftCertN γ) ⊆ E) :
    ⊢ certLink (GF := GF) γ sn -∗ qSrcs sn l ={E}=∗ qCerts γ l := by
  induction l with
  | nil => iintro _ _; imodintro; iapply qCerts_nil
  | cons q l ih =>
    iintro #Hl #Hs
    iunfold qSrcs at Hs
    icases BigSepL.bigSepL_cons.1 $$ Hs with ⟨#Hq, #Hs⟩
    imod qCert_of_src γ sn q E hE $$ Hl Hq with #Hq'
    imod ih $$ Hl [Hs] with #Hl'
    · unfold qSrcs; iexact Hs
    imodintro
    unfold qCerts
    iapply BigSepL.bigSepL_cons.2
    iframe Hq'
    iexact Hl'

/-- (2026-10-28, the conf-change decision switch) The certificates of the snapshots the log knows
(`LogState.ksn`, `ownRaftLog`'s `Hkcert`), raft's, through the certificate link: what a `Ready`
handing out a pending snapshot reads its decisions from (`raftSnapCert_decs`). (U8 v2: over the
pins, `ksnCerts`.) -/
theorem ksnCerts_of_ok (γ : RaftNames) (sn : StorNames) (ks : List SnapTrip)
    (E : CoPset) (hE : ↑(raftCertN γ) ⊆ E) :
    ⊢ storCertOk (GF := GF) γ sn -∗ ksnCerts sn ks ={E}=∗
      [∗list] k ∈ ks, raftSnapCert γ k := by
  induction ks with
  | nil => iintro _ _; imodintro; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons k ks ih =>
    iintro #Hok #Hs
    ihave #Hok' := Hok
    iunfold storCertOk at Hok'
    icases Hok' with ⟨-, #Hreg, -⟩
    iunfold ksnCerts at Hs
    icases BigSepL.bigSepL_cons.1 $$ Hs with ⟨#Hk, #Hs⟩
    imod Hreg $$ %k %E %hE Hk with #Hc
    iunfold raftSnapCertD at Hc
    icases Hc with ⟨#Hc, -⟩
    imod ih $$ Hok [Hs] with #Hr
    · unfold ksnCerts; iexact Hs
    imodintro
    iapply BigSepL.bigSepL_cons.2
    iframe Hc Hr

theorem ksnCerts_of_link (γ : RaftNames) (sn : StorNames) (ks : List SnapTrip)
    (E : CoPset) (hE : ↑(raftCertN γ) ⊆ E) :
    ⊢ certLink (GF := GF) γ sn -∗ ksnCerts sn ks ={E}=∗
      ⌜γ.reNoSnap = true⌝ ∨ [∗list] k ∈ ks, raftSnapCert γ k := by
  iintro #Hl #Hs
  iunfold certLink at Hl
  icases Hl with ⟨#Hl, -⟩
  imod ksnCerts_of_ok γ sn ks E hE $$ Hl Hs with #Hr
  imodintro; iright; iexact Hr

/-- Every concrete queue member has its corresponding protocol message in the outbox. -/
theorem outboxRelP_member {o : List Msg} {ms1 ms2 : List QMsg} {q : QMsg}
    (Hp : outboxRelP o ms1 ms2) (Hq : q ∈ ms1 ++ ms2) :
    ∃ a, msgAbs q.st a ∧ ∀ x ∈ a.toList, x ∈ o := by
  obtain ⟨as1, as2, Ho, Hf1, Hf2⟩ := Hp
  have hsub : ∀ (l : List QMsg) (as_ : List (Option Msg)),
      List.Forall₂ (fun q a => msgAbs q.st a) l as_ → q ∈ l →
      ∃ a, msgAbs q.st a ∧ ∀ x ∈ a.toList, x ∈ absList as_ := by
    intro l as_ hf hm
    induction hf with
    | nil => cases hm
    | @cons q' a' l' as' ha hf ih =>
      rcases List.mem_cons.1 hm with rfl | hm
      · refine ⟨a', ha, fun x hx => ?_⟩
        cases a' with
        | none => cases hx
        | some y =>
          simp only [Option.toList_some, List.mem_singleton] at hx
          subst hx; simp [absList]
      · obtain ⟨a, h1, h2⟩ := ih hm
        refine ⟨a, h1, fun x hx => ?_⟩
        have := h2 x hx
        cases a' <;> simp_all [absList]
  rcases List.mem_append.1 Hq with hm | hm
  · obtain ⟨a, h1, h2⟩ := hsub ms1 as1 Hf1 hm
    exact ⟨a, h1, fun x hx => Ho.symm.subset (List.mem_append_left _ (h2 x hx))⟩
  · obtain ⟨a, h1, h2⟩ := hsub ms2 as2 Hf2 hm
    exact ⟨a, h1, fun x hx => Ho.symm.subset (List.mem_append_right _ (h2 x hx))⟩

theorem outboxRelP_snapshot {o : List Msg} {ms1 ms2 : List QMsg} {q : QMsg} {sv : SnapshotM}
    (Hp : outboxRelP o ms1 ms2) (hq : q ∈ ms1 ++ ms2) (ht : q.st.msg.Type' = MsgSnap)
    (hsv : q.st.snap = some sv) : absSnap q.st.msg sv sv.Metadata'.ConfState'.lists ∈ o := by
  obtain ⟨a, ha, hin⟩ := outboxRelP_member Hp hq
  rcases ha with ⟨hn, -⟩ | ⟨ty, hty, hne, -⟩ | ⟨sv', -, hv, rfl⟩
  · rw [ht, mtypeOf_MsgSnap] at hn; cases hn
  · rw [ht, mtypeOf_MsgSnap] at hty; cases hty; exact False.elim (hne rfl)
  · cases hv.symm.trans hsv
    exact hin _ (by simp)

/-- (2026-12-01, #66 T2 phase 4b) **A queued message's F3** (`msgF3` of its abstraction), from the
outbox clause `MsgF3Q` (its entries, its snapshot, of its term, or its destination's response at the
term recorded in `NGhost.ak`) and the records' witnesses (`xfW`'s `akW`: an entered acknowledgement,
`ackFrag`). What a `Ready` gives each message it hands out (`isRaftMsg`'s last conjunct). -/
theorem msgF3_of_q (γ : RaftNames) (s : NState) (st : MsgSt) (a : Msg) (Hq : MsgF3Q s st)
    (Ha : msgAbs st (some a)) : xfW (GF := GF) γ s ⊢ msgF3 γ a := by
  iintro #Hxf
  have Hak : (s.gh.ak !! (st.msg.To', st.msg.Term')).isSome →
      ⊢ xfW (GF := GF) γ s -∗ ∃ i, ackFrag γ st.msg.To' st.msg.Term' i := by
    intro h
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
    unfold xfW akW
    iintro ⟨-, -, #Ha, -⟩
    iapply (BigSepM.bigSepM_lookup (Φ := fun (p : w64 × w64) _ =>
        iprop(∃ i : w64, ackFrag (GF := GF) γ p.1 p.2 i))
      (i := (st.msg.To', st.msg.Term')) hu) $$ Ha
  rcases Ha with ⟨-, h⟩ | ⟨ty, Hty, Hne, h⟩ | ⟨sv, Hty, Hsv, h⟩
  · cases h
  · cases h
    by_cases hty : ty = .app
    · subst hty
      rw [msgF3_absApp]
      rcases Hq.1 (mtypeOf_eq_app_of _ Hty) with Hall | Hr
      · ileft; ipureintro; exact Hall
      · iright; iapply Hak Hr $$ Hxf
    · iapply msgF3_of_ne γ _ ⟨hty, Hne⟩
  · cases h
    rw [msgF3_absSnap]
    rcases Hq.2 (mtypeOf_eq_snap_of _ Hty) with Hs | Hr
    · ileft; ipureintro; exact Int.le_of_eq (by rw [Hs sv Hsv])
    · iright; iapply Hak Hr $$ Hxf

/-- A queued message's contribution is in the outbox, so it was legitimately sent
(`isRaftMsg`, 2026-10-16): what `readyWithoutAccept` says of the messages it hands out, and
`acceptReady` of the self-addressed responses it queues. (D22 S-b′3) With its certificate
(`qCert`). -/
theorem outboxRelP_isRaftMsg (γ : RaftNames) (id : w64) (s : NState) (o : List Msg)
    (ms1 ms2 : List QMsg) (q : QMsg)
    (Hp : outboxRelP o ms1 ms2) (Hq : q ∈ ms1 ++ ms2)
    -- (2026-10-19, D21 M3) no snapshot in the outbox in the no-snapshot mode (`LogNsOk`)
    (Hns : γ.reNoSnap = true → ∀ x ∈ o, x.ty ≠ .snap)
    -- (raft-final, 2026-10-29: the design's §2.6) `XfOk`'s clauses 1-3 of the message: its shape,
    -- a `MsgApp` the node's own, a stamped `MsgTransferLeader` recorded in `NGhost.xw`
    (Hsh : SentMsgShape q.st) (Hfr : replicationFrom id q.st)
    (Hxw : q.st.msg.Type' = MsgTransferLeader → q.st.msg.Term' ≠ W64 0 →
      (s.gh.xw !! (q.st.msg.To', q.st.msg.Term')).isSome)
    -- (antithesis parity B1, option (b)) a `MsgTimeoutNow` recorded in `NGhost.xt` (`XQOk`)
    (Hxt : q.st.msg.Type' = MsgTimeoutNow → (s.gh.xt !! (q.st.msg.To', q.st.msg.Term')).isSome)
    -- (Q8 stage 1 slice 10) in a traced cluster, the outbox's numbers (`NsLink`'s `OutTr`)
    (Htr : ∀ x ∈ o, MsgTrOk γ x)
    -- (restart S7.3, 2026-11-14) a `MsgSnap` not to the node (`send`'s panic)
    (Hsn : SnapNotSelf id q.st)
    -- (2026-12-01, T2 phase 4b) the outbox's F3 clause (`XQOk`'s `MsgF3Q`)
    (Hf3 : MsgF3Q s q.st) :
    ([∗list] x ∈ o, isMessage (GF := GF) γ x) ⊢ qCert γ q -∗ xfW γ s -∗ isRaftMsg γ id q.st := by
  obtain ⟨a, Ha, Hin⟩ := outboxRelP_member Hp Hq
  have Hnsnap : γ.reNoSnap = true → q.st.msg.Type' ≠ MsgSnap := by
    intro hns hty
    rcases Ha with ⟨Hn, -⟩ | ⟨ty', Hty', Hne, -⟩ | ⟨sv, -, -, rfl⟩
    · rw [hty, mtypeOf_MsgSnap] at Hn; cases Hn
    · rw [hty, mtypeOf_MsgSnap] at Hty'; cases Hty'; exact Hne rfl
    · exact Hns hns _ (Hin (absSnap q.st.msg sv sv.Metadata'.ConfState'.lists) (by simp)) rfl
  iintro #Ho #Hqc #Hxf
  unfold isRaftMsg
  isplitr
  · ipureintro; exact Hsh
  isplitr
  · iexists a
    isplitr
    · ipureintro; exact Ha
    cases a with
    | none => simp only [Option.toList_none]; iapply BigSepL.bigSepL_nil.2; iempintro
    | some x =>
      simp only [Option.toList_some]
      iapply BigSepL.bigSepL_singleton.2
      ihave #Hx := (BigSepL.bigSepL_mem (Φ := fun x => isMessage (GF := GF) γ x)
        (Hin x (by simp))) $$ Ho
      iapply isMessageC_intro γ x (Htr x (Hin x (by simp))) $$ Hx
      -- (D22 S-b′3) the certificate: none but a snapshot's, the queue's
      unfold qCert
      iunfold raftSnapCertD at Hqc
      icases Hqc with (%Hns' | %Hne | ⟨%sv, %Hsv, ⟨#Hc, -⟩⟩)
      · iapply msgCert_of_ne
        exact Hns Hns' x (Hin x (by simp))
      · iapply msgCert_of_ne
        rcases Ha with ⟨-, h⟩ | ⟨ty', -, Hne', h⟩ | ⟨sv', Hty', -, -⟩
        · cases h
        · cases h; simp [absMsg, absMsgFrom, Hne']
        · exact absurd (mtypeOf_snap_eq _ Hty') Hne
      · rcases Ha with ⟨-, h⟩ | ⟨ty', -, Hne', h⟩ | ⟨sv', -, Hs', h⟩
        · cases h
        · iapply msgCert_of_ne; cases h; simp [absMsg, absMsgFrom, Hne']
        · cases h
          rw [Hsv] at Hs'; obtain rfl := Option.some.inj Hs'
          unfold msgCert; iright
          rw [show raftSnapCert (GF := GF) γ (msgSnapTrip (absSnap q.st.msg sv sv.Metadata'.ConfState'.lists)) =
            raftSnapCert γ (snapTrip sv sv.Metadata'.ConfState'.lists) from rfl]
          iexact Hc
  isplitr
  · -- (D22 S-r) the data certificate: the queue's, from the storage's registry
    unfold msgDat
    iintro !> %sv0 %Hsv0
    unfold qCert
    iunfold raftSnapCertD at Hqc
    icases Hqc with (%Hns' | %Hne | ⟨%sv, %Hsv, ⟨-, #Hd⟩⟩)
    · exact absurd Hsv0.1 (Hnsnap Hns')
    · exact absurd Hsv0.1 Hne
    · rw [Hsv] at Hsv0; obtain rfl := Option.some.inj Hsv0.2
      simp only [snapTrip, snapId]; iexact Hd
  isplitr
  · ipureintro; exact Hfr
  -- (raft-final) the stamped transfer request's witness, out of `xfW`
  isplitr
  rotate_left
  · isplitr
    · ipureintro; exact Hsn
    isplitr
    · ipureintro; exact Hnsnap
    -- (2026-12-01, T2 phase 4b) F3, from the outbox clause and `xfW`'s `akW`
    isplitr
    rotate_left
    · iintro !> %a0 %Ha0
      iapply msgF3_of_q γ s q.st a0 Hf3 Ha0 $$ Hxf
    -- (antithesis parity B1, option (b)) the timeout request's witness, out of `xfW`'s `xtW`
    imodintro
    iintro %Ht
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (Hxt Ht)
    unfold xfW xtW
    icases Hxf with ⟨-, #Hxt', -⟩
    ihave #Hl := (BigSepM.bigSepM_lookup (Φ := fun (p : w64 × w64) _ =>
        iprop(∃ i : w64, ⌜uint.Z i ≠ 0⌝ ∗ isAcked (GF := GF) γ p.1 p.2 i))
      (i := (q.st.msg.To', q.st.msg.Term')) hu) $$ Hxt'
    iexact Hl
  imodintro
  iintro %Ht
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (Hxw Ht.1 Ht.2)
  unfold xfW
  icases Hxf with ⟨#Hxw', -⟩
  ihave #Hl := (BigSepM.bigSepM_lookup (Φ := fun (p : w64 × w64) _ => isLeader (GF := GF) γ p.1 p.2)
    (i := (q.st.msg.To', q.st.msg.Term')) hu) $$ Hxw'
  iexact Hl

/-- (2026-11-01, durability stage II (k), fix C) `outboxRelP_isRaftMsg` from any persistent fact `R`
of the outbox's messages that gives the facts of those addressed as `q` is (for a leader's
messages to others, R9: `R x := ⌜x.dst ≠ id⌝ -∗ isMessage γ x`). -/
theorem outboxRelP_isRaftMsg_gen (γ : RaftNames) (id : w64) (s : NState) (o : List Msg)
    (ms1 ms2 : List QMsg) (q : QMsg) (R : Msg → IProp GF) [∀ x, Persistent (R x)]
    (HR : ∀ x, x.dst = q.st.msg.To' → R x ⊢ isMessage γ x)
    (Hp : outboxRelP o ms1 ms2) (Hq : q ∈ ms1 ++ ms2)
    -- (2026-10-19, D21 M3) no snapshot in the outbox in the no-snapshot mode (`LogNsOk`)
    (Hns : γ.reNoSnap = true → ∀ x ∈ o, x.ty ≠ .snap)
    -- (raft-final, 2026-10-29: the design's §2.6) `XfOk`'s clauses 1-3 of the message: its shape,
    -- a `MsgApp` the node's own, a stamped `MsgTransferLeader` recorded in `NGhost.xw`
    (Hsh : SentMsgShape q.st) (Hfr : replicationFrom id q.st)
    (Hxw : q.st.msg.Type' = MsgTransferLeader → q.st.msg.Term' ≠ W64 0 →
      (s.gh.xw !! (q.st.msg.To', q.st.msg.Term')).isSome)
    -- (antithesis parity B1, option (b)) a `MsgTimeoutNow` recorded in `NGhost.xt` (`XQOk`)
    (Hxt : q.st.msg.Type' = MsgTimeoutNow → (s.gh.xt !! (q.st.msg.To', q.st.msg.Term')).isSome)
    -- (Q8 stage 1 slice 10) in a traced cluster, the outbox's numbers (`NsLink`'s `OutTr`)
    (Htr : ∀ x ∈ o, MsgTrOk γ x)
    -- (restart S7.3, 2026-11-14) a `MsgSnap` not to the node (`send`'s panic)
    (Hsn : SnapNotSelf id q.st)
    -- (2026-12-01, T2 phase 4b) the outbox's F3 clause (`XQOk`'s `MsgF3Q`)
    (Hf3 : MsgF3Q s q.st) :
    ([∗list] x ∈ o, R x) ⊢ qCert γ q -∗ xfW γ s -∗ isRaftMsg γ id q.st := by
  obtain ⟨a, Ha, Hin⟩ := outboxRelP_member Hp Hq
  have Hnsnap : γ.reNoSnap = true → q.st.msg.Type' ≠ MsgSnap := by
    intro hns hty
    rcases Ha with ⟨Hn, -⟩ | ⟨ty', Hty', Hne, -⟩ | ⟨sv, -, -, rfl⟩
    · rw [hty, mtypeOf_MsgSnap] at Hn; cases Hn
    · rw [hty, mtypeOf_MsgSnap] at Hty'; cases Hty'; exact Hne rfl
    · exact Hns hns _ (Hin (absSnap q.st.msg sv sv.Metadata'.ConfState'.lists) (by simp)) rfl
  iintro #Ho #Hqc #Hxf
  unfold isRaftMsg
  isplitr
  · ipureintro; exact Hsh
  isplitr
  · iexists a
    isplitr
    · ipureintro; exact Ha
    cases a with
    | none => simp only [Option.toList_none]; iapply BigSepL.bigSepL_nil.2; iempintro
    | some x =>
      simp only [Option.toList_some]
      iapply BigSepL.bigSepL_singleton.2
      have Hxd : x.dst = q.st.msg.To' := by
        rcases Ha with ⟨-, h⟩ | ⟨ty', -, -, h⟩ | ⟨sv, -, -, h⟩ <;> cases h <;> rfl
      ihave #Hx0 := (BigSepL.bigSepL_mem (Φ := R) (Hin x (by simp))) $$ Ho
      ihave #Hx := HR x Hxd $$ Hx0
      iapply isMessageC_intro γ x (Htr x (Hin x (by simp))) $$ Hx
      -- (D22 S-b′3) the certificate: none but a snapshot's, the queue's
      unfold qCert
      iunfold raftSnapCertD at Hqc
      icases Hqc with (%Hns' | %Hne | ⟨%sv, %Hsv, ⟨#Hc, -⟩⟩)
      · iapply msgCert_of_ne
        exact Hns Hns' x (Hin x (by simp))
      · iapply msgCert_of_ne
        rcases Ha with ⟨-, h⟩ | ⟨ty', -, Hne', h⟩ | ⟨sv', Hty', -, -⟩
        · cases h
        · cases h; simp [absMsg, absMsgFrom, Hne']
        · exact absurd (mtypeOf_snap_eq _ Hty') Hne
      · rcases Ha with ⟨-, h⟩ | ⟨ty', -, Hne', h⟩ | ⟨sv', -, Hs', h⟩
        · cases h
        · iapply msgCert_of_ne; cases h; simp [absMsg, absMsgFrom, Hne']
        · cases h
          rw [Hsv] at Hs'; obtain rfl := Option.some.inj Hs'
          unfold msgCert; iright
          rw [show raftSnapCert (GF := GF) γ (msgSnapTrip (absSnap q.st.msg sv sv.Metadata'.ConfState'.lists)) =
            raftSnapCert γ (snapTrip sv sv.Metadata'.ConfState'.lists) from rfl]
          iexact Hc
  isplitr
  · -- (D22 S-r) the data certificate: the queue's, from the storage's registry
    unfold msgDat
    iintro !> %sv0 %Hsv0
    unfold qCert
    iunfold raftSnapCertD at Hqc
    icases Hqc with (%Hns' | %Hne | ⟨%sv, %Hsv, ⟨-, #Hd⟩⟩)
    · exact absurd Hsv0.1 (Hnsnap Hns')
    · exact absurd Hsv0.1 Hne
    · rw [Hsv] at Hsv0; obtain rfl := Option.some.inj Hsv0.2
      simp only [snapTrip, snapId]; iexact Hd
  isplitr
  · ipureintro; exact Hfr
  -- (raft-final) the stamped transfer request's witness, out of `xfW`
  isplitr
  rotate_left
  · isplitr
    · ipureintro; exact Hsn
    isplitr
    · ipureintro; exact Hnsnap
    -- (2026-12-01, T2 phase 4b) F3, from the outbox clause and `xfW`'s `akW`
    isplitr
    rotate_left
    · iintro !> %a0 %Ha0
      iapply msgF3_of_q γ s q.st a0 Hf3 Ha0 $$ Hxf
    -- (antithesis parity B1, option (b)) the timeout request's witness, out of `xfW`'s `xtW`
    imodintro
    iintro %Ht
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (Hxt Ht)
    unfold xfW xtW
    icases Hxf with ⟨-, #Hxt', -⟩
    ihave #Hl := (BigSepM.bigSepM_lookup (Φ := fun (p : w64 × w64) _ =>
        iprop(∃ i : w64, ⌜uint.Z i ≠ 0⌝ ∗ isAcked (GF := GF) γ p.1 p.2 i))
      (i := (q.st.msg.To', q.st.msg.Term')) hu) $$ Hxt'
    iexact Hl
  imodintro
  iintro %Ht
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (Hxw Ht.1 Ht.2)
  unfold xfW
  icases Hxf with ⟨#Hxw', -⟩
  ihave #Hl := (BigSepM.bigSepM_lookup (Φ := fun (p : w64 × w64) _ => isLeader (GF := GF) γ p.1 p.2)
    (i := (q.st.msg.To', q.st.msg.Term')) hu) $$ Hxw'
  iexact Hl

/-- The abstraction of a message `isRaftMsg` covers, for a type the model describes but a
snapshot (2026-10-16): what `raft.Step`'s `Hmsg` asks of it. -/
theorem isRaftMsg_isMessage (γ : RaftNames) (id : w64) (st : MsgSt) (ty : MsgType)
    (Hty : mtypeOf st.msg.Type' = some ty) (Hns : ty ≠ .snap) :
    isRaftMsg (GF := GF) γ id st ⊢ isMessage γ (absMsg ty st.msg st.ents st.ctx) := by
  iintro #H
  unfold isRaftMsg
  icases H with ⟨-, ⟨%a, %Ha, #H⟩, -⟩
  rcases Ha with ⟨Hn, -⟩ | ⟨ty', Hty', -, rfl⟩ | ⟨sv, Hs, -, -⟩
  · rw [Hty] at Hn; cases Hn
  · rw [Hty] at Hty'; cases Hty'
    simp only [Option.toList_some]
    ihave #H := BigSepL.bigSepL_singleton.1 $$ H
    iapply isMessageC_isMessage $$ H
  · rw [Hty] at Hs; cases Hs; exact absurd rfl Hns

/-- The raft struct at `s`, open as `ownRaftPhysC_view` opens it, with the messages of the
outbox handed out (to a `Ready`'s `Messages`, the slice `msl` holding the pointers of `ms`), and
the way back (`Hundo`): see the file header. Since 2026-10-10 also the ghost lower bounds
(`NGhost`, `Hgh_out`, `Hgh_unst`), and that the messages handed out are at most those queued
(`Hmslen`), which the wand `Hclose` lets raise (`ownRawNodeReady_abandon`). (2026-10-16, stage R5:
D8, the messages handed out; the queues `List QMsg`; the outbox relation pure (`Houtbox`,
`outboxRelP`) with the self-addressed `msgsAfterAppend` messages owned (`Hself`) and half of the
others (`Hother`); `Hundo` takes the handed-out messages back (at `readyDq`) and gives `r.msgs`'
slice and messages and the others' halves; the read states `readStatesPts`; `Hclose` as
`ownRaftPhysC_view`'s, the outbox owned.) -/
def ownRaftPhysReady (c : CfgM) (r : Loc) (id : w64) (s : NState) (msl : GoSlice)
    (ms : List QMsg) (h : Bool) (lt : Bool := false) (dk : Nat := 0) : IProp GF :=
  iprop(∃ (rsl sl1 sl2 : GoSlice) (ms1 ms2 : List QMsg),
    "#Hf_id" ∷ r.[raft, go!"id"] ↦□ id ∗
    -- (2026-11-08) the trace logger, shared (`traceReady` reads it with the struct open)
    -- (2026-11-11, slice 28n) the mode's contract (`TraceLoggerOkS`; until then `TraceLoggerOk`, a
    -- nil logger, which a traced node's is not)
    "#Hf_traceLogger" ∷ (∃ tl, r.[raft, go!"traceLogger"] ↦□ tl ∗ ⌜TraceLoggerOkS s.gh.tr tl⌝) ∗
    "Hf_Term" ∷ r.[raft, go!"Term"] ↦ s.term ∗
    "Hf_Vote" ∷ r.[raft, go!"Vote"] ↦ s.vote ∗
    "Hf_readStates" ∷ r.[raft, go!"readStates"] ↦ rsl ∗
    "#HreadStates" ∷ readStatesPts rsl s.rd.states ∗
    "HreadStates_cap" ∷ ownSliceCap ReadState rsl (DFrac.own 1) ∗
    "Hf_raftLog" ∷ r.[raft, go!"raftLog"] ↦ s.log ∗
    "Hf_state" ∷ r.[raft, go!"state"] ↦ stateW64 s.role ∗
    "Hf_lead" ∷ r.[raft, go!"lead"] ↦ s.lead ∗
    "Hf_msgs" ∷ r.[raft, go!"msgs"] ↦ sl1 ∗
    "Hf_msgsAA" ∷ r.[raft, go!"msgsAfterAppend"] ↦ sl2 ∗
    "HmsgsAA" ∷ sl2 ↦* ms2.map QMsg.loc ∗
    "HmsgsAA_cap" ∷ ownSliceCap Loc sl2 (DFrac.own 1) ∗
    "%Houtbox" ∷ ⌜outboxRelP s.outbox ms1 ms2⌝ ∗
    "Hself" ∷ ([∗list] q ∈ ms2, selfOwn s.gh.sn.sz id q) ∗
    "Hother" ∷ ([∗list] q ∈ ms2, otherHalf id q) ∗
    "%HmsgsAA_ok" ∷ ⌜QOk id s.term ms1 ms2⌝ ∗
    "%Hout_term" ∷ ⌜∀ m ∈ ms1 ++ ms2, OutTermOk s.term s.gh.tc m.st.msg⌝ ∗
    "%Hgh_out" ∷ ⌜s.gh.outlb ≤ ms1.length + ms2.length⌝ ∗
    "%Hgh_unst" ∷ ⌜LogGhOk s s.logst⌝ ∗
    -- (2026-10-19, D21 M2r) the modes' facts of the queues
    "%Hxf" ∷ ⌜XfOk id s (ms1 ++ ms2)⌝ ∗
    -- (D22 S-b′3) the queues' certificates' source (`ownRaftPhys`'s `Hscert`)
    "#Hscert" ∷ qSrcs s.gh.sn (ms1 ++ ms2) (· ∈ s.logst.ksn) ∗
    -- (2026-11-11, slice 28n) with the self-addressed ones, among the queues (`MsSub`)
    "%Hmslen" ∷ ⌜MsSub id ms ms1 ms2⌝ ∗
    "Hundo" ∷ (msl ↦* ms.map QMsg.loc -∗ ownSliceCap Loc msl (DFrac.own 1) -∗
               ([∗list] q ∈ ms, msgOwnZ s.gh.sn.sz q.loc (readyDq q.st) q.st) -∗
               sl1 ↦* ms1.map QMsg.loc ∗ ownSliceCap Loc sl1 (DFrac.own 1) ∗
               ([∗list] q ∈ ms1, qOwn s.gh.sn.sz q) ∗
               ([∗list] q ∈ ms2.filter (fun q => !isSelfQ id q),
                 msgOwnZ s.gh.sn.sz q.loc (DFrac.own (1 : Qp).half) q.st)) ∗
    -- the log, after the storage's hand-out if `h` (2026-10-10, `ownRaftLog_handout`); (D22 S-d3a)
    -- with a snapshot (`lt`), the storage itself lent (`ownRaftLog_lend`)
    "Hlog" ∷ ownRaftLog s.log (rdyLog h lt s.logst dk) ∗
    "Hclose" ∷ (∀ (sl1' sl2' : GoSlice) (ms1' ms2' : List QMsg) (o : List Msg)
                  (ls' : LogState) (g : NGhost) (rs' : GoSlice) (rd' : RdState),
        r.[raft, go!"Term"] ↦ s.term -∗
        r.[raft, go!"Vote"] ↦ s.vote -∗
        r.[raft, go!"readStates"] ↦ rs' -∗
        readStatesPts rs' rd'.states -∗ ownSliceCap ReadState rs' (DFrac.own 1) -∗
        ⌜rd'.ro = s.rd.ro ∧ rd'.pend = s.rd.pend ∧ g.sn.sz = s.gh.sn.sz⌝ -∗
        r.[raft, go!"raftLog"] ↦ s.log -∗
        r.[raft, go!"state"] ↦ stateW64 s.role -∗
        r.[raft, go!"lead"] ↦ s.lead -∗
        r.[raft, go!"msgs"] ↦ sl1' -∗ sl1' ↦* ms1'.map QMsg.loc -∗
        ownSliceCap Loc sl1' (DFrac.own 1) -∗
        r.[raft, go!"msgsAfterAppend"] ↦ sl2' -∗ sl2' ↦* ms2'.map QMsg.loc -∗
        ownSliceCap Loc sl2' (DFrac.own 1) -∗
        outboxRel g.sn.sz o ms1' ms2' -∗
        ⌜QOk id s.term ms1' ms2'⌝ -∗
        ⌜∀ m ∈ ms1' ++ ms2', OutTermOk s.term g.tc m.st.msg⌝ -∗
        ⌜g.outlb ≤ ms1'.length + ms2'.length⌝ -∗
        ⌜GhLogOk g ls'⌝ -∗
        ⌜g.ns = s.gh.ns ∧ LogNsKeep s ls' ∧ ∀ m ∈ o, m ∈ s.outbox⌝ -∗
        ⌜s.role = .leader → uint.Z (logLast s.logst) ≤ uint.Z (logLast ls')⌝ -∗
        -- (2026-11-30, T2 stage 2: F2) at a leader stepping as one, its terms kept and `NGhost.ak`
        ⌜s.role = .leader → s.stepfn = stepFuncOf .leader →
          TermsKept s.term s.logst ls' ∧ g.ak = s.gh.ak ∧ g.pe = s.gh.pe⌝ -∗
        ⌜XfOk id { s with outbox := o, logst := ls', gh := g, rd := rd' } (ms1' ++ ms2')⌝ -∗
        qSrcs g.sn (ms1' ++ ms2') (· ∈ ls'.ksn) -∗
        ⌜g.tr = s.gh.tr⌝ -∗
        ⌜LqOk g.lq ms1' ms2'⌝ -∗
        ownRaftLog s.log ls' -∗
        ownRaftPhysCV c c.voters r id { s with outbox := o, logst := ls', gh := g, rd := rd' }))

/-- (D22 S-d3a) Before the hand-out, the lent flag is idle (`rdyLog false`). -/
theorem ownRaftPhysReady_lt0 (c : CfgM) (r : Loc) (id : w64) (s : NState) (msl : GoSlice)
    (ms : List QMsg) (lt lt' : Bool)
    (dk dk' : Nat) :
    ownRaftPhysReady (GF := GF) c r id s msl ms false lt dk ⊢
      ownRaftPhysReady c r id s msl ms false lt' dk' := by
  unfold ownRaftPhysReady rdyLog; exact .rfl

/-! ### Read credits (see the file header) -/

/-- The number of `MsgReadIndex`s among messages (2026-10-16, stage R5: their states). -/
def rdCountM (ms : List MsgSt) : Nat :=
  ms.countP (fun m => decide (m.msg.Type' = MsgReadIndex))

omit [GooseInterp] [GooseSemantics] go_gctx in
theorem rdCountM_cons (m : MsgSt) (ms : List MsgSt) :
    rdCountM (m :: ms) = (if m.msg.Type' = MsgReadIndex then 1 else 0) + rdCountM ms := by
  unfold rdCountM
  rw [List.countP_cons]
  by_cases h : m.msg.Type' = MsgReadIndex <;> simp [h, Nat.add_comm]

omit [GooseInterp] [GooseSemantics] go_gctx in
theorem rdCountM_append (a b : List MsgSt) : rdCountM (a ++ b) = rdCountM a + rdCountM b := by
  unfold rdCountM; exact List.countP_append

omit [GooseInterp] [GooseSemantics] go_gctx in
theorem rdCountM_filter_le (l : List QMsg) (f : QMsg → Bool) :
    rdCountM ((l.filter f).map QMsg.st) ≤ rdCountM (l.map QMsg.st) := by
  unfold rdCountM
  rw [List.countP_map, List.countP_map]
  exact List.filter_sublist.countP_le

-- (2026-10-26, raft's signature, stage 1) `mtypeOf_MsgReadIndex` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

omit [GooseInterp] [GooseSemantics] go_gctx in
/-- Only `MsgReadIndex` is abstracted as a `readIndex`. -/
theorem mtypeOf_readIndex (t : w32) (H : mtypeOf t = some .readIndex) : t = MsgReadIndex := by
  unfold mtypeOf at H
  split at H <;> simp_all
  rename_i h
  exact uint_Z_inj.1 (by rw [h]; rfl)

omit [GooseInterp] [GooseSemantics] go_gctx in
/-- A queued message contributes a read-index request to the abstract outbox iff it is a
`MsgReadIndex`. (2026-10-16, stage R5: pure.) -/
theorem msgAbs_rdCount (m : MsgSt) (a : Option Msg) (H : msgAbs m a) :
    rdCount a.toList = if m.msg.Type' = MsgReadIndex then 1 else 0 := by
  rcases H with H | ⟨ty, H1, -, rfl⟩ | ⟨sv, H1, -, rfl⟩
  · obtain ⟨Hn, rfl⟩ := H
    have Hne : m.msg.Type' ≠ MsgReadIndex := (mtypeOf_None_ne _ Hn).2.2.2.2.2.2.2.2.1
    simp [rdCount, Hne]
  · simp only [Option.toList_some, rdCount_singleton, absMsg, absMsgFrom]
    by_cases hty : ty = .readIndex
    · subst hty
      simp [mtypeOf_readIndex _ H1]
    · have Hne : m.msg.Type' ≠ MsgReadIndex := by
        intro h
        rw [h, mtypeOf_MsgReadIndex] at H1
        cases H1
        exact hty rfl
      simp [hty, Hne]
  · have Hne : m.msg.Type' ≠ MsgReadIndex := by
      intro h
      rw [h, mtypeOf_MsgReadIndex] at H1
      cases H1
    simp [rdCount, absSnap, absSnapFrom, Hne]

omit [GooseInterp] [GooseSemantics] go_gctx in
theorem msgsAbs_rdCount (ms : List QMsg) (as_ : List (Option Msg))
    (H : List.Forall₂ (fun q a => msgAbs q.st a) ms as_) :
    rdCountM (ms.map QMsg.st) = rdCount (absList as_) := by
  induction H with
  | nil => rfl
  | @cons q a ms as' Ha _ ih =>
    have Hab : absList (a :: as') = a.toList ++ absList as' := by cases a <;> rfl
    rw [List.map_cons, Hab, rdCount_append, msgAbs_rdCount _ _ Ha, ← ih, rdCountM_cons]

omit [GooseInterp] [GooseSemantics] go_gctx in
/-- The messages a `Ready` hands out (those of `r.msgs` and those of `msgsAfterAppend` to
others) hold at most as many `MsgReadIndex`s as the outbox has requests (2026-10-16). -/
theorem outboxRelP_rdCount (o : List Msg) (ms1 ms2 : List QMsg) (f : QMsg → Bool)
    (Hp : outboxRelP o ms1 ms2) :
    rdCountM ((ms1 ++ ms2.filter f).map QMsg.st) ≤ rdCount o := by
  obtain ⟨as1, as2, Ho, Hf1, Hf2⟩ := Hp
  have h1 := msgsAbs_rdCount ms1 as1 Hf1
  have h2 := msgsAbs_rdCount ms2 as2 Hf2
  have h3 := rdCountM_filter_le ms2 f
  have h4 : rdCount o = rdCount (absList as1 ++ absList as2) := List.Perm.countP_eq _ Ho
  rw [List.map_append, rdCountM_append, h4, rdCount_append, ← h1, ← h2]
  omega

/-! ### Proposal tickets (2026-10-19, D21 M6)

A queued `MsgProp` carries its entries' tickets (`entTk`); the abstract outbox keeps them
(`rdOwn`'s `msgsTks`), and a `Ready` hands each proposal it hands out its own (`stTks`). -/

-- (2026-10-26, raft's signature, stage 1) `stTks` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

omit [GooseInterp] [GooseSemantics] go_gctx in
/-- Only `MsgProp` is abstracted as a `propose`. -/
theorem mtypeOf_propose (t : w32) (H : mtypeOf t = some .propose) : t = MsgProp := by
  unfold mtypeOf at H
  split at H <;> simp_all
  rename_i h
  exact uint_Z_inj.1 (by rw [h]; rfl)

/-- A queued proposal's abstraction. -/
def qProp (st : MsgSt) : Option Msg :=
  if st.msg.Type' = MsgProp then some (absMsg .propose st.msg st.ents st.ctx) else none

omit [GooseInterp] [GooseSemantics] go_gctx in
theorem msgAbs_props (m : MsgSt) (a : Option Msg) (H : msgAbs m a) :
    propsOf a.toList = (qProp m).toList := by
  unfold qProp
  rcases H with H | ⟨ty, H1, -, rfl⟩ | ⟨sv, H1, -, rfl⟩
  · obtain ⟨Hn, rfl⟩ := H
    have Hne : m.msg.Type' ≠ MsgProp := by
      intro h; rw [h, mtypeOf_MsgProp] at Hn; cases Hn
    simp [Hne]
  · by_cases hty : ty = .propose
    · subst hty
      simp [mtypeOf_propose _ H1, propsOf_cons, absMsg, absMsgFrom, Msg.mkV]
    · have Hne : m.msg.Type' ≠ MsgProp := by
        intro h; rw [h, mtypeOf_MsgProp] at H1; cases H1; exact hty rfl
      simp [Hne, propsOf_cons, absMsg, absMsgFrom, Msg.mkV, hty]
  · have Hne : m.msg.Type' ≠ MsgProp := by
      intro h; rw [h, mtypeOf_MsgProp] at H1; cases H1
    simp [Hne, propsOf_cons, absSnap, absSnapFrom]

omit [GooseInterp] [GooseSemantics] go_gctx in
theorem msgsAbs_props (ms : List QMsg) (as_ : List (Option Msg))
    (H : List.Forall₂ (fun q a => msgAbs q.st a) ms as_) :
    propsOf (absList as_) = ms.filterMap (fun q => qProp q.st) := by
  induction H with
  | nil => rfl
  | @cons q a ms as' Ha _ ih =>
    have Hab : absList (a :: as') = a.toList ++ absList as' := by cases a <;> rfl
    rw [Hab, propsOf_append, msgAbs_props _ _ Ha, ih, List.filterMap_cons]
    cases qProp q.st <;> rfl

omit [GooseInterp] [GooseSemantics] go_gctx in
/-- The proposals a `Ready` hands out are among the outbox's. -/
theorem outboxRelP_props (o : List Msg) (ms1 ms2 : List QMsg) (f : QMsg → Bool)
    (Hp : outboxRelP o ms1 ms2) :
    ((ms1 ++ ms2.filter f).filterMap (fun q => qProp q.st)).Subperm (propsOf o) := by
  obtain ⟨as1, as2, Ho, Hf1, Hf2⟩ := Hp
  have h1 := msgsAbs_props ms1 as1 Hf1
  have h2 := msgsAbs_props ms2 as2 Hf2
  have h4 : (propsOf o).Perm (propsOf (absList as1 ++ absList as2)) := Ho.filter _
  rw [propsOf_append, h1, h2] at h4
  refine List.Subperm.trans ?_ h4.symm.subperm
  rw [List.filterMap_append]
  exact (List.Sublist.append_left ((List.filter_sublist).filterMap _) _).subperm

/-- A proposal's abstraction carries its tickets. -/
theorem msgsTks_qProp (γ : RaftNames) (ms : List QMsg) :
    msgsTks (GF := GF) γ (ms.filterMap (fun q => qProp q.st)) ⊢ [∗list] q ∈ ms, stTks γ q.st := by
  induction ms with
  | nil => iintro -; iempintro
  | cons q ms ih =>
    iintro H
    rw [List.filterMap_cons]
    iapply (BigSepL.bigSepL_cons (Φ := fun _ (q : QMsg) => stTks (GF := GF) γ q.st)).2
    by_cases h : q.st.msg.Type' = MsgProp
    · have hq : qProp q.st = some (absMsg .propose q.st.msg q.st.ents q.st.ctx) := by
        unfold qProp; rw [if_pos h]
      rw [hq]
      simp only []
      iunfold msgsTks at H
      icases (BigSepL.bigSepL_cons (Φ := fun _ m => msgTks (GF := GF) γ m)).1 $$ H with ⟨H1, H2⟩
      isplitl [H1]
      · unfold stTks msgTks
        rw [if_pos h]
        simp only [absMsg, absMsgFrom, Msg.mkV, ↓reduceIte]
        iexact H1
      · iapply ih
        iunfold msgsTks
        iexact H2
    · have hq : qProp q.st = none := by unfold qProp; rw [if_neg h]
      rw [hq]
      simp only []
      isplitr
      · unfold stTks; rw [if_neg h]; iempintro
      iapply ih $$ H

/-- `rdCountM ms` credits are one per `MsgReadIndex` of `ms`. -/
theorem rdCred_msgs (γ : RaftNames) (ms : List QMsg) :
    rdCred (GF := GF) γ (rdCountM (ms.map QMsg.st)) ⊢
      [∗list] q ∈ ms, rdCred γ (if q.st.msg.Type' = MsgReadIndex then 1 else 0) := by
  induction ms with
  | nil => iintro _; iempintro
  | cons m ms IH =>
    iintro H
    rw [List.map_cons, rdCountM_cons]
    icases (rdCred_split γ _ _).1 $$ H with ⟨H1, H2⟩
    isplitl [H1]
    · iexact H1
    · iapply IH $$ H2

-- (2026-10-26, raft's signature, stage 1) `softStateRO` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (2026-10-26, raft's signature, stage 1) `softStateRO_persistent` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

/-- From the whole struct read-only (how the node holds it). -/
theorem softStateRO_of_opt (p : Loc) :
    (⌜p = null⌝ ∨ ∃ v : SoftState, p ↦□ v : IProp GF) ⊢ softStateRO p := by
  iintro H
  unfold softStateRO
  icases H with (%Hn | ⟨%v, H⟩)
  · ileft; ipureintro; exact Hn
  iright
  icases typedPointsto_split _ _ _ $$ H with H
  simp only [TypedPointsto.typedPointstoDef]
  iNamed H
  iexists v.Lead', v.RaftState'
  iframe Lead RaftState

/-- (D22 S-d3a, 2026-10-21) A computed `Ready`'s snapshot, as the node keeps it: none (`rd.Snapshot`
`nil`, no snapshot pending), or the loan `l` (`SnapRdy`) with half of the snapshot (the
application holds the other: the queued acknowledgement will share the pointer) and the committed
log up to it. -/
def rdSnapRel (γ : RaftNames) (rs : RNState) (rd : Ready) (ce : List EntryM) (L : Option SnapLoan)
    (s : NState) : IProp GF :=
  match L with
  | none => iprop(⌜rd.Snapshot' = null ∧ s.logst.snap = none⌝)
  | some l => iprop(ownSnapM l.ptr (DFrac.own (1 : Qp).half) l.snap ∗ isCommitted γ l.dlv ∗
      loanDec γ l ∗ ⌜l.ptr = rd.Snapshot' ∧ SnapRdy rs ce l s⌝)

/-- (D22 S-d3a, 2026-10-21) What the application learns of a `Ready`'s snapshot (`L`): none
(`rd.Snapshot` `nil`), or the loan's -- half of the snapshot (`ApplySnapshot`'s; the queued
acknowledgement shares the pointer), the committed log up to it (`isCommitted`, extending
`delivered`), no committed entries, the snapshot's index past `0`, within the storage's bound and
at least the floor the storage is lent at, and the entries handed out numbered right after it. -/
def LoanOut (rs : RNState) (rd : Ready) (ce es : List EntryM) (l : SnapLoan) : Prop :=
  l.ptr = rd.Snapshot' ∧ ce = [] ∧ rs.delivered <+: l.dlv ∧
  -- (D22 S-r, 2026-10-21) past the committed log handed out (`restore` is past the commit index):
  -- an application's own snapshot, at most the log it applied, is older
  rs.delivered.length < l.dlv.length ∧
  l.dlv.length = (uint.Z l.snap.Metadata'.Index').toNat ∧
  0 < uint.Z l.snap.Metadata'.Index' ∧ uint.Z l.snap.Metadata'.Index' < 2^61 ∧
  uint.Z l.fl ≤ uint.Z l.snap.Metadata'.Index' ∧ LogIndicesOk (snapId l.snap) es

def rdSnapOut (γ : RaftNames) (rs : RNState) (rd : Ready) (ce es : List EntryM)
    (L : Option SnapLoan) : IProp GF :=
  match L with
  | none => iprop(⌜rd.Snapshot' = null⌝)
  -- (D22 S-d4 item 4) the application's half set: `MemoryStorage.ApplySnapshot` takes it
  | some l => iprop(ownSnapS l.ptr (DFrac.own (1 : Qp).half) l.snap ∗ isCommitted γ l.dlv ∗
      -- (auth-lease S4, 2026-11-16) outside the no-snapshot mode: a pending snapshot is (`LogNsOk`,
      -- `NsLink`)
      ⌜γ.reNoSnap = false⌝ ∗ ⌜LoanOut rs rd ce es l⌝)

-- (2026-10-26, raft's signature, stage 1) `readyOut` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (2026-10-26, raft's signature, stage 1) `snapReceipt` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

/-- (D22 S-d3a) What `Advance` takes back: nothing, or the loan's receipt. -/
def loanRet (rs : RNState) : IProp GF :=
  match rs.slent with
  | none => iprop(emp)
  | some l => snapReceipt rs.storage l rs.unpersisted

/-- (2026-10-28, stage U3c) The configuration a snapshot's acknowledgement installs, in the mode `md`,
of the committed log `L` up to the snapshot: dynamically the fold of `L` (`StepR.applySnap`; the
snapshot's certificate makes it some, `SnapAckDyn`), `c` if none; statically `c` (unconstrained).
(2026-10-28, the decision switch) The fold over the decisions `M` (the loan's, `SnapLoan.decs`). -/
def RNMode.foldCfg : RNMode → DecMap → List EntryM → CCState → CCState
  | .static, _, _, c => c
  | .dyn dec c0 _ _, M, L, c => (cfgFold (effDec dec M) c0 L).getD c

/-- (2026-10-28, stage U3d) **The driver's view of the configuration after `Advance`** of a `Ready`
with the loan `L` (`node.Advance`), from `x` (its configuration index and configuration) before:
after a snapshot `Ready`, dynamically, at the snapshot's index and the fold of its committed log
(what `advRS` installs, `RNMode.foldCfg`); (2026-11-24, option D of `notes/raft-restart-confpoint.md`)
after one without, dynamically, at the committed log handed out `n` if past `x`'s index, the
configuration kept (until then `x`); statically `x`. -/
def loanCfg (md : RNMode) (L : Option SnapLoan) (x : Nat × CCState) (n : Nat) : Nat × CCState :=
  match L with
  | none => if md.isDyn then (max x.1 n, x.2) else x
  | some l => if md.isDyn then (l.dlv.length, md.foldCfg l.decs l.dlv x.2) else x

/-- (U3d) The view the driver expects back on `advancec` after a `Ready` with the loan `L`: `loanCfg`
after a snapshot `Ready`, and (2026-11-24, option D) dynamically after one without; none statically
without a snapshot (the driver keeps its view). -/
def loanReq (md : RNMode) (L : Option SnapLoan) (x : Nat × CCState) (n : Nat) :
    Option (Nat × CCState) :=
  match L with
  | none => if md.isDyn then some (loanCfg md L x n) else none
  | some _ => some (loanCfg md L x n)

theorem loanCfg_static {md : RNMode} (h : md.isDyn = false) (L : Option SnapLoan)
    (x : Nat × CCState) (n : Nat) : loanCfg md L x n = x := by
  cases L <;> simp [loanCfg, h]

/-- (D22 S-d3a) The node after `Advance` (`RawNode.Advance.spec`): the queue stepped, the term `t`,
the configuration index `ca`, the floor no longer raised; after a snapshot `Ready` also the loan
returned, nothing unpersisted and the committed log handed out up to the snapshot; (2026-10-28, stage
U3c) dynamically the configuration the snapshot's (`RNMode.foldCfg`), `ca` its index. -/
def advRS (rs : RNState) (t : w64) (ca : Nat) : RNState :=
  match rs.slent with
  | none => { rs with steps := [], term := t, capplied := ca, flw := false }
  | some l => { rs with steps := [], term := t, capplied := ca, flw := false, slent := none,
                        unpersisted := [], delivered := l.dlv, cfg := rs.mode.foldCfg l.decs l.dlv rs.cfg,
                        bpend := false }

theorem advRS_none {rs : RNState} (t : w64) (ca : Nat) (h : rs.slent = none) :
    advRS rs t ca = { rs with steps := [], term := t, capplied := ca, flw := false } := by
  unfold advRS; rw [h]

/-- The election witness follows the pointer across abandoning and later sending
a stale Ready. Its current role need no longer be the role at the earlier read. -/
def readySelf (γ : RaftNames) (id : w64) (p : Loc) : IProp GF :=
  iprop(□ ∀ role : StateType, softStateIs p (some (id, role)) -∗
    ⌜γ.reBoot ≠ []⌝ -∗ enteredPositive γ id)

instance readySelf_persistent (γ : RaftNames) (id : w64) (p : Loc) :
    Persistent (readySelf (GF := GF) γ id p) := by unfold readySelf; infer_instance

/-- The node between `readyWithoutAccept` and `acceptReady` (see the file header): the
conjuncts of `ownRawNode γ rn id rs` at a state `s` with an empty queue and nothing
unpersisted (`Ready`'s premises), the struct open with the outbox's messages handed out
(`ownRaftPhysReady`), and what `acceptReady` reads of `rd`: `rd.SoftState` `nil` or
read-only, no snapshot, the read states (if none, the node has none: `Hrdrs`), the
committed entries `ce` extending
`rs.delivered` (`isCommitted`) and the next ones after `applying` (`CeOk`), with their
slice's capacity, and the entries `es` handed out (`nextUnstable`). `ms` are the messages
handed out in `rd.Messages`, which `ownRawNodeReady_abandon` takes back (2026-10-10). Since
2026-10-13 (read credits, see the file header): once handed out (`h`), the ghost state is
at the drained outbox; the outbox's messages were legitimately sent (`Hout`), and `ms`
holds at most as many `MsgReadIndex`s as it has requests (`Hrdc`). (2026-10-16, stage R5:
`ms : List QMsg`, pointers and states, handed out at `readyDq`; `rd.HardState` `nil` or a
read-only hard state (`Hrdhard`: `hardState()`'s fresh one, which `acceptReady` stores in
`prevHardSt`); `rd.Snapshot` `nil`; the read states `readStatesPts`; the entries `entsRO`
(`Hce`, `Hents`), the committed entries' capacity a `[]*pb.Entry`'s; `prevHardSt` read-only
(`Hhard`); the queue `[]*pb.Message`.) (#33 S4, 2026-11-24) The body at a named state `s`
(`ownRawNodeReadyS`), so that the hand-out can be stated at it (`ownRawNodeReady_handout_at`). -/
abbrev ownRawNodeReadyS (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (rd : Ready)
    (ce es : List EntryM) (ms : List QMsg) (h : Bool) (L : Option SnapLoan) (s : NState) :
    IProp GF :=
  iprop(∃ (cf : CfgM) (fp : List EntryM) (ds : DecMap) (rnv : RawNode) (sv : SoftState)
      (hprev : HardStateM) (gc : CCState),
  "Hrn" ∷ rawNodeOwn rn rnv ∗
  "Hphys" ∷ ownRaftPhysReady cf rnv.raft' id s rd.Messages' ms h L.isSome
    (max s.logst.dtk (dlvAfter rs.delivered ce L).length) ∗
  "Hghost" ∷ ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) cf id
    (if h then { s with outbox := [] } else s) ∗
  "#Hsdrf" ∷ sdrOk rnv.raft' rs.mode ∗
  -- (2026-11-01, durability stage II (k), fix C) once handed out (the cut), the outbox's messages
  -- behind the cut batch's fragments (`RNState.bw`), for the self-addressed responses
  -- `acceptReady` queues (until then each one's `isMessage`, at either `h`)
  "#Hout" ∷ ([∗list] x ∈ (if h then s.outbox else []), □ (durFrags γ id rs.bw -∗ isMessage γ x)) ∗
  "%Hwf" ∷ ⌜NStateWf s⌝ ∗
  "%Hin" ∷ ⌜rs.mode = .static → id ∈ γ.reCfg⌝ ∗
  "%Hasync" ∷ ⌜rnv.asyncStorageWrites' = false⌝ ∗
  "#Hsoft" ∷ rnv.prevSoftSt' ↦□ sv ∗
  "#Hhard" ∷ prevHS γ rnv.prevHardSt' hprev rs.phs ∗
  "Hsteps" ∷ rnv.stepsOnAdvance' ↦* ([] : List Loc) ∗
  "Hsteps_cap" ∷ ownSliceCap Loc rnv.stepsOnAdvance' (DFrac.own 1) ∗
  "#Hcommitted" ∷ isCommitted γ (rs.delivered ++ ce) ∗
  -- (D22 S-d3a) as `ownRawNode`'s: no restore since the last `Ready`
  "#Hstrecs" ∷ ackInv γ rs s ∗
  "%Hdlen" ∷ ⌜rs.delivered.length = (uint.Z s.logst.applying).toNat⌝ ∗
  "%Hunp" ∷ ⌜s.logst.unpersisted = []⌝ ∗
  -- (D22 S-d3a) as `ownRawNode`'s (a snapshot may be pending), and no loan
  "%Hsnap" ∷ ⌜rs.psnap = false ∧ rs.slent = none → s.logst.snap = none⌝ ∗
  "%Hloan" ∷ ⌜LoanOk rs s ∧ rs.slent = none⌝ ∗
  "%Htrm" ∷ ⌜rs.term = s.term⌝ ∗
  "%Hstor" ∷ ⌜rs.storage = s.logst.storage ∧ rs.sn = s.logst.sn⌝ ∗
  "%Hpvoff" ∷ ⌜RNPv rs fp s⌝ ∗
  "%Hrs_out" ∷ ⌜rs.outlb = s.gh.outlb⌝ ∗
  "%Hrs_unst" ∷ ⌜rs.unst = s.gh.unst⌝ ∗
  "%Hrs_clb" ∷ ⌜uint.Z rs.clb ≤ uint.Z s.logst.committed⌝ ∗
  -- (D19i part 1) the floor at most `applied` unless raised; `applied` at `applying` (no
  -- `Advance` outstanding)
  "%Hrnfl" ∷ ⌜(rs.flw = false → uint.Z s.logst.fl ≤ uint.Z s.logst.applied) ∧
    uint.Z s.logst.applying ≤ uint.Z s.logst.applied⌝ ∗
  -- the `Ready`, as `acceptReady` reads it
  "#Hrdself" ∷ readySelf γ id rd.SoftState' ∗
  "#Hrdsoft" ∷ (⌜rd.SoftState' = null⌝ ∨ ∃ v : SoftState, rd.SoftState' ↦□ v) ∗
  -- (D22l) with its witness (`phsWit`), for `prevHardSt`'s
  "#Hrdhard" ∷ (∃ hrd : HardStateM, hsOptC rd.HardState' hrd ∗ phsWit γ hrd ∗
    -- (2026-11-01, durability stage II (k), fix C) the hard state after it is the node's (the cut
    -- batch enters it, `ownRaftGhost_cut`)
    ⌜phsNext rs.phs hrd = HardStateM.mk s.term s.vote s.logst.committed⌝) ∗
  -- (D22 S-d3a) the `Ready`'s snapshot (until then `nil`): none, or the loan `L`
  "Hrdz" ∷ rdSnapRel γ rs rd ce L s ∗
  "#Hrdrs" ∷ (∃ sts : List ReadStateM, readStatesPts rd.ReadStates' sts ∗
    ⌜sts = [] → s.rd.states = []⌝) ∗
  "#Hce" ∷ entsRO rd.CommittedEntries' ce ∗
  "Hce_cap" ∷ ownSliceCap Loc rd.CommittedEntries' (DFrac.own 1) ∗
  "#Hents" ∷ entsRO rd.Entries' es ∗
  "%Hceok" ∷ ⌜CeOk s.logst ce⌝ ∗
  -- (raft-final phase 2, 2026-10-30) with a batch, the committed entries are the log's after
  -- `applying`: the batch and they agree at the indices they share (`readyData`'s batch clause; a
  -- stale `Ready` sent again, `ownRawNodeIdle_ready`, has no batch)
  "%Hcepre" ∷ ⌜es ≠ [] → ce <+: logCommittedEnts s.logst⌝ ∗
  "%Hes" ∷ ⌜es = nextUnstable s.logst⌝ ∗
  "%Hrdc" ∷ ⌜rdCountM (ms.map QMsg.st) ≤ rdCount s.outbox⌝ ∗
  -- (2026-10-19, D21 M6) and its proposals are among the outbox's (their tickets)
  "%Hprc" ∷ ⌜(ms.filterMap (fun q => qProp q.st)).Subperm (propsOf s.outbox)⌝ ∗
  -- (2026-10-19, D21 M3) no snapshot in the outbox in the no-snapshot mode (`LogNsOk`,
  -- `NsLink`): what the handed-out messages' `isRaftMsg` says
  "%Hnsout" ∷ ⌜γ.reNoSnap = true → ∀ x ∈ s.outbox, x.ty ≠ .snap⌝ ∗
  -- (2026-11-11, trace-check Q8 stage 1 slice 28n) in a traced cluster, the outbox's messages'
  -- numbers (`NsLink`'s `OutTr`, of the state before the cut): what `acceptReady`'s self-addressed
  -- responses' `isRaftMsg` needs once the ghost state is at the drained outbox
  "%Houttr" ∷ ⌜OutTr γ s⌝ ∗
  -- (2026-10-26, D22 J2, R-loc) as `ownRawNode`'s: the pending snapshot's receiver-local fact
  "#Hsloc" ∷ snapLocOk γ id s.logst.snap ∗
  "#Hhist" ∷ restoredSnapHistory γ id s.logst.ksn ∗
  "Hledger" ∷ restoreLedger γ id rs.sn s ∗
  -- (2026-10-28, stage U4a) the record of the storage's terms
  "%Hsdt" ∷ ⌜SdtTie rs s⌝ ∗
  -- (2026-11-01, durability stage I fix G2) as `ownRawNode`'s: the recorded role and durable state
  "%Hrole" ∷ ⌜rs.role = sv.RaftState'⌝ ∗
  "#Hdur" ∷ durTie γ id rs s ∗
  -- (2026-11-30, #66 tier 2, T2 step 2b) `ownRawNode`'s view of the last cut state: before the
  -- hand-out (`h = false`) at `rs.dur`; after it at the `Ready`'s batch's state (the cut set it;
  -- `acceptReady` records it as `rs.dur`)
  "Hdd" ∷ cview γ id CrashNames.d (1 : Qp).half
    (if h then readyDurable rs.dur (HardStateM.mk s.term s.vote s.logst.committed) L es
     else rs.dur) ∗
  -- (2026-11-01, durability stage II (i)) what the `Ready` cuts from (`PersistCut`, of the log
  -- before the hand-out, which the hand-out replaces by the whole log)
  "%Hpst" ∷ ⌜PersistCut s.logst⌝ ∗
  -- (2026-11-01, durability stage II (k), fix C) the messages handed out are legitimate once the
  -- outbox's messages to others are (`isRaftMsg`; the cut releases them behind the batch's
  -- fragments, and at role leader at once, R9), and the `Ready`'s soft state reports the leader
  -- role only of a leader (or with no message)
  "#Hmsgl" ∷ □ (([∗list] x ∈ s.outbox, ⌜x.dst ≠ id⌝ -∗ isMessage γ x) -∗
    [∗list] q ∈ ms, isRaftMsg γ id q.st) ∗
  -- (restart S7.3, 2026-11-14) the messages handed out have their `MsgSnap` facts once the
  -- outbox's snapshots have their destination facts (`snapToOk`; outright, `ownRaftGhost_snap_keep`)
  "#Hsrcs" ∷ readyMsgOrigins γ id rs.sn ms ∗
  "#Hmsnap" ∷ □ (([∗list] x ∈ s.outbox, ⌜x.ty = .snap⌝ -∗ snapDstOk γ x.dst) -∗
    [∗list] q ∈ ms, snapToOk γ id q.st) ∗
  "#Hrdlead" ∷ (∃ ss : Option (w64 × StateType), softStateIs rd.SoftState' ss ∗
    ⌜(rd.SoftState' = null → ss = none) ∧
      (roleAfter rs.role ss = StateLeader → ms = [] ∨ s.role = .leader)⌝) ∗
  -- (2026-11-01, durability stage II (m)) as `ownRawNode`'s
  "%Hphs" ∷ ⌜PhsOk rs s⌝ ∗
  -- (2026-11-09, Q8 stage 0) as `ownRawNode`'s: the trace mode the cluster's
  "%Hgtr" ∷ ⌜s.gh.tr = γ.reTrace⌝ ∗
  -- (2026-11-09, Q8 stage 1 slice 5) no message recorded as just queued (`NGhost.lq`: `send`
  -- pops what it pushes), which the queue-draining closures need (`ownRaftPhysC_view`'s `LqOk`)
  "%Hglq" ∷ ⌜s.gh.lq = []⌝ ∗
  -- (2026-12-04, raft boot-pending route (A)) as `ownRawNode`'s: the configuration tie
  "%Hcftie" ∷ ⌜RNTie γ rs gc cf s⌝ ∗
  -- (2026-11-11, Q8 stage 1 slice 25n) as `ownRawNode`'s: the trace capability, idle at the state
  -- whose outbox the `Ready` hands out (its `Ready` line, in `acceptReady`, not yet logged)
  "Hrntr" ∷ rnTrace γ rnv.raft' id cf rs.delivered s)

/-- The node between `readyWithoutAccept` and `acceptReady`: `ownRawNodeReadyS` at some state. -/
def ownRawNodeReady (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (rd : Ready)
    (ce es : List EntryM) (ms : List QMsg) (h : Bool := false) (L : Option SnapLoan := none) :
    IProp GF :=
  iprop(∃ (s : NState), ownRawNodeReadyS γ rn id rs rd ce es ms h L s)

/-- (D22 S-d3a) `loanCom` with no loan. -/
theorem loanCom_none (γ : RaftNames) {o : Option SnapLoan} (h : o = none) :
    ⊢ loanCom (GF := GF) γ o := by
  subst h; unfold loanCom; ipureintro; trivial

/-- (D22 S-d3a) `lentPend` with no loan. -/
theorem lentPend_none {o : Option SnapLoan} (h : o = none) (P : IProp GF) :
    P ⊢ lentPend o P := by
  subst h; exact .rfl

/-- ... and out. -/
theorem lentPend_none_elim {o : Option SnapLoan} (h : o = none) (P : IProp GF) :
    lentPend o P ⊢ P := by
  subst h; exact .rfl

/-- The witness at handout, for a freshly computed or an older Ready. -/
theorem ownRawNodeReady_self (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (rd : Ready) (ce es : List EntryM) (ms : List QMsg) (h : Bool) (L : Option SnapLoan) :
    ownRawNodeReady (GF := GF) γ rn id rs rd ce es ms h L ⊢
      readySelf γ id rd.SoftState' := by
  iintro H
  iunfold ownRawNodeReady at H
  icases H with ⟨%s, %cf, %fp, %ds, %rnv, %sv, %hprev, H⟩
  iNamed H
  iexact Hrdself

/-- The `Ready`'s `SoftState`, read-only for the application (`softStateRO`; 2026-10-16, stage R7a):
from `Hrdsoft`, keeping the node. -/
theorem ownRawNodeReady_softStateRO (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (rd : Ready) (ce es : List EntryM) (ms : List QMsg) (h : Bool) (L : Option SnapLoan) :
    ownRawNodeReady (GF := GF) γ rn id rs rd ce es ms h L ⊢
      softStateRO rd.SoftState' ∗ ownRawNodeReady γ rn id rs rd ce es ms h L := by
  iintro H
  ihave #Hss : softStateRO rd.SoftState' $$ [H]
  · iunfold ownRawNodeReady at H
    icases H with ⟨%s, %cf, %fp, %ds, %rnv, %sv, %hprev, H⟩
    iNamed H
    iapply softStateRO_of_opt $$ Hrdsoft
  iframe Hss H

/-- (2026-10-26, D22 J2, R-loc) **A computed `Ready`'s snapshot is local to the node**: the
pending snapshot is the loan's (`SnapRdy`), whose receiver-local fact the node keeps (`Hsloc`);
(2026-11-01, J8b) its index past the bootstrap log (`snapLocOk`). -/
theorem ownRawNodeReady_loanLoc (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (rd : Ready) (ce es : List EntryM) (ms : List QMsg) (h : Bool) (l : SnapLoan) :
    ownRawNodeReady (GF := GF) γ rn id rs rd ce es ms h (some l) ⊢
      ((snapLocal γ id l.snap.Metadata'.Index' ∗
        ⌜(γ.reBoot.length : Int) < uint.Z l.snap.Metadata'.Index'⌝) ∗ restoredSnapSource γ id (snapId l.snap)) ∗
      ownRawNodeReady γ rn id rs rd ce es ms h (some l) := by
  iintro H
  ihave #Hss : iprop((snapLocal γ id l.snap.Metadata'.Index' ∗
      ⌜(γ.reBoot.length : Int) < uint.Z l.snap.Metadata'.Index'⌝) ∗ restoredSnapSource γ id (snapId l.snap)) $$ [H]
  · iunfold ownRawNodeReady at H
    icases H with ⟨%s, %cf, %fp, %ds, %rnv, %sv, %hprev, H⟩
    iNamed H
    unfold rdSnapRel
    icases Hrdz with ⟨-, -, -, %Hr⟩
    rw [show l.snap.Metadata'.Index' = (snapId l.snap).index' from rfl]
    ihave Hx := (snapLocOk_some γ id (snapId l.snap)).1 $$ [Hsloc]
    · rw [← Hr.2.1]; iexact Hsloc
    iexact Hx
  iframe Hss H

/-- (2026-10-28, the conf-change decision switch) A computed `Ready`'s loan has its decisions
(`loanDec`, `rdSnapRel`). -/
theorem ownRawNodeReady_loanDec (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (rd : Ready) (ce es : List EntryM) (ms : List QMsg) (h : Bool) (L : Option SnapLoan) :
    ownRawNodeReady (GF := GF) γ rn id rs rd ce es ms h L ⊢
      loanDecO γ L ∗ ownRawNodeReady γ rn id rs rd ce es ms h L := by
  iintro H
  ihave #Hd : loanDecO γ L $$ [H]
  · iunfold ownRawNodeReady at H
    icases H with ⟨%s, %cf, %fp, %ds, %rnv, %sv, %hprev, H⟩
    iNamed H
    cases L with
    | none => unfold loanDecO; itrivial
    | some l =>
      unfold rdSnapRel
      icases Hrdz with ⟨-, -, #Hd, -⟩
      unfold loanDecO; iexact Hd
  iframe Hd H

/-- Abandoning a computed `Ready` (2026-10-10; see the file header): with the messages it
handed out given back, the node is as before `readyWithoutAccept` (which changed nothing:
Go's "read-only operation"), but for the lower bounds (`RNState.outlb`, `unst`, `clb`),
raised to what the `Ready` held: at least as many messages as it handed out are queued,
unstable entries are still to be handed out if it handed some out, and its committed
entries are below the commit index. Every step keeps these, so if `HasReady` later finds
nothing new (`ownRawNodeIdle`), the `Ready` held no messages and no entries, and its
committed entries are still the next ones (`ownRawNodeIdle_ready`): `node.go`'s `run`
may then send it after all, as it does. The premises are `readyWithoutAccept`'s.
Everything else `readyWithoutAccept` allocated (the `Ready` itself, the committed
entries' slice) is dropped. (2026-10-16, stage R5: the messages handed out come back, at
`readyDq`, with `rd.Messages`' slice and capacity: D8.) (D22 S-d3a, 2026-10-21) With a snapshot
(`L`) too: the node's half of the clone is dropped, as the application's may be. -/
theorem ownRawNodeReady_abandon (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (rd : Ready) (ce es : List EntryM) (ms : List QMsg) (L : Option SnapLoan)
    (Hsteps0 : rs.steps = []) (Hunp0 : rs.unpersisted = []) :
    ⊢ rd.Messages' ↦* ms.map QMsg.loc -∗ ownSliceCap Loc rd.Messages' (DFrac.own 1) -∗
      ([∗list] q ∈ ms, msgOwnZ γ.maxData.isSome q.loc (readyDq q.st) q.st) -∗
      ownRawNodeReady (GF := GF) γ rn id rs rd ce es ms false L -∗
      ∃ (n : Nat) (u : Bool) (c : w64),
        ⌜ms.length ≤ n ∧ (es ≠ [] → u = true) ∧
         (∀ e, ce.getLast? = some e → uint.Z e.Index' ≤ uint.Z c ∧
           uint.Z e.Index' = (rs.delivered.length : Int) + (ce.length : Int))⌝ ∗
        ownRawNode γ rn id { rs with outlb := n, unst := u, clb := c } := by
  iintro Hmsgs Hmsgs_cap Hown H
  iunfold ownRawNodeReady at H
  icases H with ⟨%s, %c, %fp, %ds, %rnv, %sv, %hprev, H⟩
  iNamed H
  iclear Hrdz
  iunfold ownRaftPhysReady at Hphys
  icases Hphys with ⟨%rsl, %sl1, %sl2, %ms1, %ms2, Hphys⟩
  iNamed Hphys
  ihave Hghost : ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) c id s $$ [Hghost]
  · iExactEq Hghost; simp
  icases ownStepGhost_certLink γ _ c id s $$ Hghost with ⟨#Hcl, Hghost⟩
  iunfold certLink at Hcl
  icases Hcl with ⟨-, -, %Hszl, -⟩
  ihave Hown : ([∗list] q ∈ ms, msgOwnZ s.gh.sn.sz q.loc (readyDq q.st) q.st) $$ [Hown]
  · rw [Hszl]; iexact Hown
  icases Hundo $$ Hmsgs Hmsgs_cap Hown with ⟨Hm1, Hc1, Hown1, Hhalf⟩
  ihave Hoth := (qOwns_other_halves id ms2).1 $$ [Hhalf Hother]
  · iframe Hhalf Hother
  ihave Hown2 := (qOwns_self_split id ms2).2 $$ [Hself Hoth]
  · iframe Hself Hoth
  ihave Hob := outboxRel_join s.outbox ms1 ms2 $$ [Hown1 Hown2]
  · iframe Hown1 Hown2; ipureintro; exact Houtbox
  simp only [Bool.false_eq_true, ↓reduceIte]
  ihave Hlog : ownRaftLog s.log s.logst $$ [Hlog]
  · iExactEq Hlog; rfl
  let g : NGhost := { s.gh with outlb := ms1.length + ms2.length, unst := decide (nextUnstable s.logst ≠ []) }
  ihave Hphys := Hclose $$ %sl1 %sl2 %ms1 %ms2 %s.outbox %s.logst %g %rsl %s.rd Hf_Term Hf_Vote
    Hf_readStates HreadStates HreadStates_cap %(⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _)
    Hf_raftLog Hf_state Hf_lead Hf_msgs Hm1 Hc1 Hf_msgsAA HmsgsAA HmsgsAA_cap
    Hob %HmsgsAA_ok %Hout_term %(Nat.le_refl _)
    %(⟨fun h => .inl (of_decide_eq_true h), Hgh_unst.1.2⟩ : GhLogOk g s.logst)
    %(⟨rfl, fun _ => ⟨rfl, rfl, rfl, Int.le_refl _⟩, fun _ h => h⟩ :
      g.ns = s.gh.ns ∧ LogNsKeep s s.logst ∧ ∀ m ∈ s.outbox, m ∈ s.outbox)
    %(fun _ => Int.le_refl _) %(fun _ _ => ⟨TermsKept.of_eq rfl rfl, rfl, rfl⟩) %(Hxf.of_fields rfl rfl rfl) Hscert %(rfl : g.tr = s.gh.tr) %(by show LqOk s.gh.lq _ _; rw [Hglq]; exact LqOk.nil _ _) Hlog
  ihave #Hdeliv : isCommitted γ rs.delivered $$ []
  · iapply isCommitted_mono γ rs.delivered (rs.delivered ++ ce) (List.prefix_append _ _)
      $$ Hcommitted
  ihave Hpend : lentPend rs.slent (pendList γ id rs.bw ([] : List Loc) rs.steps) $$ []
  · iapply lentPend_none Hloan.2; rw [Hsteps0]; iapply pendList_nil
  ihave #Hlc := loanCom_none γ Hloan.2
  iexists ms1.length + ms2.length, decide (nextUnstable s.logst ≠ []), s.logst.committed
  isplitr
  · ipureintro
    refine ⟨Hmslen.length_le, fun h => by rw [Hes] at h; exact decide_eq_true h, fun e He => ?_⟩
    obtain ⟨-, H2, H3⟩ := Hceok e He
    refine ⟨H2, ?_⟩
    rw [H3, Hdlen]
    have := uint_Z_nonneg s.logst.applying
    omega
  let rs' : RNState :=
    { rs with outlb := ms1.length + ms2.length, unst := decide (nextUnstable s.logst ≠ []),
              clb := s.logst.committed }
  let s' : NState := { s with outbox := s.outbox, logst := s.logst, gh := g }
  ihave Hghost := ownStepGhost_congr γ _ c id (s := s) (s' := s') rfl rfl rfl rfl $$ Hghost
  iapply ownRawNode_intro_tr γ rn id rs' s' c fp rnv sv hprev [] Hwf Hin Hasync Hdlen
    (Hunp0.trans Hunp.symm) Hsnap (by show StepsOk _ rs.steps; rw [Hsteps0]; trivial) Htrm
    Hstor Hpvoff rfl rfl
    (Int.le_refl _) ⟨Hrnfl.1, fun h => absurd Hrnfl.2 (Int.not_le.2 h)⟩ Hloan.1
    Hsdt Hrole Hphs $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hlc Hsloc Hhist [Hledger] [Hdur] [Hrntr] [Hdd]
  · unfold restoreLedger restoreClock queuedRestoreTerms localInstallations; iexact Hledger
  · iapply durTie_congr γ (rs := rs) (s := s) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) $$ Hdur
  · iapply rnTrace_congr γ _ id c (s := s) (s' := s') rfl rfl rfl rfl rfl $$ Hrntr
  · iExactEq Hdd; first | rfl | simp

-- (2026-10-26, raft's signature, stage 1) `readyIdx` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (2026-10-26, raft's signature, stage 1) `readyIdx_persistent` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

omit [GooseInterp] [GooseSemantics] go_gctx in
/-- The indices a `Ready` hands out are within the log (2026-10-18, D19b stage 5, `readyIdx`):
the unstable entries not yet handed out end at the last index, the committed log handed out
(`applying` long, then `ce`) is at most `committed` long. -/
theorem readyIdx_pure (ls : LogState) (d ce : List EntryM)
    (Hidx : LogIndicesOk ls.prev (ls.sents ++ ls.uents))
    (Hip : logOffset ls ≤ uint.Z ls.inprogress)
    (Hap : uint.Z ls.applying ≤ uint.Z ls.committed)
    (Hcm : uint.Z ls.committed ≤ uint.Z ls.prev.index' + (ls.sents.length : Int)
      + (ls.uents.length : Int))
    (Hdlen : d.length = (uint.Z ls.applying).toNat) (Hce : CeOk ls ce) :
    (∀ e0, (nextUnstable ls).head? = some e0 → uint.Z e0.Index' + ((nextUnstable ls).length : Int)
        ≤ uint.Z ls.prev.index' + (ls.sents.length : Int) + (ls.uents.length : Int) + 1) ∧
      ((d ++ ce).length : Int) ≤ uint.Z ls.prev.index' + (ls.sents.length : Int)
        + (ls.uents.length : Int) := by
  have Hapz := uint_Z_nonneg ls.applying
  refine ⟨fun e0 He0 => ?_, ?_⟩
  · unfold nextUnstable at He0 ⊢
    rw [List.head?_drop] at He0
    have Hk := (List.getElem?_eq_some_iff.mp He0).1
    have Hi := Hidx (ls.sents.length + (uint.Z ls.inprogress - logOffset ls).toNat) e0 (by
      rw [List.getElem?_append_right (by omega)]; simpa using He0)
    rw [List.length_drop]
    unfold logOffset at Hip
    push_cast at Hi ⊢
    omega
  · rw [List.length_append]
    cases Hl : ce.getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff.mp Hl, List.length_nil, Hdlen]
      push_cast
      rw [Int.toNat_of_nonneg Hapz]; omega
    | some e =>
      have H := Hce e Hl
      rw [Hdlen]
      push_cast
      rw [Int.toNat_of_nonneg Hapz]; omega

/-- (U8 v2) `applying` is below `offsetInProgress` (`FlOk`), read out. -/
theorem ownRaftLog_applying_lt (l : Loc) (ls : LogState) :
    ⊢ ownRaftLog (GF := GF) l ls -∗
      ⌜uint.nat ls.applying < uint.nat ls.inprogress⌝ ∗ ownRaftLog l ls := by
  iintro H0
  iNamed H0
  isplitr
  · ipureintro
    have := Hfl.2.2.1
    have h1 := uint_nat_eq ls.applying; have h2 := uint_nat_eq ls.inprogress
    omega
  · iapply ownRaftLog_intro (sn := ls.sn) l lv lv.storage' σ _ _ ls rfl Hcm Hap Hidx Hnowrap Hstore
      Hoffset Happlied Hpapplied Hcommitted Hapg Hip Hipb Hpersist Happlying
      Hpaused Hasz Hamx Hstor Hpend Hfl Hsip Hsipn Hlent Hq Hprel Hsat Hfr rfl rfl rfl rfl rfl $$ Hl
      HisStorage HStorage Husnap Hpksn Hkcert Huents Huents_cap Hl_logger Hu_logger

/-- (D22 S-d4; U8 v2: over the pins, `ksnCerts`) The certificates of the snapshots the log knows
(`Hkcert`), read out without consuming the log: what a snapshot `Ready` reads its loan's decisions
from (`ksnCerts_of_link`). -/
theorem ownRaftLog_restoreCerts (l : Loc) (ls : LogState) :
    ⊢ ownRaftLog (GF := GF) l ls -∗ logRestoreCerts ls.sn ls.ksn ls.prev.index' ∗
      (∀ sid : entryID, ⌜ls.snap = some sid⌝ -∗ ⌜∃ k ∈ ls.ksn, k.sid = sid⌝) ∗ ownRaftLog l ls := by
  iintro H0
  iNamed H0
  iframe Hkcert
  isplitr
  · iintro %sid %hs
    iunfold pendKsn at Hpksn
    icases Hpksn $$ %sid %hs with ⟨%sv, -, %hid, %hmem, -⟩
    ipureintro; exact ⟨_, hmem, hid⟩
  iapply ownRaftLog_intro (sn := ls.sn) l lv lv.storage' σ _ _ ls rfl Hcm Hap Hidx Hnowrap Hstore
    Hoffset Happlied Hpapplied Hcommitted Hapg Hip Hipb Hpersist Happlying
    Hpaused Hasz Hamx Hstor Hpend Hfl Hsip Hsipn Hlent Hq Hprel Hsat Hfr rfl rfl rfl rfl rfl $$ Hl
    HisStorage HStorage Husnap Hpksn Hkcert Huents Huents_cap Hl_logger Hu_logger

theorem ownRaftLog_kcert (l : Loc) (ls : LogState) :
    ⊢ ownRaftLog (GF := GF) l ls -∗ ksnCerts ls.sn ls.ksn ∗ ownRaftLog l ls := by
  iintro Hlog
  icases ownRaftLog_restoreCerts l ls $$ Hlog with ⟨#Hcerts, -, Hlog⟩
  iunfold logRestoreCerts at Hcerts
  icases Hcerts with ⟨#Hks, -⟩
  iframe Hks Hlog

/-- (U8 v2, 2026-10-29) **Certifying the terms of the entries `L`** at the indices `n + 1, …` past
the certified height `n` (`ownRaftLog_certify`, one by one): each at most `committed`, of the log's
term there once at or past the boundary. -/
theorem ownRaftLog_certify_list (l : Loc) (L : List EntryM) :
    ∀ (ls : LogState) (n : Nat), ls.dtk = n →
      ((n + L.length : Nat) : Int) ≤ uint.Z ls.committed →
      (∀ (k : Nat) (e : EntryM), L[k]? = some e →
        uint.Z ls.prev.index' ≤ ((n + k + 1 : Nat) : Int) →
        plogTermAt ls.prev (ls.sents ++ ls.uents) (W64 ((n + k + 1 : Nat) : Int)) = some e.Term') →
      ⊢ ownRaftLog (GF := GF) l ls ==∗
        ownRaftLog l { ls with dtk := n + L.length } ∗ dlvKeysAt ls.sn n L := by
  induction L with
  | nil =>
    intro ls n Hn _ _
    iintro H
    imodintro
    have : ({ ls with dtk := n + ([] : List EntryM).length } : LogState) = ls := by
      cases ls; simp only at Hn ⊢; rw [Hn]; rfl
    rw [this]
    iframe H
    iapply dlvKeysAt_nil
  | cons e L ih =>
    intro ls n Hn Hc Ht
    iintro H
    have Hc1 : ((n + 1 : Nat) : Int) ≤ uint.Z ls.committed := by
      simp only [List.length_cons] at Hc; omega
    imod ownRaftLog_certify l ls (n + 1) e.Term' (by omega) Hc1
      (fun hp => by have := Ht 0 e rfl (by simpa using hp); simpa using this) $$ H
      with ⟨H, #Hk⟩
    imod ih { ls with dtk := n + 1 } (n + 1) rfl
      (by simp only [List.length_cons] at Hc ⊢; omega)
      (fun k e' hk hp => by
        have := Ht (k + 1) e' (by simpa using hk) (by simp only at hp ⊢; omega)
        simp only at this ⊢
        rw [show n + 1 + k + 1 = n + (k + 1) + 1 by omega]; exact this) $$ H
      with ⟨H, #Hks⟩
    imodintro
    have : ({ ({ ls with dtk := n + 1 } : LogState) with dtk := n + 1 + L.length } : LogState) =
        { ls with dtk := n + (e :: L).length } := by
      simp only [List.length_cons]; congr 1; omega
    rw [this]
    iframe H
    unfold dlvKeysAt
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · rw [show n + 0 + 1 = n + 1 by omega]; iexact Hk
    have hf : (fun j (x : EntryM) => iprop((n + 1 + j + 1) ↪[ls.sn.gd]□ x.Term' : IProp GF)) =
        (fun j (x : EntryM) => iprop((n + (j + 1) + 1) ↪[ls.sn.gd]□ x.Term' : IProp GF)) := by
      funext j x; rw [show n + 1 + j + 1 = n + (j + 1) + 1 by omega]
    rw [← hf]
    iexact Hks

/-- (2026-11-02, stage II (p)) **Certifying the terms of the entries `L`** at the indices
`n + 1, …` from at most the certified height (`n ≤ dtk`): those at or below it are given certified
(after a restart, the attach record's: `SdtTie`), the rest certified one by one
(`ownRaftLog_certify_list`); the height is raised to the last index, if it is above. -/
theorem ownRaftLog_certify_gap (l : Loc) (L : List EntryM) (ls : LogState) (n : Nat)
    (Hn : n ≤ ls.dtk)
    (Hc : ((n + L.length : Nat) : Int) ≤ uint.Z ls.committed)
    (Ht : ∀ (k : Nat) (e : EntryM), L[k]? = some e → ls.dtk < n + k + 1 →
      uint.Z ls.prev.index' ≤ ((n + k + 1 : Nat) : Int) →
      plogTermAt ls.prev (ls.sents ++ ls.uents) (W64 ((n + k + 1 : Nat) : Int)) = some e.Term') :
    ⊢ (□ ∀ (k : Nat) (e : EntryM), ⌜L[k]? = some e ∧ n + k + 1 ≤ ls.dtk⌝ -∗
        (n + k + 1) ↪[ls.sn.gd]□ e.Term') -∗
      ownRaftLog (GF := GF) l ls ==∗
        ownRaftLog l { ls with dtk := max ls.dtk (n + L.length) } ∗ dlvKeysAt ls.sn n L := by
  iintro #Hg H
  by_cases hA : n + L.length ≤ ls.dtk
  · -- every index at or below the height: given
    rw [Nat.max_eq_left hA]
    imodintro
    iframe H
    unfold dlvKeysAt
    iapply BigSepL.bigSepL_forall_elim
    iintro %k %x %Hk
    have hk := (List.getElem?_eq_some_iff.1 Hk).1
    iapply Hg $$ %k %x %(And.intro Hk (by omega))
  · -- the part at or below the height given, the rest certified
    have hm : ls.dtk - n ≤ L.length := by omega
    ihave #H1 : dlvKeysAt (GF := GF) ls.sn n (L.take (ls.dtk - n)) $$ []
    · unfold dlvKeysAt
      iapply BigSepL.bigSepL_forall_elim
      iintro %k %x %Hk
      rw [List.getElem?_take] at Hk
      by_cases hkm : k < ls.dtk - n
      · rw [ite_eq_left hkm] at Hk
        iapply Hg $$ %k %x %(And.intro Hk (by omega))
      · rw [ite_eq_right hkm] at Hk; cases Hk
    imod ownRaftLog_certify_list l (L.drop (ls.dtk - n)) ls ls.dtk rfl
      (by rw [List.length_drop]; push_cast at Hc ⊢; omega)
      (fun k e hk hp => by
        rw [List.getElem?_drop] at hk
        have := Ht (ls.dtk - n + k) e hk (by omega) (by push_cast at hp ⊢; omega)
        rw [show n + (ls.dtk - n + k) + 1 = ls.dtk + k + 1 by omega] at this
        exact this) $$ H
      with ⟨H, #H2⟩
    imodintro
    rw [show ls.dtk + (L.drop (ls.dtk - n)).length = max ls.dtk (n + L.length) by
      rw [List.length_drop]; omega]
    iframe H
    ihave H12 := (dlvKeysAt_app ls.sn n (L.take (ls.dtk - n)) (L.drop (ls.dtk - n))).2 $$ [H1 H2]
    · iframe H1
      rw [List.length_take, Nat.min_eq_left hm, show n + (ls.dtk - n) = ls.dtk by omega]
      iexact H2
    iExactEq H12; rw [List.take_append_drop]

/-- (D22 S-d3a; U8 v2) The log's part of a `Ready`'s hand-out (`readyOut`): the right to write the
batch, with the committed entries below it frozen (`ownRaftLog_handout`), or with a snapshot the
ranges above raft's frozen prefix and the snapshot handed out (`ownRaftLog_lend`). -/
theorem ownRaftLog_rdy_out (l : Loc) (ls : LogState) (es : List EntryM) (L : Option SnapLoan)
    (st : Storage) (Hunp : ls.unpersisted = []) (Hes : es = nextUnstable ls)
    (Hst : st = ls.storage) (Hn : L = none → ls.snap = none)
    (Hs : ∀ l, L = some l → ls.snap = some (snapId l.snap) ∧ ls.sip = false)
    (Hlt : ∀ l, L = some l → ls.lent = false) :
    ⊢ ownRaftLog (GF := GF) l ls ==∗ ownRaftLog l (rdyLog true L.isSome ls) ∗
      readyOut st ls.sn es L ∗
      (⌜L ≠ none⌝ ∨ storLog st (uint.nat ls.applying + 1) DFrac.discard (frozenRdy ls)) := by
  iintro Hlog
  cases L with
  | none =>
    imod ownRaftLog_handout _ _ Hunp (Hn rfl) $$ Hlog with ⟨Hlog, Happ, #Hfr⟩
    imodintro
    isplitl [Hlog]
    · iExactEq Hlog; rfl
    unfold readyOut
    rw [Hes, Hst]
    iframe Happ
    iright; iexact Hfr
  | some lo =>
    obtain ⟨Hsn, Hsip⟩ := Hs lo rfl
    icases ownRaftLog_snap_facts _ _ $$ Hlog with ⟨%Hf, Hlog⟩
    have Hpv : ls.prev = snapId lo.snap := (Hf.2.2.2 _ Hsn).1
    imod ownRaftLog_lend _ _ Hunp (by rw [Hsn]; simp) (Hlt lo rfl) Hsip $$ Hlog
      with ⟨Hlog, ⟨%k, %old, HO, Hend, %Hk⟩, #Hg⟩
    imodintro
    isplitl [Hlog]
    · iExactEq Hlog; rfl
    isplitl [HO Hend]
    · simp only [readyOut]
      rw [Hst]
      rw [Hpv] at Hk
      isplitl [HO Hend]
      · iexists k, old
        iframe HO Hend
        ipureintro; exact Hk
      · iExactEq Hg; rw [Hpv]; rfl
    ileft; ipureintro; simp

/-- (2026-11-02, stage II (p)) A snapshot `Ready`'s committed log, read out. -/
theorem rdSnapRel_cmt (γ : RaftNames) (rs : RNState) (rd : Ready) (ce : List EntryM)
    (L : Option SnapLoan) (s : NState) :
    rdSnapRel (GF := GF) γ rs rd ce L s ⊢
      (∀ l, ⌜L = some l⌝ → isCommitted γ l.dlv) ∗
        rdSnapRel γ rs rd ce L s := by
  cases L with
  | none =>
    simp only [rdSnapRel]
    iintro %H
    isplitr
    · iintro %l %h; cases h
    ipureintro; exact H
  | some l =>
    simp only [rdSnapRel]
    iintro ⟨Hs, #Hc, Hd, %Hp⟩
    isplitr
    · iintro %l' %h; cases h; iexact Hc
    iframe Hs Hd Hc
    ipureintro; exact Hp

/-- (2026-11-02, stage II (p)) Two prefix-comparable lists agree where both are defined. -/
theorem pfx_agree {α : Type} {l1 l2 : List α} {j : Nat} {a b : α} (H : l1 <+: l2 ∨ l2 <+: l1)
    (h1 : l1[j]? = some a) (h2 : l2[j]? = some b) : a = b := by
  rcases H with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1] at h2
    rw [h1] at h2; exact Option.some.inj h2
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1] at h1
    rw [h1] at h2; exact Option.some.inj h2

/-- (D22 S-d3a) The pure facts of a computed `Ready`'s snapshot. -/
theorem rdSnapRel_facts (γ : RaftNames) (rs : RNState) (rd : Ready) (ce : List EntryM)
    (L : Option SnapLoan) (s : NState) :
    rdSnapRel (GF := GF) γ rs rd ce L s ⊢
      ⌜(L = none → rd.Snapshot' = null ∧ s.logst.snap = none) ∧
        (∀ l, L = some l → l.ptr = rd.Snapshot' ∧ SnapRdy rs ce l s)⌝ ∗ rdSnapRel γ rs rd ce L s := by
  cases L with
  | none =>
    simp only [rdSnapRel]
    iintro %H
    isplitr
    · ipureintro; exact ⟨(fun _ => H), (fun _ h => by cases h)⟩
    ipureintro; exact H
  | some l =>
    simp only [rdSnapRel]
    iintro ⟨Hs, #Hc, #Hd, %H⟩
    isplitr
    · ipureintro; exact ⟨(fun h => by cases h), (fun l' h => by cases h; exact H)⟩
    iframe Hs Hc Hd
    ipureintro; exact H

/-- (2026-10-26, D22 J6a; J7b's raft part) **A lent snapshot's id is the last of its committed
log**: the committed log up to the snapshot a `Ready` hands out (`l.dlv`) ends at the snapshot's id
(`plogLast base0 l.dlv = snapId l.snap`, so its last entry has the snapshot's term). The node's log
is at the pending snapshot (`LogStoreOk`: its base is the snapshot's id), its full prefix ends at
its base (`FullOk`) and is committed up to the commit index, at least the base's; the loan's
committed log has the snapshot's length, so it is that full prefix (`isCommitted_agree`). -/
theorem ownRawNodeReady_loanLast (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (rd : Ready) (ce es : List EntryM) (ms : List QMsg) (h : Bool) (l : SnapLoan) :
    ownRawNodeReady (GF := GF) γ rn id rs rd ce es ms h (some l) ⊢
      ⌜plogLast base0 l.dlv = snapId l.snap⌝ ∗ ownRawNodeReady γ rn id rs rd ce es ms h (some l) := by
  iintro H
  ihave %Hx : ⌜plogLast base0 l.dlv = snapId l.snap⌝ $$ [H]
  · iunfold ownRawNodeReady at H
    icases H with ⟨%s, %cf, %fp, %ds, %rnv, %sv, %hprev, H⟩
    iNamed H
    unfold rdSnapRel
    icases Hrdz with ⟨-, #Hcl, -, %Hr⟩
    obtain ⟨-, hsr⟩ := Hr
    have hsn : s.logst.snap = some (snapId l.snap) := hsr.1
    have hdl : l.dlv.length = (uint.Z l.snap.Metadata'.Index').toNat := hsr.2.2.2.2.2.2.2.1
    iunfold ownRaftPhysReady at Hphys
    iNamed Hphys
    icases ownRaftLog_pure s.log (rdyLog h (some l).isSome s.logst (max s.logst.dtk (dlvAfter rs.delivered ce (some l)).length))
      (s.logst.prev = snapId l.snap ∧ uint.Z s.logst.prev.index' ≤ uint.Z s.logst.committed)
      (fun lv σ _ _ Hst _ Happ _ _ _ _ => by
        have e1 : (rdyLog h (some l).isSome s.logst (max s.logst.dtk (dlvAfter rs.delivered ce (some l)).length)).snap = s.logst.snap := by
          unfold rdyLog logHanded lendLog; split <;> simp
        have e2 : (rdyLog h (some l).isSome s.logst (max s.logst.dtk (dlvAfter rs.delivered ce (some l)).length)).prev = s.logst.prev := by
          unfold rdyLog logHanded lendLog; split <;> simp
        have e3 : (rdyLog h (some l).isSome s.logst (max s.logst.dtk (dlvAfter rs.delivered ce (some l)).length)).committed = s.logst.committed := by
          unfold rdyLog logHanded lendLog; split <;> simp
        rw [e1, hsn, e2] at Hst
        rw [e2, e3] at Happ
        exact ⟨Hst.1, Happ.1⟩) $$ Hlog with ⟨%Hpv, -⟩
    iunfold ownStepGhost at Hghost
    icases Hghost with ⟨Hg, -⟩
    icases ownRaftGhost_cmt γ id _ $$ Hg with ⟨%fp', %Hf', -, #Hc⟩
    have hb : (toPState (if h then { s with outbox := [] } else s)).base = snapId l.snap := by
      rw [← Hpv.1]; cases h <;> rfl
    have hcm : (toPState (if h then { s with outbox := [] } else s)).commit = s.logst.committed := by
      cases h <;> rfl
    rw [hb] at Hf'
    icases isCommitted_agree γ _ _ $$ Hcl Hc with %Hag
    ipureintro
    obtain ⟨Hfl, -, Hfl2⟩ := Hf'
    have hlen : (fp'.length : Int) = (l.dlv.length : Int) := by
      rw [Hfl, hdl]; simp only [snapId]
      have := uint_Z_nonneg l.snap.Metadata'.Index'; omega
    have hfp : fp' <+: cprefix fp' (toPState (if h then { s with outbox := [] } else s)) := by
      unfold cprefix
      rw [hcm, List.take_append, List.take_of_length_le]
      · exact List.prefix_append _ _
      · have := Hpv.2; rw [Hpv.1] at this
        simp only [snapId] at Hfl this
        omega
    have heq : fp' = l.dlv := by
      rcases Hag with h1 | h1
      · exact (List.prefix_of_prefix_length_le hfp h1 (by omega)).eq_of_length (by omega)
      · exact (hfp.trans h1).eq_of_length (by omega)
    rw [← heq]; exact Hfl2
  iframe H
  ipureintro; exact Hx

/-- (2026-11-01, durability stage II (m); kvdurable's G4, G7–G10, G14, G17) **What a `Ready` cut
from a node is past, and within**, of the durable state `D` recorded, the hard state `p` last
handed out (`prevHardSt`'s record), the one `p'` after the `Ready`, the committed log `d` handed out
before it, its committed entries `ce`, its entries `es` and its snapshot's loan `L`: the commit index
does not move back (G4) and is within the batch's durable log (G8); a snapshot is past the hard
state's commit index and within the new one (G7); without one, the entries start at most one past
the durable log (G9) and past the hard state's commit index (G17), the committed log handed out is
within the commit index (G10), and the committed entries are the batch's durable log's (G14).
(2026-11-02, stage II (q)) And every entry is of a type of raft's (G20, `CCDecodes`). -/
def ReadyFacts (D : RaftState) (p p' : HardStateM) (d ce es : List EntryM) (L : Option SnapLoan) :
    Prop :=
  ((∀ e ∈ es, uint.Z e.Type' ≤ 2) ∧ (es.Pairwise fun a b => uint.nat a.Term' ≤ uint.nat b.Term' ∧ uint.nat a.Index' < uint.nat b.Index')) ∧
  uint.Z p.Commit' ≤ uint.Z p'.Commit' ∧
  uint.nat p'.Commit' ≤ (readyDurable D p' L es).last ∧
  match L with
  | some l => uint.Z p.Commit' < uint.Z l.snap.Metadata'.Index' ∧
      uint.Z l.snap.Metadata'.Index' ≤ uint.Z p'.Commit'
  | none =>
      (∀ e0, es.head? = some e0 → uint.nat e0.Index' ≤ D.last + 1) ∧
      (d ++ ce).length ≤ uint.nat p'.Commit' ∧
      (∀ (j : Nat) (e : EntryM), ce[j]? = some e →
        uint.nat (readyDurable D p' none es).base.index' < d.length + 1 + j →
        (readyDurable D p' none es).ents[d.length + j -
          uint.nat (readyDurable D p' none es).base.index']? = some e) ∧
      (∀ e0, es.head? = some e0 → uint.Z p.Commit' < uint.Z e0.Index')

/-- The batch of unstable entries not yet handed out starts at `offsetInProgress` (no snapshot
pending). -/
theorem nextUnstable_head_ip (ls : LogState) (Hpst : PersistCut ls) (Hsn : ls.snap = none)
    (e0 : EntryM) (he0 : (nextUnstable ls).head? = some e0) :
    uint.Z e0.Index' = uint.Z ls.inprogress := by
  obtain ⟨⟨Hpre, -⟩, Hip1, Hip2, Hidx⟩ := Hpst Hsn
  simp only [logOffset] at Hpre Hip1 Hip2
  have hP := uint_nat_eq ls.prev.index'
  have hI := uint_nat_eq ls.inprogress
  unfold nextUnstable at he0
  simp only [logOffset] at he0
  have hk : ls.uents[(uint.Z ls.inprogress - (uint.Z ls.prev.index' + ls.sents.length + 1)).toNat]?
      = some e0 := by
    rw [List.head?_drop] at he0; exact he0
  have hk' : (ls.sents ++ ls.uents)[ls.sents.length +
      (uint.Z ls.inprogress - (uint.Z ls.prev.index' + ls.sents.length + 1)).toNat]? = some e0 := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hk
  have := Hidx _ _ hk'
  push_cast at this
  omega

/-- (2026-12-01, #66 T3, helper s) ... and it is the log's entry there. -/
theorem nextUnstable_head_log (ls : LogState) (Hpst : PersistCut ls) (Hsn : ls.snap = none)
    (e0 : EntryM) (he0 : (nextUnstable ls).head? = some e0) :
    plogTermAt ls.prev (ls.sents ++ ls.uents) e0.Index' = some e0.Term' := by
  obtain ⟨⟨Hpre, -⟩, Hip1, Hip2, Hidx⟩ := Hpst Hsn
  simp only [logOffset] at Hpre Hip1 Hip2
  have hP := uint_nat_eq ls.prev.index'
  have hI := uint_nat_eq ls.inprogress
  unfold nextUnstable at he0
  simp only [logOffset] at he0
  have hk : ls.uents[(uint.Z ls.inprogress - (uint.Z ls.prev.index' + ls.sents.length + 1)).toNat]?
      = some e0 := by
    rw [List.head?_drop] at he0; exact he0
  have hk' : (ls.sents ++ ls.uents)[ls.sents.length +
      (uint.Z ls.inprogress - (uint.Z ls.prev.index' + ls.sents.length + 1)).toNat]? = some e0 := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hk
  exact plogTermAt_lookup _ _ _ _ e0 hk' (Hidx _ _ hk')

/-- `ReadyFacts` from the log's facts at the hand-out (`ownRawNodeReady_handout`). -/
theorem readyFacts_of (D : RaftState) (p : HardStateM) (ls : LogState) (t v : w64)
    (d ce es fp : List EntryM) (L : Option SnapLoan)
    (Hfp : FullOk ls.prev fp)
    (HD' : DurFull (readyDurable D (HardStateM.mk t v ls.committed) L es)
      (fp ++ (ls.sents ++ ls.uents)))
    (HDt : L = none → DurFull D (fp ++ ls.stored) ∧ uint.Z D.base.index' ≤ uint.Z ls.prev.index')
    (Hpc0 : uint.Z p.Commit' ≤ uint.Z ls.committed)
    (Hpip : ls.snap = none → uint.Z p.Commit' < uint.Z ls.inprogress)
    (Hpsn : ∀ l, L = some l → uint.Z p.Commit' < uint.Z l.snap.Metadata'.Index')
    (HL : L = none → ls.snap = none)
    (Hpv : ∀ l, L = some l → ls.prev = snapId l.snap)
    (Hpst : PersistCut ls) (Hes : es = nextUnstable ls)
    (Hcm : uint.Z ls.committed ≤ uint.Z ls.prev.index' + (ls.sents.length : Int)
        + (ls.uents.length : Int))
    (Hpc : uint.Z ls.prev.index' ≤ uint.Z ls.committed)
    (Hcel : L = none → d.length + ce.length ≤ uint.nat ls.committed)
    (Hpa : L = none → uint.nat ls.prev.index' ≤ d.length)
    (Hag : L = none → ∀ k e, (ls.sents ++ ls.uents)[k]? = some e →
      uint.nat ls.prev.index' + k < (d ++ ce).length →
      (d ++ ce)[uint.nat ls.prev.index' + k]? = some e)
    (Hty : (∀ e ∈ es, uint.Z e.Type' ≤ 2) ∧ (es.Pairwise fun a b => uint.nat a.Term' ≤ uint.nat b.Term' ∧ uint.nat a.Index' < uint.nat b.Index')) :
    ReadyFacts D p (HardStateM.mk t v ls.committed) d ce es L := by
  have hfl : (fp.length : Int) = uint.Z ls.prev.index' := Hfp.1
  have hP := uint_nat_eq ls.prev.index'
  have hC := uint_nat_eq ls.committed
  have hlast := DurFull.last HD'
  simp only [List.length_append] at hlast
  refine ⟨Hty, Hpc0, ?_, ?_⟩
  · show uint.nat ls.committed ≤ _
    rw [hlast]; omega
  cases hl : L with
  | some l =>
    refine ⟨Hpsn l hl, ?_⟩
    show uint.Z l.snap.Metadata'.Index' ≤ uint.Z ls.committed
    have := Hpv l hl
    rw [this] at Hpc; exact Hpc
  | none =>
    have Hsn := HL hl
    obtain ⟨⟨Hpre, -⟩, Hip1, Hip2, Hidx⟩ := Hpst Hsn
    simp only [logOffset] at Hpre Hip1 Hip2
    obtain ⟨HDf, Hb⟩ := HDt hl
    have hDl := DurFull.last HDf
    simp only [List.length_append] at hDl
    have hI := uint_nat_eq ls.inprogress
    -- the entries not yet handed out start at `offsetInProgress`
    have He0 : ∀ e0, es.head? = some e0 → uint.Z e0.Index' = uint.Z ls.inprogress := by
      intro e0 he0
      rw [Hes] at he0
      unfold nextUnstable at he0
      simp only [logOffset] at he0
      have hk : ls.uents[(uint.Z ls.inprogress - (uint.Z ls.prev.index' + ls.sents.length + 1)).toNat]?
          = some e0 := by
        rw [List.head?_drop] at he0; exact he0
      have hk' : (ls.sents ++ ls.uents)[ls.sents.length +
          (uint.Z ls.inprogress - (uint.Z ls.prev.index' + ls.sents.length + 1)).toNat]? = some e0 := by
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hk
      have := Hidx _ _ hk'
      push_cast at this
      omega
    have Hplen := Hpre.length_le
    simp only [List.length_append, List.length_take] at Hplen
    refine ⟨fun e0 he0 => ?_, ?_, fun j e hj hb => ?_, fun e0 he0 => ?_⟩
    · have := He0 e0 he0
      have h2 := uint_nat_eq e0.Index'
      rw [hDl]; omega
    · simp only [List.length_append]; have := Hcel hl; omega
    · have hjl : j < ce.length := (List.getElem?_eq_some_iff.1 hj).1
      have Hpa' := Hpa hl
      have Hcel' := Hcel hl
      -- position `|d| + j` of the full log, past the boundary, is the log's
      have hk : d.length + j - uint.nat ls.prev.index' < (ls.sents ++ ls.uents).length := by
        simp only [List.length_append]; omega
      obtain ⟨e', he'⟩ : ∃ e', (ls.sents ++ ls.uents)[d.length + j - uint.nat ls.prev.index']? =
          some e' := ⟨_, List.getElem?_eq_getElem hk⟩
      have Hx := Hag hl _ e' he' (by simp only [List.length_append]; omega)
      rw [show uint.nat ls.prev.index' + (d.length + j - uint.nat ls.prev.index') = d.length + j by
        omega, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hj] at Hx
      cases Hx
      rw [hl] at HD'
      obtain ⟨HDe, -⟩ := HD'
      have hbase : (readyDurable D (HardStateM.mk t v ls.committed) none es).base = D.base := rfl
      rw [HDe, List.getElem?_drop, hbase]
      rw [hbase] at hb
      have hBl : uint.nat D.base.index' ≤ uint.nat ls.prev.index' := by
        have := uint_nat_eq D.base.index'; omega
      rw [show uint.nat D.base.index' + (d.length + j - uint.nat D.base.index') =
        fp.length + (d.length + j - uint.nat ls.prev.index') by omega,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact he'
    · have := He0 e0 he0
      have := Hpip Hsn
      omega

/-- (2026-11-01, durability stage II (k), fix C) Two readings of a `Ready`'s soft state agree, each
`none` at a `nil` pointer. -/
theorem softStateIs_agree (p : Loc) (ss1 ss2 : Option (w64 × StateType))
    (H1 : p = null → ss1 = none) (H2 : p = null → ss2 = none) :
    softStateIs (GF := GF) p ss1 ∗ softStateIs p ss2 ⊢ ⌜ss1 = ss2⌝ := by
  rcases ss1 with _ | ⟨l1, r1⟩ <;> rcases ss2 with _ | ⟨l2, r2⟩
  · iintro -; ipureintro; rfl
  · unfold softStateIs; iintro ⟨%Hn, -⟩; exact absurd (H2 Hn) (by simp)
  · unfold softStateIs; iintro ⟨-, %Hn⟩; exact absurd (H1 Hn) (by simp)
  · unfold softStateIs
    iintro ⟨⟨-, #Hl1, #Hr1⟩, ⟨-, #Hl2, #Hr2⟩⟩
    icombine Hl1 Hl2 gives %Hl
    icombine Hr1 Hr2 gives %Hr
    ipureintro; rw [Hl, Hr]

/-- (2026-11-01, durability stage II (k), fix C) At role leader the outbox's messages to others
have their facts (R9, `ownRaftGhost_leader_outbox`), as a persistent fact read off the ghost state. -/
theorem ownRaftGhost_leader_keep (γ : RaftNames) (id : w64) (ps : PState) {md : Bool} :
    ownRaftGhost (GF := GF) γ id ps md ⊢
      □ (⌜ps.role = .leader⌝ -∗ [∗list] m ∈ ps.outbox, ⌜m.dst ≠ id⌝ -∗ isMessage γ m) := by
  unfold ownRaftGhost
  iintro ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  iintro !> %Hrole
  iapply (BigSepL.bigSepL_mono (Φ := fun _ m => outMsgOk (GF := GF) γ id ps πc (virt V πc) m)
    fun _ => outMsgOk_leader γ id ps πc (virt V πc) _ Hrole) $$ Hout

/-- (restart S7.3, 2026-11-14) **The outbox's snapshots' destination facts, outright**
(`outMsgOk_snapDst`): read off the ghost state as a persistent fact, behind no fragment of the
batch's maps (they read only the committed log and the sender's configuration at its step). -/
theorem ownRaftGhost_snap_keep (γ : RaftNames) (id : w64) (ps : PState) {md : Bool} :
    ownRaftGhost (GF := GF) γ id ps md ⊢
      □ ([∗list] m ∈ ps.outbox, ⌜m.ty = .snap⌝ -∗ snapDstOk γ m.dst) := by
  unfold ownRaftGhost
  iintro ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  iintro !>
  iapply (BigSepL.bigSepL_mono (Φ := fun _ m => outMsgOk (GF := GF) γ id ps πc (virt V πc) m)
    fun _ => by
      iintro #H %Hty
      iapply outMsgOk_snapDst γ id ps πc (virt V πc) _ Hty $$ H) $$ Hout

/-- (raft-final, 2026-10-29) The transfer records' witnesses (`xfW`), read out of `ghostRest`: what a
`Ready`'s messages' `isRaftMsg` takes (`outboxRelP_isRaftMsgs`); (W02 `hBF`, stage 4) and
a snapshot's `wirePeer` (`wirePeers_of_q`). Moved here from `LemmasReadyR`. -/
theorem ghostRest_xfW (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState) :
    ghostRest (GF := GF) γ md c id s ⊢ xfW γ s ∗ ghostRest γ md c id s := by
  unfold ghostRest
  iintro ⟨%Hn, H, #Hl, #Hw, #Hx⟩
  iframe Hl H Hw Hx
  ipureintro; exact Hn

/-- I-R. (W02 `hBF`, stage 4) The queued snapshots' `wirePeer`, from the queue's `SnapPeerQ` and
`xfW`'s `peW`. -/
theorem wirePeers_of_q (γ : RaftNames) (s : NState) (ms : List QMsg)
    (Hp : ∀ q ∈ ms, SnapPeerQ s q.st) :
    xfW (GF := GF) γ s ⊢ [∗list] q ∈ ms, wirePeer (GF := GF) γ q.st := by
  induction ms with
  | nil =>
    iintro -
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | cons q ms ih =>
    iintro #Hxf
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · unfold wirePeer
      iintro !> %hb
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (Hp q List.mem_cons_self hb.2)
      unfold xfW peW
      icases Hxf with ⟨-, -, -, #Hpe⟩
      ihave #Hk := (BigSepM.bigSepM_lookup (Φ := fun (k : w64) _ =>
          iprop(□ (⌜γ.reBoot ≠ []⌝ -∗ peerEvidence (GF := GF) γ k)))
        (i := q.st.msg.To') hu) $$ Hpe
      iapply Hk $$ %hb.1
    · iapply (ih (fun q' hq' => Hp q' (List.mem_cons_of_mem _ hq'))) $$ Hxf

/-- The storage's hand-out for the entries a computed `Ready` hands out (2026-10-10): the
right to append them, ahead of `acceptReady` (`ownRaftLog_handout`). `node.go` runs it in
the atomic update of `readyc <- rd`, giving the right to the application with the `Ready`;
`acceptReady` takes the node after it. Since 2026-10-13 also the drain of the abstract
outbox (`Step.drain`, `ownRaftGhost_drain`), handing out with each message its read credit
(one for a `MsgReadIndex`). (D22 S-d3a, 2026-10-21) With a snapshot (`L`), the storage itself
(`ownRaftLog_lend`, `readyOut`). (2026-11-01, durability stage II (k), fix C) **The hand-out is the cut**
(`ownRaftGhost_cut`, in place of the outbox's drain): with the node's generation `g` (a share of
it and its free queue), the batch is queued, entering the recorded durable state with the batch
applied (`readyDurable`), and the messages' facts are behind its maps' fragments (`W`, recorded
in `RNState.bw` for the self-addressed responses `acceptReady` queues), at role leader at once. -/
theorem ownRawNodeReady_handout_at (E : CoPset) (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (rd : Ready) (ce es : List EntryM) (ms : List QMsg) (L : Option SnapLoan) (x : CrashNames)
    (qf : Qp) (g : Nat)
    (hrd : HardStateM) (s : NState) (HE : ↑(slotN γ id) ⊆ E) (HC : ↑(crashNs γ id) ⊆ E) :
    ⊢ hsOpt rd.HardState' hrd -∗ notCrashed -∗ genView γ id x qf g -∗ slotFree γ id g -∗
      ownRawNodeReadyS (GF := GF) γ rn id rs rd ce es ms false L s ={E}=∗
      notCrashed ∗ ∃ (W : DurMaps) (ss : Option (w64 × StateType)),
      ownRawNodeReadyS γ rn id { rs with bw := W } rd ce es ms true L s ∗
      readyOut rs.storage rs.sn es L ∗
      -- (U8 v2) the committed entries below the batch, frozen; raft's certified terms of the
      -- committed log handed out
      (⌜L ≠ none⌝ ∨ ceFrozen rs.storage rs.delivered.length ce es) ∗
      dlvKeysAt rs.sn rs.delivered.length ((dlvAfter rs.delivered ce L).drop rs.delivered.length) ∗
      ([∗list] q ∈ ms, rdCred γ (if q.st.msg.Type' = MsgReadIndex then 1 else 0)) ∗
      -- (2026-10-19, D21 M6) and each proposal's tickets
      ([∗list] q ∈ ms, stTks γ q.st) ∗
      -- (2026-10-18, D19b stage 5) the indices handed out are within the log
      readyIdx γ rs.delivered ce es ∗
      -- (2026-11-01, durability stage II (k), fix C) the cut: the batch queued in generation `g`,
      -- entering the recorded durable state with the batch applied, its maps `W`; the messages'
      -- facts behind `W`'s fragments, and at role leader (after the `Ready`'s soft state `ss`) at
      -- once (R9)
      genView γ id x qf g ∗ pendBatch γ id g (readyDurable rs.dur (phsNext rs.phs hrd) L es) W ∗
      softStateIs rd.SoftState' ss ∗ ⌜rd.SoftState' = null → ss = none⌝ ∗
      ([∗list] q ∈ ms, □ (durFrags γ id W -∗ releasedRaftMsg γ id q.st)) ∗
      □ (⌜roleAfter rs.role ss = StateLeader⌝ -∗ [∗list] q ∈ ms, releasedRaftMsg γ id q.st) ∗
      -- (restart S7.3, 2026-11-14) the messages' `MsgSnap` facts, at once (not behind `W`'s
      -- fragments: they read only the committed log and the sender's configuration at its step)
      ([∗list] q ∈ ms, snapToOk γ id q.st) ∗
      readyMsgOrigins γ id rs.sn ms ∗ handoutOrigins γ id rs.sn (phsNext rs.phs hrd).Term' ms (dlvAfter rs.delivered ce L).length (L.map (fun l => l.snap.Metadata'.Index')) ∗
      -- (2026-11-01, durability stage II (m)) what the `Ready` is past, and within (`ReadyFacts`)
      ⌜ReadyFacts rs.dur rs.phs (phsNext rs.phs hrd) rs.delivered ce es L⌝ ∗
      -- (2026-11-30, #66/#67 S0) the `Ready`'s term and vote past the durable state the batch is
      -- cut from (`PhsOk`'s `DurTVLe`)
      ⌜DurTVLe rs.dur (phsNext rs.phs hrd).Term' (phsNext rs.phs hrd).Vote'⌝ ∗
      -- (2026-12-01, #66 tier 2, T2 stage 3) the lag cut's witness against it (`lagWit`); (2026-12-01,
      -- #66 T3b) with the batch's bounds and the drop witness at the `Ready`'s term (`lagWitD`)
      lagWitD γ id rs.dur (phsNext rs.phs hrd).Term' (L.map (·.snap)) es := by
  iintro #Hh Hnc Hlive Hfree H
  -- (U8 v2) a lent snapshot's committed log ends at it
  ihave %Hllast : ⌜∀ l, L = some l → plogLast base0 l.dlv = snapId l.snap⌝ $$ [H]
  · cases L with
    | none => ipureintro; intro l h; cases h
    | some l0 =>
      ihave H : ownRawNodeReady (GF := GF) γ rn id rs rd ce es ms false (some l0) $$ [H]
      · iunfold ownRawNodeReady; iexists s; iexact H
      icases ownRawNodeReady_loanLast γ rn id rs rd ce es ms false l0 $$ H with ⟨%Hx, -⟩
      ipureintro; intro l h; cases h; exact Hx
  icases H with ⟨%c, %fp, %ds, %rnv, %sv, %hprev, H⟩
  iNamed H
  iclear Hout
  iunfold ownRaftPhysReady at Hphys
  icases Hphys with ⟨%rsl, %sl1, %sl2, %ms1, %ms2, Hphys⟩
  iNamed Hphys
  simp only [Bool.false_eq_true, ↓reduceIte]
  imod restoreLedger_ready γ id rs.sn s $$ Hledger with ⟨Hledger, #Hmark, #Hview, #Hseen⟩
  icases (entails_wand (persistent_entails_left (restoreLedger_send_all γ id rs.sn s)))
    $$ Hledger with ⟨Hledger, #Htimed⟩
  icases (entails_wand (persistent_entails_left (restoreLedger_outbox γ id rs.sn s)))
    $$ Hledger with ⟨Hledger, #Hqueued⟩
  ihave Hlog : ownRaftLog s.log s.logst $$ [Hlog]
  · iExactEq Hlog; rfl
  -- (2026-10-18, D19b stage 5) the indices handed out, from the log and the ghost state
  icases ownRaftLog_pure _ _ (LogIndicesOk s.logst.prev (s.logst.sents ++ s.logst.uents) ∧
      uint.Z s.logst.prev.index' + (s.logst.sents.length : Int) + 1 ≤ uint.Z s.logst.inprogress ∧
      uint.Z s.logst.applying ≤ uint.Z s.logst.committed ∧
      uint.Z s.logst.committed ≤ uint.Z s.logst.prev.index' + (s.logst.sents.length : Int)
        + (s.logst.uents.length : Int) ∧
      (logOffset s.logst ≤ uint.Z s.logst.inprogress ∧
        uint.Z s.logst.inprogress ≤ logOffset s.logst + (s.logst.uents.length : Int)) ∧
      uint.Z s.logst.prev.index' ≤ uint.Z s.logst.committed ∧
      (s.logst.snap = none → uint.Z s.logst.prev.index' ≤ uint.Z s.logst.applied) ∧
      uint.Z s.logst.applied ≤ uint.Z s.logst.applying)
    (fun _ _ Hidx _ _ Hoff Hpc Hpa Hcm Hipb Happ =>
      ⟨Hidx, by omega, Happ.2, Hcm, by unfold logOffset; omega, Hpc.1, Hpa, Happ.1⟩) $$ Hlog
    with ⟨%Hlf, Hlog⟩
  obtain ⟨Hidx, Hoff, Hapc, Hcm, Hip, Hpc, Hpa0, Hapa⟩ := Hlf
  have Hri := readyIdx_pure s.logst rs.delivered ce Hidx (by unfold logOffset; omega) Hapc
    Hcm Hdlen Hceok
  icases ownRaftLog_applying_lt _ _ $$ Hlog with ⟨%Hai, Hlog⟩
  icases ownRaftLog_snap_facts _ _ $$ Hlog with ⟨%Hsf, Hlog⟩
  -- the storage: the right to append the batch, or (a snapshot) the storage itself
  icases rdSnapRel_facts γ rs rd ce L s $$ Hrdz with ⟨%Hrdp, Hrdz⟩
  have Hlt0 : ∀ l, L = some l → s.logst.lent = false := by
    intro l _
    have h1 := Hgh_unst.1.2.1.1
    rw [h1, Hloan.1.1, Hloan.2]; rfl
  have hA := uint_nat_eq s.logst.applying
  have hC := uint_nat_eq s.logst.committed
  have hP := uint_nat_eq s.logst.prev.index'
  have hI := uint_nat_eq s.logst.inprogress
  have Hdl : rs.delivered.length = uint.nat s.logst.applying := by rw [Hdlen]; rfl
  have Hpv : ∀ l, L = some l → s.logst.prev = snapId l.snap := fun l hl =>
    (Hsf.2.2.2 _ (Hrdp.2 l hl).2.1).1
  -- (U8 v2) the committed log handed out agrees with the log (`ownStepGhost_cmt_ents`)
  have Hcel : L = none → uint.nat s.logst.applying + ce.length ≤ uint.nat s.logst.committed := by
    intro _
    cases hc : ce.getLast? with
    | none => rw [List.getLast?_eq_none_iff.mp hc]; simp only [List.length_nil]; omega
    | some e => have := Hceok e hc; omega
  have Hpa : L = none → uint.nat s.logst.prev.index' ≤ uint.nat s.logst.applying := by
    intro h
    have := Hpa0 (Hrdp.1 h).2
    omega
  icases ownRaftLog_restoreCerts s.log s.logst $$ Hlog with ⟨#HcsLog, #HpendIndex, Hlog⟩
  iunfold logRestoreCerts at HcsLog
  icases HcsLog with ⟨-, %hBound⟩
  have hMax : maxRestored s.logst.ksn ≤ (dlvAfter rs.delivered ce L).length := by
    apply Nat.le_trans (maxRestored_le _ _ hBound)
    cases L with
    | none => simpa [dlvAfter, Hdl] using Nat.le_trans (Hpa rfl) (Nat.le_add_right (uint.nat s.logst.applying) ce.length)
    | some l =>
      have hlen := (Hrdp.2 l rfl).2.2.2.2.2.2.2.2.1
      rw [Hpv l rfl]
      change uint.nat l.snap.Metadata'.Index' ≤ l.dlv.length
      word
  ihave #Hobs : handoutOrigins γ id rs.sn rs.term ms (dlvAfter rs.delivered ce L).length (L.map (fun l => l.snap.Metadata'.Index')) $$ []
  · unfold handoutOrigins
    iexists s.logst.ksn
    isplitr
    · ipureintro; exact hMax
    rw [Htrm]
    iframe Hmark Htimed
    isplitr
    · iintro %q %hq %sv %hs %k %hk
      have hm := outboxRelP_snapshot Houtbox (Hmslen.subset (List.mem_append_left _ hq)) hs.1 hs.2
      iunfold queuedRestoreTerms at Hqueued
      icases Hqueued $$ %_ %hm %(by rfl) with ⟨-, #Hterms⟩
      ihave #Hterm := Hterms $$ %k %hk
      iExactEq Hterm; rfl
    isplitr
    · rw [Hstor.2, Hgh_unst.1.2.2]
      iapply qSrcs_sub s.gh.sn (ms1 ++ ms2) ms
        (fun q hq => Hmslen.subset (List.mem_append_left _ hq)) (· ∈ s.logst.ksn) $$ Hscert
    isplitr
    · iintro %i %hi
      cases L with
      | none => cases hi
      | some l =>
        have hix : l.snap.Metadata'.Index' = i := Option.some.inj hi
        ihave %hp := HpendIndex $$ %(snapId l.snap) %((Hrdp.2 l rfl).2.1)
        obtain ⟨k, hk, hid⟩ := hp
        have he : k.sid.index' = i := (congrArg entryID.index' hid).trans hix
        rw [← he]; iapply Hseen $$ %k %hk
    isplitr
    · imodintro; iintro %q %hq %sv %hs #Hsi
      have hm := outboxRelP_snapshot Houtbox (Hmslen.subset (List.mem_append_left _ hq)) hs.1 hs.2
      iunfold queuedRestoreTerms at Hqueued
      icases Hqueued $$ %_ %hm %(by rfl) with ⟨%hcommit, -⟩
      change uint.Z sv.Metadata'.Index' ≤ uint.Z s.logst.committed at hcommit
      ihave %hmem := installSeen_mem rs.sn.installs _ (by exact (show uint.nat sv.Metadata'.Index' ≤ uint.nat s.logst.committed by word)) $$ Hview Hsi
      obtain ⟨k, hk, hi⟩ := List.mem_map.1 hmem
      iexists k; ipureintro; exact ⟨hk, by word⟩
    -- (2026-11-24, the lifetime law) every `MsgSnap` past the attachment's term floor (`LifeOk`)
    · ipureintro
      intro q hq hsnap
      have h := Hxf.life.2.2 q (Hmslen.subset (List.mem_append_left _ hq)) hsnap
      rw [Hstor.2, Hgh_unst.1.2.2]; exact h
  ihave %Hag : ⌜L = none → ∀ k e, (s.logst.sents ++ s.logst.uents)[k]? = some e →
      uint.nat s.logst.prev.index' + k < (rs.delivered ++ ce).length →
      (rs.delivered ++ ce)[uint.nat s.logst.prev.index' + k]? = some e⌝ $$ [Hghost]
  · cases L with
    | some _ => ipureintro; intro h; cases h
    | none =>
      icases ownStepGhost_cmt_ents γ _ c id s (rs.delivered ++ ce)
        (by rw [List.length_append, Hdl]; have := Hcel rfl; omega) $$ Hcommitted Hghost
        with ⟨%Hx, -⟩
      ipureintro; intro _; exact Hx
  -- (U8 v2) raft certifies the terms of the committed log handed out
  have HKlen : rs.delivered.length +
      ((dlvAfter rs.delivered ce L).drop rs.delivered.length).length =
      (dlvAfter rs.delivered ce L).length := by
    rw [List.length_drop]
    cases L with
    | none => simp only [dlvAfter, List.length_append]; omega
    | some l =>
      have := (Hrdp.2 l rfl).2.2.2.2.2.2.2.1.length_le
      simp only [dlvAfter]; omega
  have HKc : ((rs.delivered.length +
      ((dlvAfter rs.delivered ce L).drop rs.delivered.length).length : Nat) : Int) ≤
      uint.Z s.logst.committed := by
    rw [HKlen]
    cases L with
    | none => simp only [dlvAfter, List.length_append]; have := Hcel rfl; omega
    | some l =>
      have hsr := (Hrdp.2 l rfl).2
      have h1 : (l.dlv.length : Int) = uint.Z l.snap.Metadata'.Index' := by
        rw [hsr.2.2.2.2.2.2.2.1]; have := hsr.2.2.2.1; omega
      have h2 : uint.Z s.logst.prev.index' = uint.Z l.snap.Metadata'.Index' := by
        rw [Hpv l rfl]; rfl
      simp only [dlvAfter]; omega
  have HKt : ∀ (k : Nat) (e : EntryM),
      ((dlvAfter rs.delivered ce L).drop rs.delivered.length)[k]? = some e →
      uint.Z s.logst.prev.index' ≤ ((rs.delivered.length + k + 1 : Nat) : Int) →
      plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents)
        (W64 ((rs.delivered.length + k + 1 : Nat) : Int)) = some e.Term' := by
    intro k e hk hp
    cases L with
    | none =>
      simp only [dlvAfter, List.drop_left] at hk
      rw [Hdl]
      exact cmt_termAt s.logst rs.delivered ce Hdl (Hpa rfl) Hcm (Hcel rfl) (Hag rfl) k e hk
    | some l =>
      have hsr := (Hrdp.2 l rfl).2
      simp only [dlvAfter] at hk
      have hkl := (List.getElem?_eq_some_iff.1 hk).1
      rw [List.length_drop] at hkl
      have hdl' : (l.dlv.length : Int) = uint.Z l.snap.Metadata'.Index' := by
        rw [hsr.2.2.2.2.2.2.2.1]; have := hsr.2.2.2.1; omega
      have h2 : uint.Z s.logst.prev.index' = uint.Z l.snap.Metadata'.Index' := by
        rw [Hpv l rfl]; rfl
      -- the only index at or past the boundary is the snapshot's, the loan's last entry
      have hlast : rs.delivered.length + k + 1 = l.dlv.length := by omega
      have he : l.dlv.getLast? = some e := by
        rw [List.getElem?_drop] at hk
        rw [List.getLast?_eq_getElem?, show l.dlv.length - 1 = rs.delivered.length + k by omega]
        exact hk
      have hl := Hllast l rfl
      unfold plogLast at hl
      rw [he] at hl
      have ht : e.Term' = l.snap.Metadata'.Term' := by
        have := congrArg entryID.term' hl; simpa [entId, snapId] using this
      have hw : W64 ((rs.delivered.length + k + 1 : Nat) : Int) = s.logst.prev.index' := by
        rw [Hpv l rfl, hlast]; apply BitVec.eq_of_toNat_eq
        simp only [snapId]; word
      rw [hw, plogTermAt_base, Hpv l rfl, ht]; rfl
  -- (2026-11-02, stage II (p)) the indices above the committed log handed out and at or below the
  -- certified height are the attach record's (`SdtTie`), whose terms are certified (`storCaught`)
  -- and the committed log's (`ctCommitted`): handed out again
  have Hsdl : sdtLen rs = rs.delivered.length := by unfold sdtLen; rw [Hloan.2]
  have Hsdt1 : rs.delivered.length ≤ s.logst.dtk := Hsdl ▸ Hsdt.1
  have Hsdt2 := Hsdt.2
  rw [Hsdl, Hstor.2] at Hsdt2
  icases ownRaftLog_caught _ _ $$ Hlog with ⟨#Hcu, Hlog⟩
  icases ownStepGhost_certLink γ _ c id s $$ Hghost with ⟨#Hcl, Hghost⟩
  iunfold certLink at Hcl
  icases Hcl with ⟨-, Hcl, -⟩
  iunfold ctCommitted at Hcl
  icases Hcl with ⟨%Lc, #HLc, %HLct⟩
  rw [← Hgh_unst.1.2.2] at HLct
  icases rdSnapRel_cmt γ rs rd ce L s $$ Hrdz with ⟨#HcL, Hrdz⟩
  ihave #HcD : isCommitted γ (dlvAfter rs.delivered ce L) $$ []
  · cases L with
    | none => simp only [dlvAfter]; iexact Hcommitted
    | some l => simp only [dlvAfter]; iapply HcL $$ %l %rfl
  ihave #Hgap : iprop(□ ∀ (k : Nat) (e : EntryM),
      ⌜((dlvAfter rs.delivered ce L).drop rs.delivered.length)[k]? = some e ∧
        rs.delivered.length + k + 1 ≤ s.logst.dtk⌝ -∗
      (rs.delivered.length + k + 1) ↪[s.logst.sn.gd]□ e.Term') $$ []
  · iintro !> %k %e %Hke
    obtain ⟨Hk, Hle⟩ := Hke
    obtain ⟨Hc0, t, Hct⟩ := Hsdt2 (rs.delivered.length + k + 1) (by omega) Hle
    obtain ⟨-, HLt⟩ := HLct _ t Hct Hc0
    rw [show rs.delivered.length + k + 1 - 1 = rs.delivered.length + k by omega] at HLt
    rw [List.getElem?_drop] at Hk
    icases isCommitted_agree γ Lc (dlvAfter rs.delivered ce L) $$ HLc HcD with %Hpre
    have Hte : t = e.Term' := by
      cases hL : Lc[rs.delivered.length + k]? with
      | none => rw [hL] at HLt; cases HLt
      | some x =>
        rw [hL] at HLt
        simp only [Option.map_some, Option.some.injEq] at HLt
        rw [← HLt, pfx_agree Hpre hL Hk]
    subst Hte
    iunfold storCaught at Hcu
    icases Hcu with ⟨-, #Hcu'⟩
    iapply Hcu' $$ %_ %_ %(And.intro Hc0 Hct)
  imod ownRaftLog_certify_gap s.log ((dlvAfter rs.delivered ce L).drop rs.delivered.length)
    s.logst rs.delivered.length Hsdt1 HKc (fun k e hk _ hp => HKt k e hk hp) $$ Hgap Hlog
    with ⟨Hlog, #Hkeys⟩
  rw [HKlen]
  imod ownRaftLog_rdy_out s.log
    { s.logst with dtk := max s.logst.dtk (dlvAfter rs.delivered ce L).length } es L
    rs.storage Hunp Hes Hstor.1
    (fun h => (Hrdp.1 h).2)
    (fun l h => ⟨(Hrdp.2 l h).2.1, (Hrdp.2 l h).2.2.1⟩) Hlt0 $$ Hlog
    with ⟨Hlog, Hout, #Hfrz⟩
  ihave Hlog : ownRaftLog s.log
      (rdyLog true L.isSome s.logst (max s.logst.dtk (dlvAfter rs.delivered ce L).length))
    $$ [Hlog]
  · iExactEq Hlog; rfl
  -- (U8 v2) the committed entries below the batch, frozen (`ceFrozen_pure`)
  ihave #Hcef : iprop(⌜L ≠ none⌝ ∨ ceFrozen rs.storage rs.delivered.length ce es) $$ []
  · cases L with
    | some _ => ileft; ipureintro; simp
    | none =>
      iright
      icases Hfrz with (%Hn | #Hfrz)
      · exact absurd rfl Hn
      obtain ⟨Hte, Hdisj⟩ := ceFrozen_pure s.logst rs.delivered ce Hdl (Hpa rfl) Hidx Hcm Hip
        (by omega) (Hcel rfl) (Hag rfl)
      unfold ceFrozen
      iexists min ce.length (frozenEnd s.logst - uint.nat s.logst.applying)
      isplitl
      · iapply storLog_sub _ _ 0 (min ce.length (frozenEnd s.logst - uint.nat s.logst.applying))
          _ _ _ (by rw [Hdl]) (by rw [List.drop_zero]; exact Hte) $$ Hfrz
      ipureintro
      rcases Hdisj with h | ⟨e0, he0, h⟩
      · left; exact h
      · right; refine ⟨e0, by rw [Hes]; exact he0, by rw [Hdl]; exact h⟩
  iunfold ownStepGhost at Hghost
  icases Hghost with ⟨Hghost, Hrest⟩
  ihave ⟨#Hlr, %HL⟩ := ownRaftGhost_lastRec γ id (toPState s) $$ Hghost
  -- (2026-11-01, durability stage II (k), fix C) **the cut** (`ownRaftGhost_cut`, in place of
  -- `ownRaftGhost_drain`): the hard state after the `Ready` is the node's, its durable base at most
  -- the commit index, its full log the node's (`durTie`, `PersistCut`)
  ihave #Hrdhard' := Hrdhard
  icases Hrdhard' with ⟨%hrd0, #Hrdh0, #Hrdw0, %Hhseq⟩
  ihave #Hrdh0o := hsOptC_hsOpt _ _ $$ Hrdh0
  ihave %Hhh := hsOpt_agree rd.HardState' hrd0 hrd $$ [Hrdh0o Hh]
  · isplitl [] <;> iassumption
  subst Hhh
  ihave #Hrdlead' := Hrdlead
  icases Hrdlead' with ⟨%ss, #Hss, %Hssl⟩
  -- at role leader, the outbox's messages to others need no promise (R9), read before the cut
  icases (entails_wand (persistent_entails_left (ownRaftGhost_leader_keep γ id (toPState s))))
    $$ Hghost with ⟨Hghost, #Hlo⟩
  icases (entails_wand (persistent_entails_left (ownRaftGhost_leader_entered γ id (toPState s))))
    $$ Hghost with ⟨Hghost, #HleaderEntered⟩
  -- (restart S7.3) the outbox's snapshots' destination facts, outright, read before the cut
  icases (entails_wand (persistent_entails_left (ownRaftGhost_snap_keep γ id (toPState s))))
    $$ Hghost with ⟨Hghost, #Hsk⟩
  ihave #Hmss : iprop([∗list] q ∈ ms, snapToOk γ id q.st) $$ []
  · iapply Hmsnap
    rw [show s.outbox = (toPState s).outbox from rfl]
    iexact Hsk
  icases (entails_wand (persistent_entails_left (ownRaftGhost_cmt γ id (toPState s)))) $$ Hghost
    with ⟨Hghost, %fp0, %Hfp0, #Hfr0, -⟩
  have Hpvl : ∀ l, L = some l → s.logst.prev = snapId l.snap ∧ s.logst.sents = [] := fun l hl =>
    ⟨(Hsf.2.2.2 _ (Hrdp.2 l hl).2.1).1, (Hsf.2.2.2 _ (Hrdp.2 l hl).2.1).2.1⟩
  ihave #Hdur' := durTie_tie γ rs s $$ Hdur
  iunfold durTieS at Hdur'
  ihave %Hdbase : ⌜L = none → uint.Z rs.dur.base.index' ≤ uint.Z s.logst.prev.index'⌝ $$ []
  · cases hl : L with
    | some _ => ipureintro; intro h; cases h
    | none =>
      ihave %H := Hdur' $$ %(.inl (Hrdp.1 hl).2) %fp0 %Hfp0 Hfr0
      ipureintro; intro _; exact H.2
  have Hbc : uint.Z (readyDurable rs.dur (phsNext rs.phs hrd0) L es).base.index' ≤
      uint.Z (toPState s).commit := by
    cases hl : L with
    | none =>
      show uint.Z rs.dur.base.index' ≤ uint.Z s.logst.committed
      have := Hdbase hl
      omega
    | some l =>
      show uint.Z (snapId l.snap).index' ≤ uint.Z s.logst.committed
      rw [← (Hpvl l hl).1]; exact Hpc
  ihave #Hdf : iprop(□ ∀ fp, ⌜FullOk (toPState s).base fp⌝ -∗ logRecs γ base0 fp -∗
      ⌜DurFull (readyDurable rs.dur (phsNext rs.phs hrd0) L es) (fp ++ (toPState s).log)⌝) $$ []
  · iintro !> %fp %Hfp #Hrec
    rw [show fp ++ (toPState s).log = fp ++ s.logst.sents ++ s.logst.uents by
      simp [toPState], Hes]
    cases hl : L with
    | none =>
      have Hsn : s.logst.snap = none := (Hrdp.1 hl).2
      ihave %H := Hdur' $$ %(.inl Hsn) %fp %Hfp Hrec
      ipureintro
      unfold readyDurable
      simp only [Option.map_none]
      exact durFull_cut _ _ _ _ _ _ Hpst Hsn Hfp H.1 H.2
    | some l =>
      obtain ⟨-, Hrd⟩ := Hrdp.2 l hl
      obtain ⟨-, -, -, -, -, -, -, -, -, Hnul, -⟩ := Hrd
      obtain ⟨Hprev, Hsents⟩ := Hpvl l hl
      ipureintro
      unfold readyDurable
      simp only [Option.map_some]
      rw [Hnul, Hsents, List.nil_append, List.append_nil]
      have Hfp' : FullOk (snapId l.snap) fp := by rw [← Hprev]; exact Hfp
      have Hidx' := Hidx
      rw [Hprev, Hsents, List.nil_append] at Hidx'
      exact DurFull_next_snap _ _ _ _ _ _ _ Hfp' Hidx'
  -- (2026-11-01, durability stage II (m)) what the `Ready` is past, and within
  ihave %HD'0 := Hdf $$ %fp0 %Hfp0 Hfr0
  ihave %HDt0 : ⌜L = none → DurFull rs.dur (fp0 ++ s.logst.stored) ∧
      uint.Z rs.dur.base.index' ≤ uint.Z s.logst.prev.index'⌝ $$ []
  · cases hl : L with
    | some _ => ipureintro; intro h; cases h
    | none =>
      ihave %H := Hdur' $$ %(.inl (Hrdp.1 hl).2) %fp0 %Hfp0 Hfr0
      ipureintro; intro _; exact H
  -- (2026-11-02, stage II (q), G20) the entries' types, from the log's records
  icases ownRaftGhost_storedRecs_keep γ id (toPState s) $$ Hghost with ⟨Hghost, #Hsr⟩
  ihave %Hty : ⌜∀ e ∈ es, uint.Z e.Type' ≤ 2⌝ $$ []
  · unfold storedRecs
    icases Hsr with ⟨%Hwf, #Hr⟩
    ihave %Hall := logRecs_ty γ _ _ Hwf $$ Hr
    ipureintro
    intro e he
    apply Hall e
    rw [Hes] at he
    unfold nextUnstable at he
    exact List.mem_append_right _ (List.mem_of_mem_drop he)
  ihave %Horder : ⌜es.Pairwise (fun a b => uint.nat a.Term' ≤ uint.nat b.Term' ∧
      uint.nat a.Index' < uint.nat b.Index')⌝ $$ []
  · iunfold storedRecs at Hsr
    icases Hsr with ⟨%hw, #Hr⟩
    ihave #HF := logRecs_full γ (toPState s).base fp0 (toPState s).log Hfp0 $$ Hfr0 Hr
    ihave %hF := logRecs_entryOrder γ _ (full_wf _ _ _ Hfp0 hw) $$ HF
    ipureintro
    have hsub : es.Sublist (fp0 ++ (toPState s).log) := by
      rw [Hes, nextUnstable]
      exact (List.drop_sublist ..).trans ((List.sublist_append_right ..).trans (List.sublist_append_right ..))
    exact hF.sublist hsub
  have Hfacts : ReadyFacts rs.dur rs.phs (phsNext rs.phs hrd0) rs.delivered ce es L := by
    rw [Hhseq] at HD'0 ⊢
    exact readyFacts_of rs.dur rs.phs s.logst s.term s.vote rs.delivered ce es fp0 L Hfp0 HD'0
      HDt0 Hphs.commit_le (fun h => Hphs.2.2.1 (.inl h))
      (fun l hl => Hphs.2.2.2.1 _ (Hrdp.2 l hl).2.1 (fun l' h => by rw [Hloan.2] at h; cases h))
      (fun h => (Hrdp.1 h).2) Hpv Hpst Hes Hcm Hpc (fun h => by rw [Hdl]; exact Hcel h)
      (fun h => by rw [Hdl]; exact Hpa h) Hag ⟨Hty, Horder⟩
  have Hp' := congrArg HardStateM.Term' Hhseq
  have Hv' := congrArg HardStateM.Vote' Hhseq
  have Hc' := congrArg HardStateM.Commit' Hhseq
  -- (2026-11-30, T2 step 2b) with the node's view of the last cut state, `rs.dur`, set to the batch's
  -- (stage 3: the clause against `rs.dur` handed out here gives the lag cut's witness, `cutWitV_cut`)
  imod ownRaftGhost_cut E γ id (toPState s) x qf g (readyDurable rs.dur (phsNext rs.phs hrd0) L es)
    [] (toPState s).outbox rs.dur HE HC (by simp) Hp' Hv' Hc' Hbc (by simp)
    $$ Hdf Hnc Hlive Hfree Hghost [Hdd]
    with ⟨Hnc, Hlive, Hdd, #Hcw, -, %W, %Hkey, Hpb, Hghost, #Hout', Hcr, Htk⟩
  · iExactEq Hdd; first | rfl | simp
  ihave Hdd : cview γ id CrashNames.d (1 : Qp).half
      (if true then readyDurable ({ rs with bw := W } : RNState).dur
        (HardStateM.mk s.term s.vote s.logst.committed) L es
       else ({ rs with bw := W } : RNState).dur) $$ [Hdd]
  · iExactEq Hdd; simp [Hhseq]
  -- I-R. Every response handed out has a term bounded by the cut.
  have HreadyTerm : ∀ q ∈ ms, OutTermOk (toPState s).term s.gh.tc q.st.msg := by
    intro q hq
    obtain ⟨_, hp, hs⟩ := Hmslen
    exact Hout_term q (hs.subset (hp.mem_iff.mpr (List.mem_append_left _ hq)))
  -- (W02 `hBF`, stage 4) a snapshot's destination a peer (`wirePeer`), from the queues' `SnapPeerQ`
  -- and `xfW`'s `peW`
  icases ghostRest_xfW γ _ _ id s $$ Hrest with ⟨#Hxw, Hrest⟩
  ihave #Hwp := wirePeers_of_q γ s ms
    (fun q hq => (Hxf.xq q (Hmslen.subset (List.mem_append_left _ hq))).peer) $$ Hxw
  -- the messages handed out: behind the batch's fragments, and at role leader at once
  ihave #Hmw : iprop([∗list] q ∈ ms, □ (durFrags γ id W -∗ releasedRaftMsg γ id q.st)) $$ []
  · iapply bigSepL_wand_distrib
    iintro !> #Hf
    iapply releasedRaftMsgs_of_source γ id _ _ ms HreadyTerm $$ [] Hwp []
    · iintro !> %hb
      iapply enteredPositive_of_durFrags γ id W _ hb.2 Hkey $$ Hf
    iapply Hmsgl
    rw [show s.outbox = (toPState s).outbox from rfl]
    ihave #Hall := bigSepL_wand_pers (durFrags (GF := GF) γ id W) (isMessage γ) (toPState s).outbox
      $$ Hout' Hf
    iapply (BigSepL.bigSepL_mono (Φ := fun _ x => isMessage (GF := GF) γ x)
      fun _ => by iintro #Hx %_; iexact Hx) $$ Hall
  ihave #Hml : iprop(□ (⌜roleAfter rs.role ss = StateLeader⌝ -∗ [∗list] q ∈ ms, releasedRaftMsg γ id q.st))
    $$ []
  · iintro !> %Hr
    rcases Hssl.2 Hr with hms | hl
    · rw [hms]; iapply BigSepL.bigSepL_nil.2; iempintro
    · ihave #Hpos := HleaderEntered $$ %((proleRole_leader _).2 hl)
      iapply releasedRaftMsgs_of_source γ id _ _ ms HreadyTerm $$ Hpos Hwp []
      iapply Hmsgl
      rw [show s.outbox = (toPState s).outbox from rfl]
      iapply Hlo $$ %((proleRole_leader _).2 hl)
  ihave Htk := msgsTks_subperm γ _ (ms.filterMap (fun q => qProp q.st))
    (by rw [show propsOf (ms.filterMap (fun q => qProp q.st)) = ms.filterMap (fun q => qProp q.st)
        from ?_]
        · exact Hprc
        · unfold propsOf; rw [List.filter_eq_self]; intro a ha
          obtain ⟨q, -, hq⟩ := List.mem_filterMap.1 ha
          unfold qProp at hq; split at hq <;> simp at hq; subst hq
          simp [absMsg, absMsgFrom, Msg.mkV]) $$ Htk
  ihave Htk := msgsTks_qProp γ ms $$ Htk
  ihave Hrest := ghostRest_keep γ _ c id (s := s) (s' := { s with outbox := [] })
    rfl rfl rfl rfl rfl rfl rfl rfl $$ Hrest
  rw [show rdCount (toPState s).outbox - rdCount ([] : List Msg) =
      rdCountM (ms.map QMsg.st) + (rdCount s.outbox - rdCountM (ms.map QMsg.st)) by
    rw [show rdCount ([] : List Msg) = 0 from rfl]; show rdCount s.outbox - 0 = _; omega]
  icases (rdCred_split γ _ _).1 $$ Hcr with ⟨Hcr, -⟩
  ihave Hghost : ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) c id
      { s with outbox := [] } $$ [Hghost Hrest]
  · iunfold ownStepGhost
    iframe Hrest
    rw [show toPState { s with outbox := [] } = { toPState s with outbox := [] } from rfl]
    iexact Hghost
  ihave #Hout2 : iprop([∗list] x ∈ s.outbox, □ (durFrags γ id W -∗ isMessage γ x)) $$ []
  · rw [show s.outbox = (toPState s).outbox from rfl]; iexact Hout'
  ihave #Hstrecs2 : ackInv γ { rs with bw := W } s $$ []
  · iexact Hstrecs
  ihave Hrdz2 : rdSnapRel γ { rs with bw := W } rd ce L s $$ [Hrdz]
  · rw [show rdSnapRel γ { rs with bw := W } rd ce L s = rdSnapRel (GF := GF) γ rs rd ce L s from rfl]
    iexact Hrdz
  ihave #Hdur2 : durTie γ id { rs with bw := W } s $$ []
  · iapply durTie_congr γ (rs := rs) (rs' := { rs with bw := W }) (s := s) rfl rfl rfl rfl rfl $$ Hdur
  ihave #Hrdhard2 : iprop(∃ hrd : HardStateM, hsOptC rd.HardState' hrd ∗ phsWit γ hrd ∗
      ⌜phsNext rs.phs hrd = HardStateM.mk s.term s.vote s.logst.committed⌝) $$ []
  · iexists hrd0; iframe Hrdh0 Hrdw0; ipureintro; exact Hhseq
  ihave #Hrdlead2 : iprop(∃ ss' : Option (w64 × StateType), softStateIs rd.SoftState' ss' ∗
      ⌜(rd.SoftState' = null → ss' = none) ∧
        (roleAfter rs.role ss' = StateLeader → ms = [] ∨ s.role = .leader)⌝) $$ []
  · iexists ss; iframe Hss; ipureintro; exact Hssl
  imodintro
  iframe Hnc
  iexists W, ss
  isplitr [Hout Hcr Htk Hlive Hpb]
  · iexists c, fp, ds, rnv, sv, hprev, gc
    simp only [named, ↓reduceIte]
    iframe Hrn Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hcommitted Hrdself Hrdsoft
      Hrdrs Hce Hce_cap Hents Hsloc Hhist Hledger Hmsgl Hsrcs Hmsnap Hout2 Hstrecs2 Hrdz2 Hdur2 Hrdhard2 Hrdlead2 Hrntr Hdd
    isplitl
    · iunfold ownRaftPhysReady
      iexists rsl, sl1, sl2, ms1, ms2
      simp only [named, ↓reduceIte]
      iframe Hf_id Hf_traceLogger Hf_Term Hf_Vote Hf_readStates HreadStates HreadStates_cap Hf_raftLog
        Hf_state Hf_lead Hf_msgs Hf_msgsAA HmsgsAA HmsgsAA_cap Hself Hother Hundo Hlog Hclose Hscert
      ipureintro
      exact ⟨Houtbox, HmsgsAA_ok, Hout_term, Hgh_out, Hgh_unst, Hxf, Hmslen⟩
    ipureintro
    exact ⟨Hwf, Hin, Hasync, Hdlen, Hunp, Hsnap, Hloan, Htrm, Hstor, Hpvoff, Hrs_out, Hrs_unst,
      Hrs_clb, Hrnfl, Hceok, Hcepre, Hes, Hrdc, Hprc, Hnsout, Houttr, Hsdt, Hrole, Hpst, Hphs, by tr_keep, by tr_keep, by cftie_tac⟩
  isplitl [Hout]
  · rw [Hstor.2]; iexact Hout
  iframe Hcef
  isplitr
  · rw [Hstor.2]; iexact Hkeys
  isplitl [Hcr]
  · iapply rdCred_msgs γ ms $$ Hcr
  isplitl [Htk]
  · iexact Htk
  isplitr [Hlive Hpb]
  · iunfold readyIdx
    iexists plogLastIndexZ (toPState s).base (toPState s).log
    iframe Hlr
    ipureintro
    have Hpl : plogLastIndexZ (toPState s).base (toPState s).log = uint.Z s.logst.prev.index'
        + (s.logst.sents.length : Int) + (s.logst.uents.length : Int) := by
      simp only [plogLastIndexZ, toPState, List.length_append]; push_cast; omega
    rw [Hpl] at HL ⊢
    rw [Hes]
    exact ⟨HL, Hri.1, Hri.2⟩
  have Hdtv : DurTVLe rs.dur (phsNext rs.phs hrd0).Term' (phsNext rs.phs hrd0).Vote' := by
    rw [Hhseq]; exact Hphs.durTV
  have HbatchTerm : (phsNext rs.phs hrd0).Term' = rs.term := (congrArg HardStateM.Term' Hhseq).trans Htrm.symm
  rw [HbatchTerm]
  iframe Hlive Hpb Hss Hmw Hml Hmss Hsrcs Hobs
  isplitr
  · ipureintro; exact Hssl.1
  isplitr
  · ipureintro; exact Hfacts
  isplitr
  · ipureintro; rw [← HbatchTerm]; exact Hdtv
  -- (2026-12-01, T2 stage 3) the lag cut's witness: the volatile clause the cut handed out, (H1) a
  -- snapshot is the volatile base, (H2) without one the batch's first entry is an unstable entry
  -- (2026-12-01, #66 T3b) the drop witness (`rawDrop_rdy`): the batch's snapshot is the pending one,
  -- not lent; without one, its first entry is at the in-progress boundary
  have Hle1 : L = none → ∀ e0, es.head? = some e0 → uint.nat e0.Index' ≤ rs.dur.last + 1 := by
    intro h
    have H4 := Hfacts.2.2.2
    rw [h] at H4
    exact H4.1
  have Hcase : ((L.map (·.snap)) = none ∧ s.logst.snap = none ∧
        uint.Z s.logst.prev.index' < uint.Z s.logst.inprogress ∧
        ∀ e0, es.head? = some e0 → e0.Index' = s.logst.inprogress ∧
          uint.nat e0.Index' ≤ rs.dur.last + 1 ∧
          plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) e0.Index' = some e0.Term') ∨
      (∃ sn, (L.map (·.snap)) = some sn ∧ s.logst.snap = some (snapId sn) ∧
        ∀ l, rs.slent = some l → snapId sn ≠ snapId l.snap) := by
    cases hl : L with
    | none =>
      have Hsn : s.logst.snap = none := (Hrdp.1 hl).2
      refine .inl ⟨rfl, Hsn, by omega, fun e0 he0 => ⟨?_, Hle1 hl e0 he0,
        nextUnstable_head_log s.logst Hpst Hsn e0 (by rw [← Hes]; exact he0)⟩⟩
      apply word.unsigned_inj
      exact nextUnstable_head_ip s.logst Hpst Hsn e0 (by rw [← Hes]; exact he0)
    | some l =>
      refine .inr ⟨l.snap, rfl, (Hrdp.2 l hl).2.1, fun l' h => by rw [Hloan.2] at h; cases h⟩
  unfold lagWitD
  isplitr
  · unfold lagWit
    iexists (toPState s).base, (toPState s).log
    iframe Hcw
    ipureintro
    refine ⟨fun sn hsn => ?_, fun _ e0 he0 => ?_⟩
    · obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hsn
      exact (Hpvl l hl).1.symm
    · have hm : e0 ∈ es := List.mem_of_mem_head? he0
      rw [Hes] at hm
      unfold nextUnstable at hm
      exact List.mem_append_right _ (List.mem_of_mem_drop hm)
  rw [Htrm]
  iapply rawDrop_rdy γ rs s (L.map (·.snap)) es Hcase $$ Hdur

/-- `ownRawNodeReady_handout_at` at the node's state, whatever it is. -/
theorem ownRawNodeReady_handout (E : CoPset) (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (rd : Ready) (ce es : List EntryM) (ms : List QMsg) (L : Option SnapLoan) (x : CrashNames)
    (qf : Qp) (g : Nat)
    (hrd : HardStateM) (HE : ↑(slotN γ id) ⊆ E) (HC : ↑(crashNs γ id) ⊆ E) :
    ⊢ hsOpt rd.HardState' hrd -∗ notCrashed -∗ genView γ id x qf g -∗ slotFree γ id g -∗
      ownRawNodeReady (GF := GF) γ rn id rs rd ce es ms false L ={E}=∗
      notCrashed ∗ ∃ (W : DurMaps) (ss : Option (w64 × StateType)),
      ownRawNodeReady γ rn id { rs with bw := W } rd ce es ms true L ∗
      readyOut rs.storage rs.sn es L ∗
      -- (U8 v2) the committed entries below the batch, frozen; raft's certified terms of the
      -- committed log handed out
      (⌜L ≠ none⌝ ∨ ceFrozen rs.storage rs.delivered.length ce es) ∗
      dlvKeysAt rs.sn rs.delivered.length ((dlvAfter rs.delivered ce L).drop rs.delivered.length) ∗
      ([∗list] q ∈ ms, rdCred γ (if q.st.msg.Type' = MsgReadIndex then 1 else 0)) ∗
      -- (2026-10-19, D21 M6) and each proposal's tickets
      ([∗list] q ∈ ms, stTks γ q.st) ∗
      -- (2026-10-18, D19b stage 5) the indices handed out are within the log
      readyIdx γ rs.delivered ce es ∗
      -- (2026-11-01, durability stage II (k), fix C) the cut: the batch queued in generation `g`,
      -- entering the recorded durable state with the batch applied, its maps `W`; the messages'
      -- facts behind `W`'s fragments, and at role leader (after the `Ready`'s soft state `ss`) at
      -- once (R9)
      genView γ id x qf g ∗ pendBatch γ id g (readyDurable rs.dur (phsNext rs.phs hrd) L es) W ∗
      softStateIs rd.SoftState' ss ∗ ⌜rd.SoftState' = null → ss = none⌝ ∗
      ([∗list] q ∈ ms, □ (durFrags γ id W -∗ releasedRaftMsg γ id q.st)) ∗
      □ (⌜roleAfter rs.role ss = StateLeader⌝ -∗ [∗list] q ∈ ms, releasedRaftMsg γ id q.st) ∗
      -- (restart S7.3, 2026-11-14) the messages' `MsgSnap` facts, at once (not behind `W`'s
      -- fragments: they read only the committed log and the sender's configuration at its step)
      ([∗list] q ∈ ms, snapToOk γ id q.st) ∗
      readyMsgOrigins γ id rs.sn ms ∗ handoutOrigins γ id rs.sn (phsNext rs.phs hrd).Term' ms (dlvAfter rs.delivered ce L).length (L.map (fun l => l.snap.Metadata'.Index')) ∗
      -- (2026-11-01, durability stage II (m)) what the `Ready` is past, and within (`ReadyFacts`)
      ⌜ReadyFacts rs.dur rs.phs (phsNext rs.phs hrd) rs.delivered ce es L⌝ ∗
      -- (2026-11-30, #66/#67 S0) the `Ready`'s term and vote past the durable state the batch is
      -- cut from (`PhsOk`'s `DurTVLe`)
      ⌜DurTVLe rs.dur (phsNext rs.phs hrd).Term' (phsNext rs.phs hrd).Vote'⌝ ∗
      -- (2026-12-01, #66 tier 2, T2 stage 3) the lag cut's witness against it (`lagWit`); (2026-12-01,
      -- #66 T3b) with the batch's bounds and the drop witness at the `Ready`'s term (`lagWitD`)
      lagWitD γ id rs.dur (phsNext rs.phs hrd).Term' (L.map (·.snap)) es := by
  iintro #Hh Hnc Hlive Hfree H
  iunfold ownRawNodeReady at H
  icases H with ⟨%s, H⟩
  imod ownRawNodeReady_handout_at E γ rn id rs rd ce es ms L x qf g hrd s HE HC
    $$ Hh Hnc Hlive Hfree H with ⟨Hnc, %W, %ss, H, Hrest⟩
  imodintro
  iframe Hnc
  iexists W, ss
  iframe Hrest
  iunfold ownRawNodeReady
  iexists s
  iexact H

/-! ## A node with nothing new to hand out (2026-10-10)

`HasReady` returning `false` (`RawNode.HasReady.spec`) leaves the node as `ownRawNodeIdle`:
`ownRawNode` at a state with no queued message, no unstable entry still to be handed out,
no `ReadState` (2026-10-13), (D22 S-d3a) no snapshot to hand out (none pending, or the pending one
in progress), and so the lower bounds `outlb` and `unst` at their least
(`ownRawNodeIdle_facts`). Its use:
`node.go`'s `run` keeps a `Ready` it computed earlier armed when `HasReady` is `false`,
and may send it; by the lower bounds that `Ready` held nothing but committed entries still
the next ones, and possibly a stale `SoftState`/`HardState` (which only reset what
`HasReady` compares against), and `ownRawNodeIdle_ready` turns the node back into
`ownRawNodeReady` for it, so that `acceptReady` takes it. -/

/-- See the section header. (2026-10-16, stage R5: `ownRawNode`'s conjuncts as they are now:
`Hhard`, the queue `pendList`.) (D22 S-d3a, 2026-10-21: `ownRawNode`'s, a snapshot pending in
progress allowed.) -/
def ownRawNodeIdle (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) : IProp GF :=
  iprop(∃ (s : NState) (cf : CfgM) (fp : List EntryM) (ds : DecMap) (rnv : RawNode) (sv : SoftState)
      (hprev : HardStateM) (steps : List Loc) (gc : CCState),
  "Hrn" ∷ rawNodeOwn rn rnv ∗
  "Hphys" ∷ ownRaftPhysCV cf cf.voters rnv.raft' id s ∗
  "Hghost" ∷ ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) cf id s ∗
  "#Hsdrf" ∷ sdrOk rnv.raft' rs.mode ∗
  "%Hwf" ∷ ⌜NStateWf s⌝ ∗
  "%Hin" ∷ ⌜rs.mode = .static → id ∈ γ.reCfg⌝ ∗
  "%Hasync" ∷ ⌜rnv.asyncStorageWrites' = false⌝ ∗
  "#Hsoft" ∷ rnv.prevSoftSt' ↦□ sv ∗
  "#Hhard" ∷ prevHS γ rnv.prevHardSt' hprev rs.phs ∗
  "Hsteps" ∷ rnv.stepsOnAdvance' ↦* steps ∗
  "Hsteps_cap" ∷ ownSliceCap Loc rnv.stepsOnAdvance' (DFrac.own 1) ∗
  "Hpend" ∷ lentPend rs.slent (pendList γ id rs.bw steps rs.steps) ∗
  "#Hdeliv" ∷ isCommitted γ rs.delivered ∗
  "#Hstrecs" ∷ ackInv γ rs s ∗
  "#Hloanc" ∷ loanCom γ rs.slent ∗
  "%Hdlen" ∷ ⌜rs.delivered.length = (uint.Z s.logst.applying).toNat⌝ ∗
  "%Hunp" ∷ ⌜rs.unpersisted = s.logst.unpersisted⌝ ∗
  "%Hsnap" ∷ ⌜rs.psnap = false ∧ rs.slent = none → s.logst.snap = none⌝ ∗
  "%Hstok" ∷ ⌜StepsOk s rs.steps⌝ ∗
  "%Htrm" ∷ ⌜rs.term = s.term⌝ ∗
  "%Hstor" ∷ ⌜rs.storage = s.logst.storage ∧ rs.sn = s.logst.sn⌝ ∗
  "%Hpvoff" ∷ ⌜RNPv rs fp s⌝ ∗
  "%Hrs_out" ∷ ⌜rs.outlb = s.gh.outlb⌝ ∗
  "%Hrs_unst" ∷ ⌜rs.unst = s.gh.unst⌝ ∗
  "%Hrs_clb" ∷ ⌜uint.Z rs.clb ≤ uint.Z s.logst.committed⌝ ∗
  "%Hrnfl" ∷ ⌜RNFl rs s⌝ ∗
  "%Hloan" ∷ ⌜LoanOk rs s⌝ ∗
  -- nothing new: no queued message, no unstable entry still to be handed out, no
  -- `ReadState` (2026-10-13), no snapshot to hand out (D22 S-d3a)
  "%Hidle" ∷ ⌜s.gh.outlb = 0 ∧ nextUnstable s.logst = [] ∧ s.rd.states = [] ∧
    (s.logst.snap = none ∨ s.logst.sip = true)⌝ ∗
  -- (2026-10-26, D22 J2, R-loc) as `ownRawNode`'s
  "#Hsloc" ∷ snapLocOk γ id s.logst.snap ∗
  "#Hhist" ∷ restoredSnapHistory γ id s.logst.ksn ∗
  "Hledger" ∷ restoreLedger γ id rs.sn s ∗
  -- (2026-10-28, stage U4a) as `ownRawNode`'s
  "%Hsdt" ∷ ⌜SdtTie rs s⌝ ∗
  -- (2026-11-01, durability stage I fix G2) as `ownRawNode`'s
  "%Hrole" ∷ ⌜rs.role = sv.RaftState'⌝ ∗
  "#Hdur" ∷ durTie γ id rs s ∗
  -- (2026-11-30, #66 tier 2, T2 step 2b) as `ownRawNode`'s
  "Hdd" ∷ cview γ id CrashNames.d (1 : Qp).half rs.dur ∗
  -- (2026-11-01, durability stage II (m)) as `ownRawNode`'s, and nothing new in the hard state:
  -- empty, or `prevHardSt`'s (`HasReady`'s test)
  "%Hphs" ∷ ⌜PhsOk rs s⌝ ∗
  "%Hhsi" ∷ ⌜hsOf s = hsZero ∨ hsOf s = rs.phs⌝ ∗
  -- (2026-11-09, Q8 stage 0) as `ownRawNode`'s: the trace mode the cluster's
  "%Hgtr" ∷ ⌜s.gh.tr = γ.reTrace⌝ ∗
  -- (2026-11-09, Q8 stage 1 slice 5) no message recorded as just queued (`NGhost.lq`: `send`
  -- pops what it pushes), which the queue-draining closures need (`ownRaftPhysC_view`'s `LqOk`)
  "%Hglq" ∷ ⌜s.gh.lq = []⌝ ∗
  -- (2026-12-04, raft boot-pending route (A)) as `ownRawNode`'s: the configuration tie
  "%Hcftie" ∷ ⌜RNTie γ rs gc cf s⌝ ∗
  -- (2026-11-11, Q8 stage 1 slice 25n) as `ownRawNode`'s: the trace capability
  "Hrntr" ∷ rnTrace γ rnv.raft' id cf rs.delivered s)

theorem ownRawNodeIdle_intro (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (s : NState) (c : CfgM) (fp : List EntryM) {ds : DecMap} (rnv : RawNode) (sv : SoftState)
    (hprev : HardStateM) (steps : List Loc) {gc : CCState}
    (Hwf : NStateWf s) (Hin : rs.mode = .static → id ∈ γ.reCfg)
    (Hasync : rnv.asyncStorageWrites' = false)
    (Hdlen : rs.delivered.length = (uint.Z s.logst.applying).toNat)
    (Hunp : rs.unpersisted = s.logst.unpersisted)
    (Hsnap : rs.psnap = false ∧ rs.slent = none → s.logst.snap = none)
    (Hstok : StepsOk s rs.steps)
    (Htrm : rs.term = s.term) (Hstor : rs.storage = s.logst.storage ∧ rs.sn = s.logst.sn)
    (Hpvoff : RNPv rs fp s) (Hrs_out : rs.outlb = s.gh.outlb)
    (Hrs_unst : rs.unst = s.gh.unst) (Hrs_clb : uint.Z rs.clb ≤ uint.Z s.logst.committed)
    (Hrnfl : RNFl rs s) (Hloan : LoanOk rs s) (Hsdt : SdtTie rs s)
    (Hidle : s.gh.outlb = 0 ∧ nextUnstable s.logst = [] ∧ s.rd.states = [] ∧
      (s.logst.snap = none ∨ s.logst.sip = true))
    (Hrole : rs.role = sv.RaftState') (Hphs : PhsOk rs s)
    (Hhsi : hsOf s = hsZero ∨ hsOf s = rs.phs)
    (Hgtr : s.gh.tr = γ.reTrace := by tr_keep) (Hglq : s.gh.lq = [] := by tr_keep)
    (Hcftie : RNTie γ rs gc c s := by cftie_tac) :
    ⊢ rawNodeOwn rn rnv -∗ ownRaftPhysCV c c.voters rnv.raft' id s -∗
      ownStepGhost (GF := GF) γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) c id s -∗
      sdrOk rnv.raft' rs.mode -∗
      rnv.prevSoftSt' ↦□ sv -∗ prevHS γ rnv.prevHardSt' hprev rs.phs -∗ rnv.stepsOnAdvance' ↦* steps -∗
      ownSliceCap Loc rnv.stepsOnAdvance' (DFrac.own 1) -∗
      lentPend rs.slent (pendList γ id rs.bw steps rs.steps) -∗
      isCommitted γ rs.delivered -∗
      ackInv γ rs s -∗
      loanCom γ rs.slent -∗
      snapLocOk γ id s.logst.snap -∗
      restoredSnapHistory γ id s.logst.ksn -∗
      restoreLedger γ id rs.sn s -∗
      durTie γ id rs s -∗
      rnTrace γ rnv.raft' id c rs.delivered s -∗
      cview γ id CrashNames.d (1 : Qp).half rs.dur -∗
      ownRawNodeIdle γ rn id rs := by
  iintro Hrn Hphys Hghost #Hsdrf #Hsoft #Hhard Hsteps Hcap Hpend #Hdeliv #Hstrecs #Hloanc #Hsloc #Hhist Hledger #Hdur Hrntr Hdd
  unfold ownRawNodeIdle
  iexists s, c, fp, ds, rnv, sv, hprev, steps, gc
  simp only [named]
  iframe Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hcap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist Hledger Hdur Hrntr Hdd
  ipureintro
  exact ⟨Hwf, Hin, Hasync, Hdlen, Hunp, Hsnap, Hstok, Htrm, Hstor, Hpvoff, Hrs_out,
    Hrs_unst, Hrs_clb, Hrnfl, Hloan, Hidle, Hsdt, Hrole, Hphs, Hhsi, Hgtr, Hglq, Hcftie⟩

theorem ownRawNodeIdle_ownRawNode (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) :
    ⊢ ownRawNodeIdle (GF := GF) γ rn id rs -∗ ownRawNode γ rn id rs := by
  iintro H
  iNamed H
  iapply ownRawNode_intro_tr γ rn id rs s cf fp rnv sv hprev steps Hwf Hin Hasync Hdlen Hunp
    Hsnap Hstok Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan
    Hsdt Hrole Hphs $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist Hledger Hdur Hrntr Hdd

/-- What the client sees of an idle node: the lower bounds at their least, and the commit
index at most the committed log handed out (`applying`). (D22 S-d3a) With no loan: no snapshot
pending (`ownRawNodeIdle_nosnap`). -/
theorem ownRawNodeIdle_facts (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState)
    (Hsl : rs.slent = none) :
    ⊢ ownRawNodeIdle (GF := GF) γ rn id rs -∗
      ⌜rs.outlb = 0 ∧ rs.unst = false⌝ ∗ ownRawNodeIdle γ rn id rs := by
  iintro H
  iNamed H
  icases ownRaftPhysC_gh cf rnv.raft' id s $$ Hphys with ⟨%Hgh, Hphys⟩
  have Hsn : s.logst.snap = none := by
    rcases Hidle.2.2.2 with h | h
    · exact h
    · exact absurd (Hloan.2.1 Hsl).1 (Hgh.1.2.1.2.2.1 (.inl h))
  isplitr
  · ipureintro
    refine ⟨Hrs_out.trans Hidle.1, ?_⟩
    rw [Hrs_unst]
    cases Hu : s.gh.unst
    · rfl
    · rcases Hgh.1.1 Hu with H | H
      · exact absurd Hidle.2.1 H
      · exact absurd Hsn H
  iapply ownRawNodeIdle_intro γ rn id rs s cf fp rnv sv hprev steps Hwf Hin Hasync Hdlen Hunp
    Hsnap Hstok Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan Hsdt Hidle
    Hrole Hphs Hhsi $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist Hledger Hdur Hrntr Hdd

/-- Accepting, after all, a `Ready` computed earlier and abandoned (see the section
header): an idle node (no `Ready` outstanding: `rs.steps = []`, `rs.unpersisted = []`) is
`ownRawNodeReady` for a `Ready` `rd` that hands out no messages and no entries, whose
committed entries `ce` extend the committed log handed out and are the next ones up to
the commit index's lower bound (`ownRawNodeReady_abandon`'s third fact), and whose soft
state and snapshot are as `readyWithoutAccept` leaves them; its read states `sts` may be
any (2026-10-13): the idle node has none, which is all `acceptReady` needs. (2026-10-16,
stage R5: and its hard state any `hsOpt`, its entries `[]` read-only; the queues' messages,
none handed out, stay in the predicate: `r.msgs`' with half of `msgsAfterAppend`'s to others
inside `Hundo`.) -/
theorem ownRawNodeIdle_ready (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (rd : Ready)
    (ce : List EntryM) (sts : List ReadStateM) (hrd : HardStateM)
    (Hsteps0 : rs.steps = []) (Hunp0 : rs.unpersisted = [])
    (Hrdz0 : rd.Snapshot' = null)
    (Hce_ok : ∀ e, ce.getLast? = some e → uint.Z e.Index' ≤ uint.Z rs.clb ∧
      uint.Z e.Index' = (rs.delivered.length : Int) + (ce.length : Int))
    -- (2026-11-01, durability stage II (m)) the hard state after it is the node's lower bound
    -- (`ownRawNodeReady_abandon_keep` raised it to the node's hard state then), above `prevHardSt`'s
    (Hhlb : phsNext rs.phs hrd = rs.hlb) (Hphl : HsLe rs.phs rs.hlb) :
    ⊢ readySelf γ id rd.SoftState' -∗
      (⌜rd.SoftState' = null⌝ ∨ ∃ v : SoftState, rd.SoftState' ↦□ v) -∗
      hsOptC rd.HardState' hrd -∗
      -- (D22l) its witness (as `readyWithoutAccept` computed it)
      phsWit γ hrd -∗
      entsRO rd.CommittedEntries' ce -∗
      ownSliceCap Loc rd.CommittedEntries' (DFrac.own 1) -∗
      entsRO rd.Entries' [] -∗
      isCommitted γ (rs.delivered ++ ce) -∗ readStatesPts rd.ReadStates' sts -∗
      ownRawNodeIdle (GF := GF) γ rn id rs -∗ ownRawNodeReady γ rn id rs rd ce [] [] false := by
  iintro #Hrdself #Hrdsoft #Hrdh #Hrdw #Hce Hce_cap #Hents #Hcommitted #Hrsts H
  iNamed H
  icases ownRaftPhysC_persistCut cf rnv.raft' id s $$ Hphys with ⟨%Hpst, Hphys⟩
  have Hsl : rs.slent = none := Hloan.none_of_nil Hsteps0
  ihave Hpend := lentPend_none_elim Hsl _ $$ Hpend
  ihave %Hlen := BigSepL2.bigSepL2_length $$ Hpend
  have Hsteps_nil : steps = [] := by
    rw [Hsteps0] at Hlen; exact List.eq_nil_of_length_eq_zero Hlen
  subst Hsteps_nil
  icases ownRaftPhysC_gh cf rnv.raft' id s $$ Hphys with ⟨%Hgh, Hphys⟩
  have Hsn : s.logst.snap = none := by
    rcases Hidle.2.2.2 with h | h
    · exact h
    · exact absurd (Hloan.2.1 Hsl).1 (Hgh.1.2.1.2.2.1 (.inl h))
  icases ownRaftPhysC_nsOut γ _ cf rnv.raft' id s $$ Hphys Hghost with ⟨%Hnsout, Hphys, Hghost⟩
  icases ownStepGhost_nsLink γ _ cf id s $$ Hghost with ⟨%Hnl, Hghost⟩
  icases ownRaftPhysC_traceLoggerS γ cf rnv.raft' id s $$ Hphys Hrntr with ⟨%tl, #Htl, %Htlok, Hphys, Hrntr⟩
  ihave #Hf_traceLogger : iprop(∃ tl, rnv.raft'.[raft, go!"traceLogger"] ↦□ tl ∗ ⌜TraceLoggerOkS s.gh.tr tl⌝)
    $$ []
  · iexists tl; iframe Htl; ipureintro; exact Htlok
  icases ownRaftPhysC_view cf rnv.raft' id s $$ Hphys with
    ⟨%rss, %sl1, %sl2, %ms1, %ms2, Hv⟩
  iNamed Hv
  ihave #Hout : iprop([∗list] x ∈ ([] : List Msg), □ (durFrags γ id rs.bw -∗ isMessage γ x)) $$ []
  · iapply BigSepL.bigSepL_nil.2; iempintro
  -- (2026-11-01, durability stage II (k), fix C) no message handed out
  ihave #Hmsgl : iprop(□ (([∗list] x ∈ s.outbox, ⌜x.dst ≠ id⌝ -∗ isMessage γ x) -∗
      [∗list] q ∈ ([] : List QMsg), isRaftMsg γ id q.st)) $$ []
  · iintro !> -; iapply BigSepL.bigSepL_nil.2; iempintro
  ihave #Hsrcs : readyMsgOrigins γ id rs.sn [] $$ []
  · unfold readyMsgOrigins; iexists ([] : List SnapTrip); isplitr
    · iapply restoredSnapHistory_nil
    · iapply qSrcs_nil
  ihave #Hmsnap : iprop(□ (([∗list] x ∈ s.outbox, ⌜x.ty = .snap⌝ -∗ snapDstOk γ x.dst) -∗
      [∗list] q ∈ ([] : List QMsg), snapToOk γ id q.st)) $$ []
  · iintro !> -; iapply BigSepL.bigSepL_nil.2; iempintro
  ihave #Hrdlead : iprop(∃ ss : Option (w64 × StateType), softStateIs rd.SoftState' ss ∗
      ⌜(rd.SoftState' = null → ss = none) ∧
        (roleAfter rs.role ss = StateLeader → ([] : List QMsg) = [] ∨ s.role = .leader)⌝) $$ []
  · icases Hrdsoft with (%Hn | ⟨%v, #Hv⟩)
    · iexists none; unfold softStateIs; ipureintro; exact ⟨Hn, fun _ => rfl, fun _ => by simp⟩
    · ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hv
      iexists some (v.Lead', v.RaftState')
      unfold softStateIs
      icases typedPointsto_split _ _ _ $$ Hv with Hv'
      simp only [TypedPointsto.typedPointstoDef]
      iNamed Hv'
      iframe Lead RaftState
      ipureintro; exact ⟨Hnn, fun h => absurd h Hnn, fun _ => by simp⟩
  ihave #Hrdrs : iprop(∃ sts : List ReadStateM, readStatesPts rd.ReadStates' sts ∗
      ⌜sts = [] → s.rd.states = []⌝) $$ []
  · iexists sts
    iframe Hrsts
    ipureintro; intro _; exact Hidle.2.2.1
  icases outboxRel_split _ _ _ $$ Houtbox with ⟨%Hob, Hown1, Hown2⟩
  icases (qOwns_self_split id ms2).1 $$ Hown2 with ⟨Hself, Hoth⟩
  icases (qOwns_other_halves id ms2).2 $$ Hoth with ⟨Hhalf, Hother⟩
  ihave #Hrdhard : iprop(∃ hrd : HardStateM, hsOptC rd.HardState' hrd ∗ phsWit γ hrd ∗
      ⌜phsNext rs.phs hrd = HardStateM.mk s.term s.vote s.logst.committed⌝) $$ []
  · iexists hrd; iframe Hrdh Hrdw
    ipureintro
    -- (2026-11-01, durability stage II (m)) a stale `Ready`'s hard state is the idle node's: the
    -- lower bound is below the node's hard state, which is empty or `prevHardSt`'s (`HasReady`), and
    -- `prevHardSt`'s is below the lower bound
    show phsNext rs.phs hrd = hsOf s
    rw [Hhlb]
    rcases Hhsi with h | h
    · have H1 := Hphs.2.1; rw [h] at H1 ⊢; exact HsLe.eq_zero H1
    · have H1 := Hphs.2.1; rw [h] at H1 ⊢; exact HsLe.antisymm H1 Hphl
  ihave Hrdz : rdSnapRel γ rs rd ce none s $$ []
  · unfold rdSnapRel; ipureintro; exact ⟨Hrdz0, Hsn⟩
  iunfold ownRawNodeReady
  iexists s, cf, fp, ds, rnv, sv, hprev
  simp only [named, Bool.false_eq_true, ↓reduceIte]
  iframe Hrn Hghost Hsdrf Hout Hsoft Hhard Hsteps Hsteps_cap Hcommitted Hstrecs Hrdself Hrdsoft Hrdrs
    Hce Hce_cap Hents Hrdhard Hrdz Hsloc Hhist Hledger Hdur Hmsgl Hsrcs Hmsnap Hrdlead Hrntr Hdd
  isplitl
  · iunfold ownRaftPhysReady
    iexists rss, sl1, sl2, ms1, ms2
    simp only [named, Bool.false_eq_true, ↓reduceIte]
    iframe Hf_id Hf_traceLogger Hf_Term Hf_Vote Hf_readStates HreadStates HreadStates_cap Hf_raftLog Hf_state
      Hf_lead Hf_msgs Hf_msgsAA HmsgsAA HmsgsAA_cap Hself Hother
    isplitr
    · ipureintro; exact Hob
    isplitr
    · ipureintro; exact HmsgsAA_ok
    isplitr
    · ipureintro; exact Hout_term
    isplitr
    · ipureintro; exact Hgh_out
    isplitr
    · ipureintro; exact Hgh_unst
    isplitr
    · ipureintro; exact Hxf
    isplitr
    · iexact Hscert
    isplitr
    · ipureintro; exact MsSub.nil id ms1 ms2
    isplitl [Hmsgs Hmsgs_cap Hown1 Hhalf]
    · iintro - - -
      iframe Hmsgs Hmsgs_cap Hown1 Hhalf
    isplitl [Hlog]
    · iExactEq Hlog; rfl
    iintro %sl1' %sl2' %ms1' %ms2' %o %ls' %g %rs' %rd' HfTerm HfVote Hfrs Hrs' Hrsc %Hrd'
      Hflog Hfst Hfld Hfm Hm Hmc Hfma Hma Hmac Hob' %H1 %H2 %H3 %H4 %H5 %H6 %H6b %H7 #Hsc' %H8 %H9 Hl
    iapply Hclose $$ %sl1' %sl2' %ms1' %ms2' %o %ls' %g %rs' %rd' HfTerm HfVote Hfrs Hrs' Hrsc
      %Hrd' Hflog Hfst Hfld Hfm Hm Hmc Hfma Hma Hmac Hob' %H1 %H2 %H3 %H4 %H5 %H6 %H6b %H7 Hsc' %H8 %H9 Hl
  ipureintro
  refine ⟨Hwf, Hin, Hasync, Hdlen, Hunp0 ▸ Hunp.symm, Hsnap, ⟨Hloan, Hsl⟩, Htrm, Hstor, Hpvoff,
    Hrs_out, Hrs_unst, Hrs_clb,
    ⟨Hrnfl.1, Int.not_lt.1 fun h => by
      obtain ⟨_, _, Hm, -⟩ := Hrnfl.2 h; rw [Hsteps0] at Hm; simp at Hm⟩,
    fun e He => ?_, fun h => absurd rfl h, Hidle.2.1.symm, Nat.zero_le _, List.nil_subperm, Hnsout, Hnl.2.2, Hsdt,
    Hrole, Hpst, Hphs, Hgtr, Hglq, Hcftie⟩
  obtain ⟨H1, H2⟩ := Hce_ok e He
  have Hne : ce ≠ [] := by intro h; subst h; simp at He
  have : 0 < ce.length := List.length_pos_iff.2 Hne
  have := uint_Z_nonneg s.logst.applying
  refine ⟨by omega, by omega, by omega⟩

/-- The `ReadState`s of the protocol state, each `readStateRaw` (2026-10-13): persistent,
copied out of `rdOwn`. -/
theorem ownRaftGhost_readStates (γ : RaftNames) (id : w64) (ps : PState) {md : Bool} :
    ⊢ ownRaftGhost (GF := GF) γ id ps md -∗ [∗list] st ∈ ps.rd.states, readStateRaw γ st := by
  unfold ownRaftGhost
  iintro ⟨%γv, %voted, %kl, H⟩
  iNamed H
  iunfold rdOwn at Hrd
  icases Hrd with ⟨%γl, %rqm, -, -, -, -, -, #Hst0, -⟩
  iexact Hst0

/-- The physical `ReadState`s are the protocol state's. -/
theorem toPState_rd_states (s : NState) : (toPState s).rd.states = s.rd.states := by
  by_cases h : s.role = .leader <;> simp [toPState, h, rdNL]


/-- (2026-11-30, S0's RawNode staging) **A `Ready`'s batch at a crash, to a point that writes its term
and vote** (`readyEnterAtI_crashTV`'s core, from the batch as `RawNode.Ready` cuts it, `pendBatch`), for now of a
`Ready` (2026-11-30, #66 tier 2: term changes included):
after the crash of the generation, the arm's token moves the durable half from `S` (the state the
batch is cut from) to the point (`raft_crash_cutQTV`, its vote pending), the vacancy comes back
(`raft_crash`) and enters the pending vote (`raft_vacant_mint`). -/
theorem rawReady_crashTV (E : CoPset) (γ : RaftNames) (id : w64) (x : CrashNames) (q : Qp) (g : Nat)
    (S : RaftState) (h' : HardStateM) (L : Option SnapLoan) (es : List EntryM) (W : DurMaps)
    (snap : Option SnapshotM) (k : Nat) (T : w64) :
    ↑(raftN γ) ⊆ E → DurTVLe S h'.Term' h'.Vote' →
    (snap = L.map (·.snap) ∨ (snap = none ∧ k = 0)) → (k = 0 ∨ k < es.length) →
    ⊢ dropRdy (GF := GF) γ id S T (L.map (·.snap)) es -∗
      crashed -∗ raftCrashTok γ id x -∗ ownDurGhost γ id S -∗ genView γ id x q g -∗
      pendBatch γ id g (readyDurable S h' L es) W ={E}=∗
      ownDurGhost γ id (S.cutAtTV h'.Term' h'.Vote' snap es k) ∗ raftIdSlot γ id := by
  intro HE Htv Hsn Hk
  iintro #Hdr #Hc Htok Hdur Hgv Hpb
  unfold dropRdy
  icases Hdr with ⟨%Hbnd, #Hdh⟩
  unfold pendBatch
  icases Hpb with ⟨%n, Hpa, #Hhd, -⟩
  icases (pendBatchAt_E γ id g n (readyDurable S h' L es) W).1 $$ Hpa with ⟨%E0, Hpa⟩
  imod raft_crash_cutQTVB E γ id S S x q g n (readyDurable S h' L es) W E0 h'.Commit' T
      (L.map (·.snap)) es k h'.Term' h'.Vote' snap HE rfl Htv Hk Hbnd Hsn
    $$ Hc Htok Hdur Hgv Hpa Hhd [] Hdh with ⟨Htok, Hdur, -⟩
  · ileft; ipureintro; rfl
  imod raft_crash E γ id x HE $$ Hc Htok with Hslot
  imod raft_vacant_mint E γ id _ HE $$ Hslot Hdur with ⟨Hslot, Hdur⟩
  imodintro
  iframe Hdur Hslot

/-- (2026-11-30, S0's RawNode staging) **A `Ready`'s batch at a crash, to any of its write points**
(`RawNode.Ready.form`'s crash law; `ReadyCrashPt`): the whole batch (`raft_crash_enter`), a cut of
landing point A (`raft_crash_cutQB`, `raft_crash`: 2026-12-01, #66 T3, helper s, with no log check,
through the drop witness the `Ready` handed out, `dropRdy`), or a point that writes the `Ready`'s term
and vote (`rawReady_crashTV`). -/
theorem rawReady_crash (E : CoPset) (γ : RaftNames) (id : w64) (x : CrashNames) (q : Qp) (g : Nat)
    (S : RaftState) (h' : HardStateM) (L : Option SnapLoan) (es : List EntryM) (W : DurMaps)
    (D : RaftState) (T : w64) :
    ↑(raftN γ) ⊆ E → DurTVLe S h'.Term' h'.Vote' → ReadyCrashPt S h' L es D →
    ⊢ dropRdy (GF := GF) γ id S T (L.map (·.snap)) es -∗
      crashed -∗ raftCrashTok γ id x -∗ ownDurGhost γ id S -∗ genView γ id x q g -∗
      pendBatch γ id g (readyDurable S h' L es) W ={E}=∗ ownDurGhost γ id D ∗ raftIdSlot γ id := by
  intro HE Htv Hpt
  rcases Hpt with rfl | ⟨Ht, Hv, k, Hk, rfl⟩ | ⟨snap, k, Hsn, Hcut, rfl⟩
  · iintro - #Hc Htok Hdur Hgv Hpb
    iapply raft_crash_enter E γ id S x q g _ W HE $$ Hc Htok Hdur Hgv Hpb
  · iintro #Hdr #Hc Htok Hdur Hgv Hpb
    unfold dropRdy
    icases Hdr with ⟨%Hbnd, #Hdh⟩
    unfold pendBatch
    icases Hpb with ⟨%n, Hpa, #Hhd, -⟩
    icases (pendBatchAt_E γ id g n (readyDurable S h' L es) W).1 $$ Hpa with ⟨%E0, Hpa⟩
    imod raft_crash_cutQB E γ id S S x q g n (readyDurable S h' L es) W E0 h'.Commit' T
        (L.map (·.snap)) es k HE (by unfold readyDurable; rw [Ht, Hv]) Hk Hbnd
      $$ Hc Htok Hdur Hgv Hpa Hhd [] Hdh with ⟨Htok, Hdur, -⟩
    · ileft; ipureintro; rfl
    imod raft_crash E γ id x HE $$ Hc Htok with Hslot
    imodintro
    iframe Hdur Hslot
  · iintro #Hdr #Hc Htok Hdur Hgv Hpb
    iapply rawReady_crashTV E γ id x q g S h' L es W snap k T HE Htv Hsn Hcut
      $$ Hdr Hc Htok Hdur Hgv Hpb

end rawnodeReady

end EtcdGrove
end Perennial
