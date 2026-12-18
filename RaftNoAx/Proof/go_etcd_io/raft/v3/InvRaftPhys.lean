-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/InvRaftPhys.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of `election_proof/inv_raft_phys.v` (at 857d09190): physical ownership of the raft
struct.

**Raft v3.7 (retarget stage R4, `notes/decisions.md`, "`raft.go` over pointer messages: the
outbox owned, `Step` takes the message").** Ported from the old proof's file. What changed: the
two queues `r.msgs`/`r.msgsAfterAppend` are `[]*pb.Message` slices whose messages the queues own
(`QMsg`: a pointer and the state it holds; `msgQ`, `msgOwn l 1 st`), so `msgAbs` is pure (over
`MsgSt`) and `outboxRel` is no longer persistent (`outboxRel_snoc`/`_snocAA` append, the queue
accessors `ownRaftPhys(C)_msgs(AA)` take the appended pointer with its `msgOwn`); `AAMsgOk` is on
the message's state, `OutTermOk` on its scalars (`MessageM`); `ownCSIds`/`ownCSL_ids` and
`send_no_snap` are gone (the conf state is a `csPts` pointer, R2; `send`'s `MsgSnap` clause is
pure); `nextUnstable_truncateAppend_ne` is `LemmasRaftlogW.lean`'s (R3); the hard and soft state
records (`HardSt`, `hsAbs`, `nodeHardstate`, `hardstateVal`, ...) moved here from the old
`InvRawnode.lean`, over `HardStateM`. Everything else (the struct, the abstraction relation, the
seal, every field lemma and accessor) is the old text.

## Physical ownership of the raft struct

`ownRaftPhys cfg r id s` is full ownership of the `raft` struct at `r` and of
everything hanging off it, in a state described by the physical abstract state
`s : NState` (`Defs.lean`).

**This is the only ownership predicate for the raft struct, and every Go-level spec is
stated on it.** If a function cannot be specified this way, the fix is to make `NState`
more precise and this predicate with it -- not to add a variant. See `NState` for the
three variants this replaced on 2026-09-22 and notes/decisions.md, "Three layers", for
why.

There is no `γ`: this predicate says nothing about ghost state. The connection to the
protocol is `NStateRel` (`Defs.lean`), and `Step`'s spec is the only one that mentions
both.

Lean notes:
* Rocq's `Context (cfg : gset w64)` is an explicit section variable, so `ownRaftPhys`
  and every lemma about it take `cfg` as their first explicit argument (as in Rocq
  once the section is closed): `ownRaftPhys cfg r id s`. The reconfiguration section
  has no such variable and takes `cfg0 cfg` explicitly, as in Rocq.
* The seal (Rocq `seal`/`unseal`) is Perennial's Lean pattern
  (`Perennial/Golang/Defn/PostLang.lean`): the body `ownRaftPhysG` (private), an
  `@[irreducible] def ownRaftPhysCV` equal to it at the configuration's tracker, and a
  private unseal lemma, as Rocq's is `Local`. Rocq's `iNamed_phys` is the local macro
  `iNamed_physC` (`ownRaftPhysCV_open`, `iunfold`, `icases`, `iNamed`). Since 2026-10-24
  the static `ownRaftPhys cfg` is itself sealed as `ownRaftPhysC` at the simple
  configuration (`ownRaftPhys_toC`/`ownRaftPhys_ofC`), and its lemmas are the `C` ones'.
* The Rocq `Local Ltac`s: `resealC` is a local macro that takes the target state
  explicitly (Rocq reads it off the goal) and closes the pure premises of
  `ownRaftPhysCV_intro` with `assumption`/`rfl`; `load_proof`/`store_proof` are written
  out in each proof (`wp_apply wp_load_access`/`wp_store_access`, the Rocq local
  lemmas, then `resealC`); `split_field_proof` is a local macro taking the `icases`
  pattern that names the field `Hx` and the remaining fields `Hrest`.
* Field-access lemmas are named `raft.wp_load_<field>` / `raft.wp_store_<field>` (Rocq
  `wp_raft_load_<field>` / `wp_raft_store_<field>`), and the accessors
  `ownRaftPhys_<x>` (Rocq `own_raft_phys_<x>`). They are stated at exactly the
  expressions `wp_auto` leaves in front of a raft field access in Perennial's Lean
  port: `App (Val (GoInstruction (GoLoad t))) (Val #(r.[raft, go!"f"]))` and
  `App (Val (GoInstruction (GoStore t))) (Val (PairV #(r.[raft, go!"f"]) #v))` (Rocq
  `![t] #(r.[raft.raft.t, "f"])` and `GoStore t (#(r.[raft.raft.t, "f"]), #v)%V`).
  Go types are the Lean descriptors: `raft.StateType` is `StateType.ty`,
  `go.PointerType raft.raftLog` is `go.GoType.PointerType raftLog.ty`, etc.
* `msg_abs`, `abs_list`, `outbox_rel`, `send_no_snap` are `msgAbs`, `absList`,
  `outboxRel`, `send_no_snap`; Rocq `omap (λ a, a) as_` is `as_.filterMap id`.
  `state_w64`, `send_msgs`, `own_tracker`, `own_raftLog`, `own_Progress`, `is_Logger`,
  `own_ReadOnly`, `own_raft_misc` are `stateW64`, `sendMsgs`, `ownTrackerC`,
  `ownRaftLog`, `ownProgress`, `isLogger`, `ownReadOnly`, `ownRaftMisc`; `trk.mk v p q`
  is `⟨v, p, q⟩ : Trk`.
* Rocq's local `wp_load_access`/`wp_store_access` are kept (private), stated as
  Hoare triples so that `wp_apply` uses them; the field `AccessStrict` instances are
  the generated ones. `split_field_proof` unseals only the struct points-to, with
  `typedPointsto_unseal_eq`.
* `ownRaftPhysCV_reconfig`'s and `ownRaftPhysC_retrack`'s new states are written
  `{ s with progress := prs', prvals := pvs' }` etc., Rocq's chains of setters (the
  same value).
* The Rocq `wp_raft_log` tactic is the macro `wp_raft_log` at the end of this file
  (checked on a copy of `becomeCandidate`'s `Infof` call; not used anywhere yet).
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.ApiVocab
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvRaftlog
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvTracker
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvTrackerC
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvLogger
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvMisc
public import RaftNoAx.Proof.go_etcd_io.raft.v3.LemmasRaftlogW
public import RaftNoAx.Proof.go_etcd_io.raft.v3.MsgOut
public import RaftNoAx.Proof.go_etcd_io.raft.v3.MsgOwnZ

@[expose] public section

-- Build speed: the unused-variables linter cost 0.5s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
variable {sz : Bool}

/-! ## The abstract outbox of the two queues

`msgAbs m a`: the queued physical message `m` contributes `a` to the abstract outbox --
`none` for a type the model does not describe (`mtypeOf = none`: `MsgHup`,
`MsgCheckQuorum`, ...), else `absMsg ty m ents` where `ents` is what `m.Entries` points
to, held read-only. The points-to is what makes the abstraction a function of the heap
rather than of `m` alone: `m.Entries` is a slice (notes/raft-replication-model.md,
"Abstract messages").

A `MsgSnap` is abstracted by `absSnap m sv voters` instead (since 2026-10-02), the
snapshot's metadata and voters -- **read through the heap** (since 2026-10-03), like
`App`'s entries: `sv` is what `m.Snapshot` points to and `voters` what `sv`'s
`ConfState.Voters` slice holds, both read-only. `send` takes these points-tos for a
`MsgSnap` (its `Hsnap`); `maybeSendSnapshot` persists the local `snapshot` variable
whose address it queues (nobody writes it again) and has the voters from
`raftLog.snapshot` (`isStorageD`'s `HSnapshot`, or `ownSnap` for a pending snapshot).
The receiving side, `Step`'s `Hsnap`, holds the same points-tos.

`outboxRel o msgs msgsAA`: the abstract outbox `o` is, up to permutation, what the two
queues contribute. (Persistent until stage R4.)

**Raft v3.7 (stage R4, `notes/decisions.md`, "`raft.go` over pointer messages: the outbox
owned").** A queued message is a `*pb.Message` the queue owns (`msgOwn l 1 st`, `InvPb.lean`), so
`msgAbs` is pure, a relation of the message's state `st : MsgSt` (its scalars, entries, context
and snapshot, which `msgOwn` ties to the heap) to its contribution; the `MsgSnap` case takes the
snapshot the message holds (`st.snap = some sv`) and its conf state's lists. A queue is a list of
`QMsg`s (the pointer and the state it holds: the per-message facts `AAMsgOk`/`OutTermOk` are
stated on the states), whose pointers the slice holds (`msgs.map QMsg.loc`); `outboxRel` owns the
messages (`msgQ`), so it is **no longer persistent**. -/

-- (2026-10-26, raft's signature, stage 1) `QMsg` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (2026-10-26, raft's signature, stage 1) `msgAbs` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

/-- A queued message, owned, and its contribution (stage R4). (out_size C3) At a content raft
pins, of bounded size under the node's flag `sz` (`msgOwnZ`; until then `msgOwn` and its `snapUf`). -/
def msgQ (sz : Bool) (q : QMsg) (a : Option Msg) : IProp GF :=
  iprop(msgOwnZ sz q.loc (DFrac.own 1) q.st ∗ ⌜msgAbs q.st a⌝)

def absList (as_ : List (Option Msg)) : List Msg := as_.filterMap id

def outboxRel (sz : Bool) (o : List Msg) (msgs msgsAA : List QMsg) : IProp GF :=
  iprop(∃ (as1 as2 : List (Option Msg)),
    ⌜o ≡ₚ absList as1 ++ absList as2⌝ ∗
    ([∗list] _k ↦ q;a ∈ msgs;as1, msgQ sz q a) ∗
    ([∗list] _k ↦ q;a ∈ msgsAA;as2, msgQ sz q a))

theorem outboxRel_nil : ⊢ outboxRel (GF := GF) sz [] [] [] := by
  unfold outboxRel
  iexists [], []
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply (BigSepL2.bigSepL2_nil (Φ := fun _ q a => msgQ (GF := GF) sz q a)).2; iempintro
  · iapply (BigSepL2.bigSepL2_nil (Φ := fun _ q a => msgQ (GF := GF) sz q a)).2; iempintro

theorem outboxRel_perm (o o' : List Msg) (msgs msgsAA : List QMsg) (Hp : o' ≡ₚ o) :
    ⊢ outboxRel (GF := GF) sz o msgs msgsAA -∗ outboxRel sz o' msgs msgsAA := by
  unfold outboxRel
  iintro ⟨%as1, %as2, %Ho, H1, H2⟩
  iexists as1, as2
  iframe H1 H2
  ipureintro; exact Hp.trans Ho

/-- The contributions of a queue's messages, read out (2026-10-19, D21 M2r). -/
theorem msgQs_abs (l : List QMsg) (as_ : List (Option Msg)) :
    ([∗list] _k ↦ q;a ∈ l;as_, msgQ (GF := GF) sz q a) ⊢
      ⌜List.Forall₂ (fun q a => msgAbs q.st a) l as_⌝ ∗
        [∗list] _k ↦ q;a ∈ l;as_, msgQ (GF := GF) sz q a := by
  induction l generalizing as_ with
  | nil =>
    cases as_ with
    | nil => iintro H; iframe H; ipureintro; exact List.Forall₂.nil
    | cons a as' => iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl
  | cons q l ih =>
    cases as_ with
    | nil => iintro H; ihave %Hl := BigSepL2.bigSepL2_length $$ H; simp at Hl
    | cons a as' =>
      iintro H
      icases (BigSepL2.bigSepL2_cons (Φ := fun _ q a => msgQ (GF := GF) sz q a)).1 $$ H with ⟨Hq, H⟩
      icases (ih as') $$ H with ⟨%Hf, H⟩
      iunfold msgQ at Hq
      icases Hq with ⟨Hq, %Ha⟩
      isplitr
      · ipureintro; exact List.Forall₂.cons Ha Hf
      iapply (BigSepL2.bigSepL2_cons (Φ := fun _ q a => msgQ (GF := GF) sz q a)).2
      isplitl [Hq]
      · iunfold msgQ; iframe Hq; ipureintro; exact Ha
      iexact H

/-- With an empty abstract outbox every queued message is of a type the model does not describe
(2026-10-19, D21 M2r): one it describes would contribute. -/
theorem outboxRel_nil_types (msgs msgsAA : List QMsg) :
    outboxRel (GF := GF) sz [] msgs msgsAA ⊢
      ⌜∀ q ∈ msgs ++ msgsAA, mtypeOf q.st.msg.Type' = none⌝ ∗ outboxRel sz [] msgs msgsAA := by
  have key : ∀ (l : List QMsg) (as_ : List (Option Msg)),
      List.Forall₂ (fun q a => msgAbs q.st a) l as_ → absList as_ = [] →
      ∀ q ∈ l, mtypeOf q.st.msg.Type' = none := by
    intro l as_ hf
    induction hf with
    | nil => intro _ q hq; cases hq
    | @cons q' a' l' as' ha hf ih =>
      intro he q hq
      have ha0 : a' = none := by
        cases a' with
        | none => rfl
        | some x => simp [absList] at he
      have he' : absList as' = [] := by
        rw [ha0] at he; simpa [absList] using he
      rcases List.mem_cons.1 hq with rfl | hq
      · subst ha0
        rcases ha with ⟨h, -⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
        · exact h
        · cases h
        · cases h
      · exact ih he' q hq
  iintro H
  unfold outboxRel
  icases H with ⟨%as1, %as2, %Ho, H1, H2⟩
  icases msgQs_abs msgs as1 $$ H1 with ⟨%Hf1, H1⟩
  icases msgQs_abs msgsAA as2 $$ H2 with ⟨%Hf2, H2⟩
  have Hn := Ho.symm.eq_nil
  rw [List.append_eq_nil_iff] at Hn
  isplitr
  · ipureintro
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact key _ _ Hf1 Hn.1 q hq
    · exact key _ _ Hf2 Hn.2 q hq
  iexists as1, as2
  iframe H1 H2
  ipureintro; exact Ho

/-- A message appended to `msgs` joins the outbox (at the end, up to permutation). -/
theorem outboxRel_snoc (o : List Msg) (msgs msgsAA : List QMsg) (q : QMsg) (a : Option Msg) :
    ⊢ outboxRel (GF := GF) sz o msgs msgsAA -∗ msgQ sz q a -∗
      outboxRel sz (o ++ absList [a]) (msgs ++ [q]) msgsAA := by
  unfold outboxRel
  iintro ⟨%as1, %as2, %Ho, H1, H2⟩ Hq
  iexists as1 ++ [a], as2
  isplitr
  · ipureintro
    have : absList (as1 ++ [a]) = absList as1 ++ absList [a] := by
      simp [absList, List.filterMap_append]
    rw [this]
    exact ((Ho.append_right _).trans (by
      simp only [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm))
  iframe H2
  iapply (BigSepL2.bigSepL2_snoc (Φ := fun _ q a => msgQ (GF := GF) sz q a)).2
  iframe H1 Hq

/-- (2026-11-09, Q8 stage 1 slice 5) A queued message, lent out of its queue. (`lean` merge, stage
2: the queue holds the message at a content, `msgOwnZ` (out_size C3), so what is lent is half of it in
today's form, `msgOwnZ_read`; a hook only reads it.) -/
theorem msgQs_lend (l : List QMsg) (as_ : List (Option Msg)) (q : QMsg) (h : q ∈ l) :
    ([∗list] _k ↦ q;a ∈ l;as_, msgQ (GF := GF) sz q a) ⊢
      msgOwn q.loc dqh q.st ∗
        (msgOwn q.loc dqh q.st -∗ [∗list] _k ↦ q;a ∈ l;as_, msgQ (GF := GF) sz q a) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
  refine (and_intro BigSepL2.bigSepL2_length .rfl).trans (pure_elim_left fun hlen => ?_)
  have hil : i < as_.length := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨a, ha⟩ : ∃ a, as_[i]? = some a := ⟨as_[i], List.getElem?_eq_getElem hil⟩
  iintro H
  icases BigSepL2.bigSepL2_lookup_acc (Φ := fun _ q a => msgQ (GF := GF) sz q a) hi ha $$ H with ⟨Hq, Hback⟩
  iunfold msgQ at Hq
  icases Hq with ⟨Hm, %Ha⟩
  icases msgOwnZ_read sz q.loc q.st $$ Hm with ⟨Hm, Hmb⟩
  iframe Hm
  iintro Hm
  iapply Hback
  iunfold msgQ
  isplitl [Hm Hmb]
  · iapply Hmb $$ Hm
  ipureintro; exact Ha

/-- (2026-11-09, Q8 stage 1 slice 5) A message of either queue, lent out of the outbox. -/
theorem outboxRel_lend (o : List Msg) (msgs msgsAA : List QMsg) (q : QMsg) (h : q ∈ msgs ++ msgsAA) :
    outboxRel (GF := GF) sz o msgs msgsAA ⊢
      msgOwn q.loc dqh q.st ∗ (msgOwn q.loc dqh q.st -∗ outboxRel sz o msgs msgsAA) := by
  unfold outboxRel
  iintro ⟨%as1, %as2, %Ho, H1, H2⟩
  rcases List.mem_append.1 h with h | h
  · icases msgQs_lend msgs as1 q h $$ H1 with ⟨Hm, Hb⟩
    iframe Hm
    iintro Hm
    iexists as1, as2
    iframe H2
    isplitr
    · ipureintro; exact Ho
    iapply Hb $$ Hm
  · icases msgQs_lend msgsAA as2 q h $$ H2 with ⟨Hm, Hb⟩
    iframe Hm
    iintro Hm
    iexists as1, as2
    iframe H1
    isplitr
    · ipureintro; exact Ho
    iapply Hb $$ Hm

/-- A message appended to `msgsAA` joins the outbox (at the end, up to permutation). -/
theorem outboxRel_snocAA (o : List Msg) (msgs msgsAA : List QMsg) (q : QMsg) (a : Option Msg) :
    ⊢ outboxRel (GF := GF) sz o msgs msgsAA -∗ msgQ sz q a -∗
      outboxRel sz (o ++ absList [a]) msgs (msgsAA ++ [q]) := by
  unfold outboxRel
  iintro ⟨%as1, %as2, %Ho, H1, H2⟩ Hq
  iexists as1, as2 ++ [a]
  isplitr
  · ipureintro
    have : absList (as2 ++ [a]) = absList as2 ++ absList [a] := by
      simp [absList, List.filterMap_append]
    rw [this, ← List.append_assoc]
    exact Ho.append_right _
  iframe H1
  iapply (BigSepL2.bigSepL2_snoc (Φ := fun _ q a => msgQ (GF := GF) sz q a)).2
  iframe H2 Hq

/-- A message of `r.msgsAfterAppend` at a node `id` of term `t` (2026-10-10). `send`
queues only responses there (`MsgAppResp`, `MsgVoteResp`, `MsgPreVoteResp`), and
stamps them `From: id`. A self-addressed one is what `acceptReady` queues for
`RawNode.Advance` to step, so it carries what `Step`'s spec asks of it: a nonzero
`Term`, no `Entries` and no `Context` (`nil`), a `MsgAppResp` that does not reject; and
a term no later than the node's -- one later for a `MsgPreVoteResp`, which a
pre-campaign sends at the next term -- which bounds how far stepping it can move the
node's term. The term bound holds at every later term too (`AAMsgOk.mono`): the node's
term never moves back (`raft.wp_store_Term`). (Stage R4: on the message's state; "no
`Entries` and no `Context`" is `st.ents = []`, `st.ctx = []`.) -/
def AAMsgOk (id t : w64) (st : MsgSt) : Prop :=
  (st.msg.Type' = MsgAppResp ∨ st.msg.Type' = MsgVoteResp ∨ st.msg.Type' = MsgPreVoteResp) ∧
  st.msg.From' = id ∧
  (st.msg.To' = id →
    st.msg.Term' ≠ W64 0 ∧ st.ents = [] ∧ st.ctx = [] ∧
    (st.msg.Type' = MsgAppResp → st.msg.Reject' = false) ∧
    uint.Z st.msg.Term' ≤ uint.Z t + (if st.msg.Type' = MsgPreVoteResp then 1 else 0))

theorem AAMsgOk.mono {id t t' : w64} {st : MsgSt} (Ht : uint.Z t ≤ uint.Z t')
    (H : AAMsgOk id t st) : AAMsgOk id t' st := by
  obtain ⟨Hty, Hfr, Hself⟩ := H
  refine ⟨Hty, Hfr, fun Hto => ?_⟩
  obtain ⟨H1, H2, H3, H4, H5⟩ := Hself Hto
  exact ⟨H1, H2, H3, H4, by omega⟩

/-- (2026-11-01, durability stage II (m)) **The two queues' facts**: what `send` puts in
`msgsAfterAppend` (`AAMsgOk`), and that nothing in `msgs` is self-addressed (`send` panics on one,
"message should not be self-addressed": every type `send` routes to `msgs` is not a response). -/
def QOk (id t : w64) (msgs msgsAA : List QMsg) : Prop :=
  (∀ m ∈ msgsAA, AAMsgOk id t m.st) ∧
  -- (2026-11-12, trace-check step 4) and no append response there (`send` routes every response to
  -- `msgsAfterAppend`): with `AAMsgOk`, every queued `MsgAppResp` is from the node, which its
  -- `Ready`'s token records (`trFromOk`)
  (∀ m ∈ msgs, m.st.msg.To' ≠ id ∧ m.st.msg.Type' ≠ MsgAppResp)

theorem QOk.mono {id t t' : w64} {msgs msgsAA : List QMsg} (Ht : uint.Z t ≤ uint.Z t')
    (H : QOk id t msgs msgsAA) : QOk id t' msgs msgsAA :=
  ⟨fun m hm => (H.1 m hm).mono Ht, H.2⟩

/-- (2026-11-09, trace-check Q8 stage 1 slice 5) **The just-queued messages are queued**
(`NGhost.lq`): each recorded pointer, with the state it holds, is one of the two queues' messages,
which `outboxRel` owns (`msgQ`): so raft's state can lend it out (`ownRaftPhysC_lq_lend`), for `send`'s
trace hook to read it after it is queued. Membership, not "the last": it survives later appends,
and lending needs no more. -/
def LqOk (lq : List (Loc × MsgSt)) (msgs msgsAA : List QMsg) : Prop :=
  ∀ q ∈ lq, (⟨q.1, q.2⟩ : QMsg) ∈ msgs ++ msgsAA

theorem LqOk.nil (msgs msgsAA : List QMsg) : LqOk [] msgs msgsAA := fun _ h => by cases h

theorem LqOk.tail {lq : List (Loc × MsgSt)} {msgs msgsAA : List QMsg} (H : LqOk lq msgs msgsAA) :
    LqOk lq.tail msgs msgsAA := fun q hq => H q (List.mem_of_mem_tail hq)

theorem LqOk.snoc {lq : List (Loc × MsgSt)} {msgs msgsAA : List QMsg} (H : LqOk lq msgs msgsAA)
    (q : QMsg) : LqOk ((q.loc, q.st) :: lq) (msgs ++ [q]) msgsAA := by
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | hx
  · simp
  · rcases List.mem_append.1 (H x hx) with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h

theorem LqOk.snocAA {lq : List (Loc × MsgSt)} {msgs msgsAA : List QMsg} (H : LqOk lq msgs msgsAA)
    (q : QMsg) : LqOk ((q.loc, q.st) :: lq) msgs (msgsAA ++ [q]) := by
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | hx
  · simp
  · rcases List.mem_append.1 (H x hx) with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_left _ h)

/-- A queued message's term (2026-10-10; 2026-10-17 the ceiling `tc`): at most the node's or the
term ceiling `tc` (`NGhost.tc`; until 2026-10-17, with pre-vote off, at most the node's). `send`
stamps the node's term into every message but a forwarded proposal (`Term = 0`) and a
vote message, whose term the caller sets (`SendOk`): a vote request or response of the
node's term, or (with pre-vote on) a pre-vote at the next term or a pre-vote response
granting a candidate's. A receiver thus knows a message from the outbox is from a term
no later than its sender's (`RawNode.readyWithoutAccept`'s `Hmsgs_term`). The bound holds
at every later term too (`OutTermOk.mono`). (2026-10-10 to 2026-10-17, with pre-vote off no
queued message was a pre-vote response, so `RawNode.Advance` kept the node's term; since then it
keeps it within the ceiling, which `node.go`'s budget covers.) (Stage R4: on the message's
scalars.) -/
def OutTermOk (t tc : w64) (m : MessageM) : Prop :=
  uint.Z m.Term' ≤ uint.Z t ∨
    (uint.Z m.Term' ≤ uint.Z tc ∧ m.Type' ≠ MsgAppResp ∧ m.Type' ≠ MsgHeartbeatResp)

theorem OutTermOk.mono {t t' tc : w64} {m : MessageM}
    (Ht : uint.Z t ≤ uint.Z t') (H : OutTermOk t tc m) : OutTermOk t' tc m :=
  H.elim (fun h => .inl (Int.le_trans h Ht)) .inr

-- (2026-10-26, raft's signature, stage 1) `sentTypes` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (2026-10-26, raft's signature, stage 1) `AppShape` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (2026-10-26, raft's signature, stage 1) `SentMsgOk` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (2026-10-26, raft's signature, stage 1) `SentMsgOk.of_msg` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

-- (2026-10-26, raft's signature, stage 1) `AppFrom` moved to `Proof.go_etcd_io.raft.v3.ApiVocab`.

/-- (2026-11-24, the lifetime law: `notes/etcd-dist-d6.md`, T4 round 5) **The attachment's term
floor** (`StorNames.t0`, the stored term `newRaft` loaded): the node's term is at least it, a leader's
or candidate's past it (a candidate's term is one past a term at least the floor; a leader was a
candidate at its term), and so is every queued `MsgSnap`'s (only a leader sends one, at its term). -/
def LifeOk (s : NState) (l : List QMsg) : Prop :=
  uint.Z s.gh.sn.t0 ≤ uint.Z s.term ∧
  ((s.role = .leader ∨ s.role = .candidate) → uint.Z s.gh.sn.t0 < uint.Z s.term) ∧
  (∀ m ∈ l, m.st.msg.Type' = MsgSnap → uint.Z s.gh.sn.t0 < uint.Z m.st.msg.Term')
/-- (2026-12-01, #66 T2 phase 4b: F3) **A queued append or snapshot carries only its term's entries,
or its destination is recorded**: a `MsgApp`'s entries, a `MsgSnap`'s snapshot of the message's term,
or the destination's append response at that term recorded (`NGhost.ak`, which only grows). `send`
records it (`SendOk`'s `MsgApp` clause, `SnapOut`) from the leader's F2 (`prAkW`: an unrecorded peer is
sent only entries of the term, `maybeSendAppend`, `maybeSendSnapshot`). -/
def MsgF3Q (s : NState) (st : MsgSt) : Prop :=
  (st.msg.Type' = MsgApp → (∀ e ∈ st.ents, e.Term' = st.msg.Term') ∨
     (s.gh.ak !! (st.msg.To', st.msg.Term')).isSome) ∧
  (st.msg.Type' = MsgSnap → (∀ sv, st.snap = some sv → sv.Metadata'.Term' = st.msg.Term') ∨
     (s.gh.ak !! (st.msg.To', st.msg.Term')).isSome)

/-- (F3) The records only grow. -/
theorem MsgF3Q.mono {s s' : NState} {st : MsgSt} (H : MsgF3Q s st)
    (Ha : ∀ p, (s.gh.ak !! p).isSome → (s'.gh.ak !! p).isSome) : MsgF3Q s' st :=
  ⟨fun h => (H.1 h).imp id (Ha _), fun h => (H.2 h).imp id (Ha _)⟩

/-- (F3) Neither an append nor a snapshot: nothing to say. -/
theorem MsgF3Q.of_ne {s : NState} {st : MsgSt} (h1 : st.msg.Type' ≠ MsgApp)
    (h2 : st.msg.Type' ≠ MsgSnap) : MsgF3Q s st :=
  ⟨fun h => absurd h h1, fun h => absurd h h2⟩

/-- I-R. (W02 `hBF`, stage 4, 2026-12-13: `queuedPeer`) **A queued snapshot's destination is a recorded
peer**: in `NGhost.pe`, whose members have `peerEvidence` (`xfW`'s `peW`). `send` records it (`SnapOut`) from
`maybeSendSnapshot`'s read of `pr.RecentActive` and the tracker's active-peer clause (`PrvalsOk`); `pe` only
grows. What a `Ready` gives each `MsgSnap` it hands out (`wirePeer`, `releasedRaftMsg`). -/
def SnapPeerQ (s : NState) (st : MsgSt) : Prop :=
  st.msg.Type' = MsgSnap → (s.gh.pe !! st.msg.To').isSome

/-- (antithesis parity B1, Q3) **An untyped queued message's facts**: a `MsgTimeoutNow` is the node's
own (`sendTimeoutNow`: `From` unset, so `send` puts the node's id) at a term past `0` (a leader's,
`SendOk`'s transfer clause); a `MsgTimeoutNow` or a stamped `MsgTransferLeader` (a follower's
forward) is not self-addressed (`send`'s panic) and of a term at most the node's (`send` stamps the
node's term; a later step only raises it, `XQOk.mono`). What a `Ready` reads of its untyped
messages (`RawNode.Ready.form`'s `XReadyOk`). -/
def XQOk (id : w64) (s : NState) (st : MsgSt) : Prop :=
  (st.msg.Type' = MsgTimeoutNow → st.msg.From' = id ∧ st.msg.Term' ≠ W64 0) ∧
  (st.msg.Type' = MsgTimeoutNow ∨ (st.msg.Type' = MsgTransferLeader ∧ st.msg.Term' ≠ W64 0) →
     st.msg.To' ≠ id ∧ uint.Z st.msg.Term' ≤ uint.Z s.term) ∧
  -- (antithesis parity B1, option (b)) a `MsgTimeoutNow`'s destination and term recorded in
  -- `NGhost.xt` (whose witnesses, `xtW`, the `Ready` hands out with it)
  (st.msg.Type' = MsgTimeoutNow → (s.gh.xt !! (st.msg.To', st.msg.Term')).isSome) ∧
  -- (antithesis parity B1, transfer source) a forwarded `MsgTransferLeader`'s sender the node itself
  -- (`send` puts the node's id for an unset `From`) or recorded in `NGhost.xsrc`
  (st.msg.Type' = MsgTransferLeader → st.msg.From' = id ∨ (s.gh.xsrc !! st.msg.From').isSome) ∧
  -- (2026-12-01, #66 T2 phase 4b: F3) an append's entries, a snapshot, of its term, or its
  -- destination recorded (`NGhost.ak`)
  MsgF3Q s st ∧
  -- (W02 `hBF`, stage 4, 2026-12-13) a snapshot's destination a recorded peer (`NGhost.pe`)
  SnapPeerQ s st

/-- (Q3) The term raised (and (option (b)) the timeout records kept; the sender records kept; (F3)
the append records kept). -/
theorem XQOk.mono {id : w64} {s s' : NState} {st : MsgSt} (Ht : uint.Z s.term ≤ uint.Z s'.term)
    (H : XQOk id s st)
    (Hx : ∀ p, (s.gh.xt !! p).isSome → (s'.gh.xt !! p).isSome := by
      first | exact fun _ h => h | (intro p h; simp_all))
    (Hf : ∀ f, (s.gh.xsrc !! f).isSome → (s'.gh.xsrc !! f).isSome := by
      first | exact fun _ h => h | (intro f h; simp_all))
    (Ha : ∀ p, (s.gh.ak !! p).isSome → (s'.gh.ak !! p).isSome := by
      first | exact fun _ h => h | (intro p h; simp_all))
    (Hp : ∀ k, (s.gh.pe !! k).isSome → (s'.gh.pe !! k).isSome := by
      first | exact fun _ h => h | (intro k h; simp_all)) : XQOk id s' st :=
  ⟨H.1, fun h => ⟨(H.2.1 h).1, Int.le_trans (H.2.1 h).2 Ht⟩, fun h => Hx _ (H.2.2.1 h),
   fun h => (H.2.2.2.1 h).imp (fun h => h) (Hf _), H.2.2.2.2.1.mono Ha,
   fun h => Hp _ (H.2.2.2.2.2 h)⟩

/-- (F3) A queued message's `MsgF3Q`. -/
theorem XQOk.f3 {id : w64} {s : NState} {st : MsgSt} (H : XQOk id s st) : MsgF3Q s st :=
  H.2.2.2.2.1

/-- (W02 `hBF`, stage 4) A queued snapshot's destination a recorded peer. -/
theorem XQOk.peer {id : w64} {s : NState} {st : MsgSt} (H : XQOk id s st) : SnapPeerQ s st :=
  H.2.2.2.2.2

/-- (Q3) Not a transfer message: nothing to say but (F3) its own `MsgF3Q`. -/
theorem XQOk.of_ne {id : w64} {s : NState} {st : MsgSt} (h1 : st.msg.Type' ≠ MsgTimeoutNow)
    (h2 : st.msg.Type' ≠ MsgTransferLeader) (hf : MsgF3Q s st) (hp : SnapPeerQ s st) :
    XQOk id s st :=
  ⟨fun h => absurd h h1, fun h => h.elim (fun h => absurd h h1) (fun h => absurd h.1 h2),
   fun h => absurd h h1, fun h => absurd h h2, hf, hp⟩

/-- (option (b)) A timeout record added (`ownRaftPhysC_xt_record`). -/
theorem XQOk.xt_insert {id : w64} {s : NState} {st : MsgSt} (H : XQOk id s st) (p : w64 × w64) :
    XQOk id { s with gh := { s.gh with xt := insert p s.gh.xt } } st := by
  refine ⟨H.1, H.2.1, fun h => ?_, H.2.2.2.1, H.2.2.2.2⟩
  show ((<[p := ()]> s.gh.xt) !! (st.msg.To', st.msg.Term')).isSome = true
  by_cases hp : p = (st.msg.To', st.msg.Term')
  · rw [hp, GMap.lookup_insert]; rfl
  · rw [GMap.lookup_insert_ne _ _ hp]; exact H.2.2.1 h

/-- (antithesis parity B1, transfer source) A sender record added (`ownRaftPhysC_xsrc_record`). -/
theorem XQOk.xsrc_insert {id : w64} {s : NState} {st : MsgSt} (H : XQOk id s st) (f : w64) :
    XQOk id { s with gh := { s.gh with xsrc := insert f s.gh.xsrc } } st := by
  refine ⟨H.1, H.2.1, H.2.2.1, fun h => (H.2.2.2.1 h).imp (fun h => h) (fun h' => ?_), H.2.2.2.2⟩
  show ((<[f := ()]> s.gh.xsrc) !! st.msg.From').isSome = true
  by_cases hp : f = st.msg.From'
  · rw [hp, GMap.lookup_insert]; rfl
  · rw [GMap.lookup_insert_ne _ _ hp]; exact h'

/-- (F3) An append record added (`ownRaftPhysC_ak_record`). -/
theorem XQOk.ak_insert {id : w64} {s : NState} {st : MsgSt} (H : XQOk id s st) (p : w64 × w64) :
    XQOk id { s with gh := { s.gh with ak := insert p s.gh.ak } } st := by
  refine ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1.mono fun k hk => ?_, H.2.2.2.2.2⟩
  show ((<[p := ()]> s.gh.ak) !! k).isSome = true
  by_cases hp : p = k
  · rw [hp, GMap.lookup_insert]; rfl
  · rw [GMap.lookup_insert_ne _ _ hp]; exact hk

/-- (W02 `hBF`, stage 4) A peer record added (`ownRaftPhysC_pe_record`). -/
theorem XQOk.pe_insert {id : w64} {s : NState} {st : MsgSt} (H : XQOk id s st) (k : w64) :
    XQOk id { s with gh := { s.gh with pe := insert k s.gh.pe } } st := by
  refine ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, fun h => ?_⟩
  show ((<[k := ()]> s.gh.pe) !! st.msg.To').isSome = true
  by_cases hp : k = st.msg.To'
  · rw [hp, GMap.lookup_insert]; rfl
  · rw [GMap.lookup_insert_ne _ _ hp]; exact H.2.2.2.2.2 h

/-- **The queued messages' facts** (`ownRaftPhys`'s `Hxf`, at the state `s` and the queued messages
`l`; raft-final, 2026-10-29, U7: the design's §2.2, in every cluster): every queued message has the
shape raft sends (`SentMsgShape`, what a receiver's `NetMsgOk` and a transport need of it), a `MsgApp`
is the node's own (`AppFrom`, the msgappv2 codec's), a stamped `MsgTransferLeader` (the only one raft
queues: `stepFollower`'s forward to its leader) is recorded in `NGhost.xw` (whose witnesses, `xfW`,
the `Ready` hands out with it), and a leader or candidate is past term `0` (what `send`'s stamped
clauses take, U7 (ii): a candidate stores its role after `reset(r.Term + 1)`, a leader under
`becomeLeader`'s `term ≠ 0`; a pre-candidate may be at term `0`). (Until then, from 2026-10-19, D21
M2r: the modes' facts -- with leader transfer off, `NGhost.xf`, no transferee recorded and every
queued message of a type the model describes; past term `0` for good, `NGhost.bt`, the term not `0`
and with transfer off every queued message `SentMsgOk` -- and, 2026-10-22, D38a, no responses and
`AppFrom` in every mode.) -/
def XfOk (id : w64) (s : NState) (l : List QMsg) : Prop :=
  (∀ m ∈ l, SentMsgShape m.st) ∧
  (∀ m ∈ l, replicationFrom id m.st) ∧
  -- (antithesis parity B1, lead-approved) at any term (`send` records the forward unguarded)
  (∀ m ∈ l, m.st.msg.Type' = MsgTransferLeader →
     (s.gh.xw !! (m.st.msg.To', m.st.msg.Term')).isSome) ∧
  ((s.role = .leader ∨ s.role = .candidate) → s.term ≠ W64 0) ∧
  -- (2026-11-12, trace-check implementation step 3; design §3.6, the physical half) at a traced node
  -- every queued message of a type the model describes (no `MsgTimeoutNow`, no forwarded
  -- `MsgTransferLeader`: `raft.send.spec`'s traced premise), so that none drops out of the abstract
  -- outbox (`msgAbs`'s `none` arm), which a `Ready`'s `TrSent` reads (`acceptReady`)
  (s.gh.tr.isSome → ∀ m ∈ l, mtypeOf m.st.msg.Type' ≠ none) ∧
  -- (2026-11-24, #33 S4) until a transfer request is stepped (`NGhost.xs`), no transferee and every
  -- queued message of a described type: the untyped ones (`MsgTimeoutNow`, a forwarded
  -- `MsgTransferLeader`) come only from a transfer request's step or a transferee
  (s.gh.xs = false → s.lt = W64 0 ∧ ∀ m ∈ l, mtypeOf m.st.msg.Type' ≠ none) ∧
  -- (antithesis parity B1, Q3) the untyped messages' sender, destination and term (`XQOk`)
  (∀ m ∈ l, XQOk id s m.st) ∧
  -- (2026-11-24, the lifetime law) the attachment's term floor (`LifeOk`). Kept last, and read only
  -- through `XfOk.life` (2026-11-26): a new conjunct goes before it and changes only this file
  LifeOk s l

/-- No queued message has responses (`SentMsgShape`'s last clause): what `isRaftMsg` and a
transport need. -/
theorem XfOk.resps {id : w64} {s : NState} {l : List QMsg} (H : XfOk id s l) :
    ∀ m ∈ l, m.st.resps = [] :=
  fun m hm => (H.1 m hm).2.2.2.2.2.2.2

/-- The empty queues, at a term past `0` if a leader or candidate, at least the floor, and past it
if a leader or candidate. -/
theorem XfOk.nil {id : w64} {s : NState}
    (ht : (s.role = .leader ∨ s.role = .candidate) → s.term ≠ W64 0)
    (h0 : uint.Z s.gh.sn.t0 ≤ uint.Z s.term)
    (h1 : (s.role = .leader ∨ s.role = .candidate) → uint.Z s.gh.sn.t0 < uint.Z s.term)
    (hlt : s.gh.xs = false → s.lt = W64 0 := by first | (intro _; rfl) | simp_all) : XfOk id s [] :=
  ⟨fun _ hm => absurd hm List.not_mem_nil, fun _ hm => absurd hm List.not_mem_nil,
   fun _ hm => absurd hm List.not_mem_nil, ht, fun _ _ hm => absurd hm List.not_mem_nil,
   fun h => ⟨hlt h, fun _ hm => absurd hm List.not_mem_nil⟩, fun _ hm => absurd hm List.not_mem_nil,
   h0, h1, fun _ hm => absurd hm List.not_mem_nil⟩

/-- (2026-11-24) The attachment's term floor (`LifeOk`). -/
theorem XfOk.life {id : w64} {s : NState} {l : List QMsg} (H : XfOk id s l) : LifeOk s l :=
  H.2.2.2.2.2.2.2

/-- (2026-11-12, implementation step 3) A leader or candidate is past term `0`. -/
theorem XfOk.term_nz {id : w64} {s : NState} {l : List QMsg} (H : XfOk id s l) :
    (s.role = .leader ∨ s.role = .candidate) → s.term ≠ W64 0 := H.2.2.2.1

/-- (2026-11-24) The queues drained (a `Ready`'s hand-out). Through the named accessors and `nil`'s
named arguments, as every use outside this file, so that a new conjunct of `XfOk` changes only this
file. -/
theorem XfOk.drain {id : w64} {s : NState} {l : List QMsg} (H : XfOk id s l) : XfOk id s [] :=
  XfOk.nil (ht := H.term_nz) (h0 := H.life.1) (h1 := H.life.2.1) (hlt := fun h => (H.2.2.2.2.2.1 h).1)

/-- (2026-11-12, implementation step 3) At a traced node, every queued message of a described type. -/
theorem XfOk.typed {id : w64} {s : NState} {l : List QMsg} (H : XfOk id s l) :
    s.gh.tr.isSome → ∀ m ∈ l, mtypeOf m.st.msg.Type' ≠ none := H.2.2.2.2.1

/-- (2026-11-24, #33 S4) Until a transfer request is stepped, every queued message of a described
type. -/
theorem XfOk.typed_xs {id : w64} {s : NState} {l : List QMsg} (H : XfOk id s l) :
    s.gh.xs = false → ∀ m ∈ l, mtypeOf m.st.msg.Type' ≠ none := fun h => (H.2.2.2.2.2.1 h).2

/-- (Q3) Every queued message's `XQOk`. -/
theorem XfOk.xq {id : w64} {s : NState} {l : List QMsg} (H : XfOk id s l) :
    ∀ m ∈ l, XQOk id s m.st := H.2.2.2.2.2.2.1

/-- (2026-11-24, #33 S4) A transferee only once a transfer request was stepped. -/
theorem XfOk.xs_of_lt {id : w64} {s : NState} {l : List QMsg} (H : XfOk id s l) :
    s.lt ≠ W64 0 → s.gh.xs = true := by
  intro h
  cases hx : s.gh.xs
  · exact absurd (H.2.2.2.2.2.1 hx).1 h
  · rfl

/-- (2026-11-24, #33 S4) The transferee cleared. -/
theorem XfOk.lt_zero {id : w64} {s : NState} {l : List QMsg} (H : XfOk id s l) :
    XfOk id { s with lt := W64 0 } l :=
  ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, fun h => ⟨rfl, (H.2.2.2.2.2.1 h).2⟩, H.2.2.2.2.2.2⟩

/-- (2026-11-24, #33 S4) A transferee stored, once a transfer request was stepped. -/
theorem XfOk.lt_set {id : w64} {s : NState} {l : List QMsg} (H : XfOk id s l) (x : w64)
    (hxs : s.gh.xs = true) : XfOk id { s with lt := x } l :=
  ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, fun h => Bool.noConfusion (hxs.symm.trans h),
   H.2.2.2.2.2.2⟩

/-- (2026-11-24, #33 S4) A transfer request stepped (`ownRaftPhysC_set_xs`). -/
theorem XfOk.set_xs {id : w64} {s : NState} {l : List QMsg} (H : XfOk id s l) :
    XfOk id { s with gh := { s.gh with xs := true } } l :=
  ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, fun h => Bool.noConfusion (h : true = false),
   H.2.2.2.2.2.2⟩

/-- The same records, role and term, at the same queues. -/
theorem XfOk.of_fields {id : w64} {s s' : NState} {l : List QMsg} (H : XfOk id s l)
    (hx : s'.gh.xw = s.gh.xw) (hr : s'.role = s.role) (ht : s'.term = s.term)
    (htr : s'.gh.tr = s.gh.tr := by first | rfl | simp_all)
    (ht0 : s'.gh.sn.t0 = s.gh.sn.t0 := by first | rfl | simp_all)
    (hxs : s'.gh.xs = s.gh.xs := by first | rfl | simp_all)
    (hlt : s'.lt = s.lt := by first | rfl | simp_all)
    (hxt : s'.gh.xt = s.gh.xt := by first | rfl | assumption)
    (hxsrc : s'.gh.xsrc = s.gh.xsrc := by first | rfl | assumption | simp_all)
    (hak : s'.gh.ak = s.gh.ak := by first | rfl | assumption | simp_all)
    (hpe : s'.gh.pe = s.gh.pe := by first | rfl | assumption | simp_all) : XfOk id s' l := by
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := H
  refine ⟨H1, H2, fun m hm h1 => ?_, fun h => ?_, fun h => H5 (htr ▸ h),
    fun h => by rw [hlt]; exact H6 (hxs ▸ h),
    fun m hm => (H7 m hm).mono (by rw [ht]; exact Int.le_refl _) (fun _ h => by rw [hxt]; exact h)
      (fun _ h => by rw [hxsrc]; exact h) (fun _ h => by rw [hak]; exact h)
      (fun _ h => by rw [hpe]; exact h), ?_, fun h => ?_,
    fun m hm h => ?_⟩
  · rw [hx]; exact H3 m hm h1
  · rw [ht]; rw [hr] at h; exact H4 h
  · rw [ht, ht0]; exact H8
  · rw [ht, ht0]; rw [hr] at h; exact H9 h
  · rw [ht0]; exact H10 m hm h

/-- The term raised. -/
theorem XfOk.term_le {id : w64} {s : NState} {l : List QMsg} {v : w64} (H : XfOk id s l)
    (Hle : uint.Z s.term ≤ uint.Z v) : XfOk id { s with term := v } l := by
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := H
  refine ⟨H1, H2, H3, fun h => ?_, H5, H6, fun m hm => (H7 m hm).mono Hle,
    show uint.Z s.gh.sn.t0 ≤ uint.Z v by omega,
    fun h => show uint.Z s.gh.sn.t0 < uint.Z v by have := H9 h; omega, H10⟩
  intro hv
  have h0 := H4 h
  apply h0
  subst hv
  apply word.unsigned_inj
  have : uint.Z s.term ≥ 0 := by word
  rw [show uint.Z (W64 0) = 0 by rfl] at Hle ⊢
  omega

/-- A role stored: a leader or candidate past term `0` (`raft.wp_store_stateC`), and (2026-11-24)
past the attachment's term floor. -/
theorem XfOk.role {id : w64} {s : NState} {l : List QMsg} {ro : PRole} (H : XfOk id s l)
    (Hr : (ro = .leader ∨ ro = .candidate) → s.term ≠ W64 0)
    (Hr0 : (ro = .leader ∨ ro = .candidate) → uint.Z s.gh.sn.t0 < uint.Z s.term) :
    XfOk id { s with role := ro } l :=
  ⟨H.1, H.2.1, H.2.2.1, Hr, H.typed, H.2.2.2.2.2.1, fun m hm => H.xq m hm, H.life.1, Hr0, H.life.2.2⟩

/-- A record added (`ownRaftPhysC_xw_record`). -/
theorem XfOk.xw_insert {id : w64} {s : NState} {l : List QMsg} (H : XfOk id s l) (p : w64 × w64) :
    XfOk id { s with gh := { s.gh with xw := insert p s.gh.xw } } l := by
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := H
  refine ⟨H1, H2, fun m hm h1 => ?_, H4, H5, H6⟩
  have h := H3 m hm h1
  show ((<[p := ()]> s.gh.xw) !! (m.st.msg.To', m.st.msg.Term')).isSome = true
  by_cases hp : p = (m.st.msg.To', m.st.msg.Term')
  · rw [hp, GMap.lookup_insert]; rfl
  · rw [GMap.lookup_insert_ne _ _ hp]; exact h

/-- (antithesis parity B1, option (b)) A timeout record added (`ownRaftPhysC_xt_record`). -/
theorem XfOk.xt_insert {id : w64} {s : NState} {l : List QMsg} (H : XfOk id s l) (p : w64 × w64) :
    XfOk id { s with gh := { s.gh with xt := insert p s.gh.xt } } l :=
  ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1, fun m hm => (H.xq m hm).xt_insert p, H.life⟩

/-- (F3) An append record added (`ownRaftPhysC_ak_record`). -/
theorem XfOk.ak_insert {id : w64} {s : NState} {l : List QMsg} (H : XfOk id s l) (p : w64 × w64) :
    XfOk id { s with gh := { s.gh with ak := insert p s.gh.ak } } l :=
  ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1, fun m hm => (H.xq m hm).ak_insert p, H.life⟩

/-- (antithesis parity B1, transfer source) A sender record added (`ownRaftPhysC_xsrc_record`). -/
theorem XfOk.xsrc_insert {id : w64} {s : NState} {l : List QMsg} (H : XfOk id s l) (f : w64) :
    XfOk id { s with gh := { s.gh with xsrc := insert f s.gh.xsrc } } l :=
  ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1, fun m hm => (H.xq m hm).xsrc_insert f, H.life⟩

/-- (W02 `hBF`, stage 4) A peer record added (`ownRaftPhysC_pe_record`). -/
theorem XfOk.pe_insert {id : w64} {s : NState} {l : List QMsg} (H : XfOk id s l) (k : w64) :
    XfOk id { s with gh := { s.gh with pe := insert k s.gh.pe } } l :=
  ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1, fun m hm => (H.xq m hm).pe_insert k, H.life⟩

/-- A message queued: its own facts. -/
theorem XfOk.snoc {id : w64} {s : NState} {l : List QMsg} {q : QMsg} (H : XfOk id s l)
    (hsh : SentMsgShape q.st) (hfr : replicationFrom id q.st)
    (hxw : q.st.msg.Type' = MsgTransferLeader →
      (s.gh.xw !! (q.st.msg.To', q.st.msg.Term')).isSome)
    (hty : s.gh.tr.isSome → mtypeOf q.st.msg.Type' ≠ none)
    (hxs : s.gh.xs = false → mtypeOf q.st.msg.Type' ≠ none)
    (hxq : XQOk id s q.st)
    (hsnap : q.st.msg.Type' = MsgSnap → uint.Z s.gh.sn.t0 < uint.Z q.st.msg.Term')
    (l' : List QMsg) (hl : ∀ m ∈ l', m ∈ l ∨ m = q) : XfOk id s l' := by
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := H
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_, H4, fun h m hm => ?_,
    fun h => ⟨(H6 h).1, fun m hm => ?_⟩, fun m hm => ?_, H8, H9, fun m hm => ?_⟩
  · rcases hl m hm with h | h
    · exact H1 m h
    · subst h; exact hsh
  · rcases hl m hm with h | h
    · exact H2 m h
    · subst h; exact hfr
  · rcases hl m hm with h | h
    · exact H3 m h
    · subst h; exact hxw
  · rcases hl m hm with h' | h'
    · exact H5 h m h'
    · subst h'; exact hty h
  · rcases hl m hm with h' | h'
    · exact (H6 h).2 m h'
    · subst h'; exact hxs h
  · rcases hl m hm with h' | h'
    · exact H7 m h'
    · subst h'; exact hxq
  · rcases hl m hm with h | h
    · exact H10 m h
    · subst h; exact hsnap

/-- (2026-10-17) The ceiling raised. -/
theorem OutTermOk.mono_tc {t tc tc' : w64} {m : MessageM}
    (Ht : uint.Z tc ≤ uint.Z tc') (H : OutTermOk t tc m) : OutTermOk t tc' m :=
  H.elim .inl (fun h => .inr ⟨Int.le_trans h.1 Ht, h.2⟩)

/-! ### Hard and soft states (from the old `InvRawnode.lean`, stage R4)

`r.hardState()` and `r.softState()` of a node in physical state `s`, as records (`HardSt`,
`SoftSt`), and their Go values. Raft v3.7: `hardState()` returns a fresh `*pb.HardState`
(`hsRO p (hardstateVal (nodeHardstate s))`), so `hsAbs`/`hardstateVal` are over the model
record `HardStateM`; `SoftState` is a plain Go struct, as before. -/

structure HardSt where
  term : w64
  vote : w64
  commit : w64
deriving DecidableEq

structure SoftSt where
  lead : w64
  /-- `StateType` -/
  state : w64
deriving DecidableEq

def hsAbs (h : HardStateM) : HardSt :=
  ⟨h.Term', h.Vote', h.Commit'⟩

/-- `r.hardState()` and `r.softState()` of a node in physical state `s`. -/
def nodeHardstate (s : NState) : HardSt :=
  ⟨s.term, s.vote, s.logst.committed⟩
def nodeSoftstate (s : NState) : SoftSt :=
  ⟨s.lead, stateW64 s.role⟩

def hardstateVal (h : HardSt) : HardStateM :=
  HardStateM.mk h.term h.vote h.commit
def softstateVal (h : SoftSt) : SoftState :=
  SoftState.mk h.lead h.state

/-! ### The raft struct's points-to, with `id` and `logger` shared (2026-10-10)

`raftOwn l v` is the struct points-to `l ↦ v` with the two fields nobody writes after
`newRaft` -- `id` and `logger` -- persistent (`↦□`) and every other field owned. `node.go`'s
`Tick` reads `n.rn.raft.logger` and `n.rn.raft.id` (its warning when the tick channel is
full) concurrently with the `run` goroutine, which owns the raft struct; with the two fields
persistent, `ownRaftPhys` can hand out a copy (`ownRaftPhysC_shared`). The `AccessStrict`
instances below let the field lemmas use `raftOwn` as they used `l ↦ v`; `raftOwn_of_pts`
makes it from the points-to `newRaft` allocates. -/
def raftOwn (l : Loc) (v : raft) : IProp GF :=
  iprop(
"#H_id" ∷ l.[raft, go!"id"] ↦□ v.id' ∗
    "H_Term" ∷ l.[raft, go!"Term"] ↦ v.Term' ∗
    "H_Vote" ∷ l.[raft, go!"Vote"] ↦ v.Vote' ∗
    "H_readStates" ∷ l.[raft, go!"readStates"] ↦ v.readStates' ∗
    "H_raftLog" ∷ l.[raft, go!"raftLog"] ↦ v.raftLog' ∗
    "H_maxMsgSize" ∷ l.[raft, go!"maxMsgSize"] ↦ v.maxMsgSize' ∗
    "H_maxUncommittedSize" ∷ l.[raft, go!"maxUncommittedSize"] ↦ v.maxUncommittedSize' ∗
    "H_trk" ∷ l.[raft, go!"trk"] ↦ v.trk' ∗
    "H_state" ∷ l.[raft, go!"state"] ↦ v.state' ∗
    "H_isLearner" ∷ l.[raft, go!"isLearner"] ↦ v.isLearner' ∗
    "H_msgs" ∷ l.[raft, go!"msgs"] ↦ v.msgs' ∗
    "H_msgsAfterAppend" ∷ l.[raft, go!"msgsAfterAppend"] ↦ v.msgsAfterAppend' ∗
    "H_lead" ∷ l.[raft, go!"lead"] ↦ v.lead' ∗
    "H_leadTransferee" ∷ l.[raft, go!"leadTransferee"] ↦ v.leadTransferee' ∗
    "H_pendingConfIndex" ∷ l.[raft, go!"pendingConfIndex"] ↦ v.pendingConfIndex' ∗
    "H_disableConfChangeValidation" ∷ l.[raft, go!"disableConfChangeValidation"] ↦ v.disableConfChangeValidation' ∗
    "H_uncommittedSize" ∷ l.[raft, go!"uncommittedSize"] ↦ v.uncommittedSize' ∗
    "H_readOnly" ∷ l.[raft, go!"readOnly"] ↦ v.readOnly' ∗
    "H_electionElapsed" ∷ l.[raft, go!"electionElapsed"] ↦ v.electionElapsed' ∗
    "H_heartbeatElapsed" ∷ l.[raft, go!"heartbeatElapsed"] ↦ v.heartbeatElapsed' ∗
    -- (2026-11-11, Q8 stage 1 slice 25n) never written after `newRaft`: persistent, so that a later
    -- state of the same struct has the same `cq` (`ownRaftPhysC_cq`: a traced node keeps check-quorum
    -- off, `rnTrace`)
    "#H_checkQuorum" ∷ l.[raft, go!"checkQuorum"] ↦□ v.checkQuorum' ∗
    "H_preVote" ∷ l.[raft, go!"preVote"] ↦ v.preVote' ∗
    "H_heartbeatTimeout" ∷ l.[raft, go!"heartbeatTimeout"] ↦ v.heartbeatTimeout' ∗
    "H_electionTimeout" ∷ l.[raft, go!"electionTimeout"] ↦ v.electionTimeout' ∗
    "H_randomizedElectionTimeout" ∷ l.[raft, go!"randomizedElectionTimeout"] ↦ v.randomizedElectionTimeout' ∗
    "H_disableProposalForwarding" ∷ l.[raft, go!"disableProposalForwarding"] ↦ v.disableProposalForwarding' ∗
    -- (2026-10-14, stage B7 part 2) never written after `newRaft`: persistent, so that a
    -- client of a step learns it unchanged (`ownRaftPhysC_sdr`)
    "#H_stepDownOnRemoval" ∷ l.[raft, go!"stepDownOnRemoval"] ↦□ v.stepDownOnRemoval' ∗
    "H_tick" ∷ l.[raft, go!"tick"] ↦ v.tick' ∗
    "H_step" ∷ l.[raft, go!"step"] ↦ v.step' ∗
    "#H_logger" ∷ l.[raft, go!"logger"] ↦□ v.logger' ∗
    "H_pendingReadIndexMessages" ∷ l.[raft, go!"pendingReadIndexMessages"] ↦ v.pendingReadIndexMessages' ∗
    -- (2026-11-08) never written after `newRaft`: persistent, so that the trace hooks read it
    -- where the struct is open (`notes/trace-validation-hooks.md`)
    "#H_traceLogger" ∷ l.[raft, go!"traceLogger"] ↦□ v.traceLogger')


theorem raftOwn_of_pts (l : Loc) (v : raft) :
    ⊢ (l ↦ v : IProp GF) ==∗ raftOwn l v := by
  iintro Hl
  rw [typedPointsto_unseal_eq l v]
  icases Hl with ⟨Hf, -⟩
  simp only [TypedPointsto.typedPointstoDef]
  iNamed Hf
  ipersist id
  ipersist checkQuorum
  ipersist logger
  ipersist stepDownOnRemoval
  ipersist traceLogger
  imodintro
  unfold raftOwn
  simp only [named]
  iframe
  try iframe #

theorem raftOwn_id (l : Loc) (v : raft) :
    ⊢ raftOwn (GF := GF) l v -∗ l.[raft, go!"id"] ↦□ v.id' := by
  iintro H; unfold raftOwn; iNamed H; iexact H_id

theorem raftOwn_cq (l : Loc) (v : raft) :
    ⊢ raftOwn (GF := GF) l v -∗ l.[raft, go!"checkQuorum"] ↦□ v.checkQuorum' := by
  iintro H; unfold raftOwn; iNamed H; iexact H_checkQuorum

theorem raftOwn_sdr (l : Loc) (v : raft) :
    ⊢ raftOwn (GF := GF) l v -∗ l.[raft, go!"stepDownOnRemoval"] ↦□ v.stepDownOnRemoval' := by
  iintro H; unfold raftOwn; iNamed H; iexact H_stepDownOnRemoval

theorem raftOwn_logger (l : Loc) (v : raft) :
    ⊢ raftOwn (GF := GF) l v -∗ l.[raft, go!"logger"] ↦□ v.logger' := by
  iintro H; unfold raftOwn; iNamed H; iexact H_logger

theorem raftOwn_traceLogger (l : Loc) (v : raft) :
    ⊢ raftOwn (GF := GF) l v -∗ l.[raft, go!"traceLogger"] ↦□ v.traceLogger' := by
  iintro H; unfold raftOwn; iNamed H; iexact H_traceLogger

set_option hygiene false in
/-- Take field `f` out of `raftOwn` and put back any value: a load or a store. -/
local macro "raftOwn_access " f:ident : tactic =>
  `(tactic| (constructor
             unfold raftOwn
             iintro H
             iNamed H
             isplitl [$f:ident]
             · iexact $f:ident
             iintro $f:ident
             simp only [named]
             iframe H_id H_Term H_Vote H_readStates H_raftLog H_maxMsgSize H_maxUncommittedSize
                H_trk H_state H_isLearner H_msgs H_msgsAfterAppend H_lead H_leadTransferee
                H_pendingConfIndex H_disableConfChangeValidation H_uncommittedSize H_readOnly
                H_electionElapsed H_heartbeatElapsed H_checkQuorum H_preVote H_heartbeatTimeout
                H_electionTimeout H_randomizedElectionTimeout H_disableProposalForwarding
                H_stepDownOnRemoval H_tick H_step H_logger H_pendingReadIndexMessages H_traceLogger))

theorem raftOwn_access_load_Term (l : Loc) (v : raft) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"Term"] ↦ v.Term') (l.[raft, go!"Term"] ↦ v.Term')
      (raftOwn l v) (raftOwn l v) := by
  raftOwn_access H_Term

theorem raftOwn_access_store_Term (l : Loc) (v : raft) (x : w64) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"Term"] ↦ v.Term') (l.[raft, go!"Term"] ↦ x)
      (raftOwn l v) (raftOwn l { v with Term' := x }) := by
  raftOwn_access H_Term

theorem raftOwn_access_load_Vote (l : Loc) (v : raft) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"Vote"] ↦ v.Vote') (l.[raft, go!"Vote"] ↦ v.Vote')
      (raftOwn l v) (raftOwn l v) := by
  raftOwn_access H_Vote

theorem raftOwn_access_store_Vote (l : Loc) (v : raft) (x : w64) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"Vote"] ↦ v.Vote') (l.[raft, go!"Vote"] ↦ x)
      (raftOwn l v) (raftOwn l { v with Vote' := x }) := by
  raftOwn_access H_Vote

theorem raftOwn_access_load_raftLog (l : Loc) (v : raft) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"raftLog"] ↦ v.raftLog') (l.[raft, go!"raftLog"] ↦ v.raftLog')
      (raftOwn l v) (raftOwn l v) := by
  raftOwn_access H_raftLog

theorem raftOwn_access_load_maxMsgSize (l : Loc) (v : raft) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"maxMsgSize"] ↦ v.maxMsgSize') (l.[raft, go!"maxMsgSize"] ↦ v.maxMsgSize')
      (raftOwn l v) (raftOwn l v) := by
  raftOwn_access H_maxMsgSize

theorem raftOwn_access_load_maxUncommittedSize (l : Loc) (v : raft) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"maxUncommittedSize"] ↦ v.maxUncommittedSize') (l.[raft, go!"maxUncommittedSize"] ↦ v.maxUncommittedSize')
      (raftOwn l v) (raftOwn l v) := by
  raftOwn_access H_maxUncommittedSize

theorem raftOwn_access_load_state (l : Loc) (v : raft) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"state"] ↦ v.state') (l.[raft, go!"state"] ↦ v.state')
      (raftOwn l v) (raftOwn l v) := by
  raftOwn_access H_state

theorem raftOwn_access_store_state (l : Loc) (v : raft) (x : StateType) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"state"] ↦ v.state') (l.[raft, go!"state"] ↦ x)
      (raftOwn l v) (raftOwn l { v with state' := x }) := by
  raftOwn_access H_state

theorem raftOwn_access_load_isLearner (l : Loc) (v : raft) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"isLearner"] ↦ v.isLearner') (l.[raft, go!"isLearner"] ↦ v.isLearner')
      (raftOwn l v) (raftOwn l v) := by
  raftOwn_access H_isLearner

theorem raftOwn_access_store_isLearner (l : Loc) (v : raft) (x : Bool) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"isLearner"] ↦ v.isLearner') (l.[raft, go!"isLearner"] ↦ x)
      (raftOwn l v) (raftOwn l { v with isLearner' := x }) := by
  raftOwn_access H_isLearner

theorem raftOwn_access_load_lead (l : Loc) (v : raft) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"lead"] ↦ v.lead') (l.[raft, go!"lead"] ↦ v.lead')
      (raftOwn l v) (raftOwn l v) := by
  raftOwn_access H_lead

theorem raftOwn_access_store_lead (l : Loc) (v : raft) (x : w64) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"lead"] ↦ v.lead') (l.[raft, go!"lead"] ↦ x)
      (raftOwn l v) (raftOwn l { v with lead' := x }) := by
  raftOwn_access H_lead

theorem raftOwn_access_load_leadTransferee (l : Loc) (v : raft) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"leadTransferee"] ↦ v.leadTransferee') (l.[raft, go!"leadTransferee"] ↦ v.leadTransferee')
      (raftOwn l v) (raftOwn l v) := by
  raftOwn_access H_leadTransferee

theorem raftOwn_access_store_leadTransferee (l : Loc) (v : raft) (x : w64) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"leadTransferee"] ↦ v.leadTransferee') (l.[raft, go!"leadTransferee"] ↦ x)
      (raftOwn l v) (raftOwn l { v with leadTransferee' := x }) := by
  raftOwn_access H_leadTransferee

theorem raftOwn_access_load_pendingConfIndex (l : Loc) (v : raft) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"pendingConfIndex"] ↦ v.pendingConfIndex') (l.[raft, go!"pendingConfIndex"] ↦ v.pendingConfIndex')
      (raftOwn l v) (raftOwn l v) := by
  raftOwn_access H_pendingConfIndex

theorem raftOwn_access_store_pendingConfIndex (l : Loc) (v : raft) (x : w64) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"pendingConfIndex"] ↦ v.pendingConfIndex') (l.[raft, go!"pendingConfIndex"] ↦ x)
      (raftOwn l v) (raftOwn l { v with pendingConfIndex' := x }) := by
  raftOwn_access H_pendingConfIndex

theorem raftOwn_access_load_disableConfChangeValidation (l : Loc) (v : raft) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"disableConfChangeValidation"] ↦ v.disableConfChangeValidation') (l.[raft, go!"disableConfChangeValidation"] ↦ v.disableConfChangeValidation')
      (raftOwn l v) (raftOwn l v) := by
  raftOwn_access H_disableConfChangeValidation

theorem raftOwn_access_load_uncommittedSize (l : Loc) (v : raft) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"uncommittedSize"] ↦ v.uncommittedSize') (l.[raft, go!"uncommittedSize"] ↦ v.uncommittedSize')
      (raftOwn l v) (raftOwn l v) := by
  raftOwn_access H_uncommittedSize

theorem raftOwn_access_store_uncommittedSize (l : Loc) (v : raft) (x : entryPayloadSize) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"uncommittedSize"] ↦ v.uncommittedSize') (l.[raft, go!"uncommittedSize"] ↦ x)
      (raftOwn l v) (raftOwn l { v with uncommittedSize' := x }) := by
  raftOwn_access H_uncommittedSize

theorem raftOwn_access_load_electionElapsed (l : Loc) (v : raft) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"electionElapsed"] ↦ v.electionElapsed') (l.[raft, go!"electionElapsed"] ↦ v.electionElapsed')
      (raftOwn l v) (raftOwn l v) := by
  raftOwn_access H_electionElapsed

theorem raftOwn_access_store_electionElapsed (l : Loc) (v : raft) (x : w64) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"electionElapsed"] ↦ v.electionElapsed') (l.[raft, go!"electionElapsed"] ↦ x)
      (raftOwn l v) (raftOwn l { v with electionElapsed' := x }) := by
  raftOwn_access H_electionElapsed

theorem raftOwn_access_load_heartbeatElapsed (l : Loc) (v : raft) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"heartbeatElapsed"] ↦ v.heartbeatElapsed') (l.[raft, go!"heartbeatElapsed"] ↦ v.heartbeatElapsed')
      (raftOwn l v) (raftOwn l v) := by
  raftOwn_access H_heartbeatElapsed

theorem raftOwn_access_store_heartbeatElapsed (l : Loc) (v : raft) (x : w64) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"heartbeatElapsed"] ↦ v.heartbeatElapsed') (l.[raft, go!"heartbeatElapsed"] ↦ x)
      (raftOwn l v) (raftOwn l { v with heartbeatElapsed' := x }) := by
  raftOwn_access H_heartbeatElapsed

theorem raftOwn_access_load_preVote (l : Loc) (v : raft) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"preVote"] ↦ v.preVote') (l.[raft, go!"preVote"] ↦ v.preVote')
      (raftOwn l v) (raftOwn l v) := by
  raftOwn_access H_preVote

theorem raftOwn_access_load_heartbeatTimeout (l : Loc) (v : raft) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"heartbeatTimeout"] ↦ v.heartbeatTimeout') (l.[raft, go!"heartbeatTimeout"] ↦ v.heartbeatTimeout')
      (raftOwn l v) (raftOwn l v) := by
  raftOwn_access H_heartbeatTimeout

theorem raftOwn_access_load_electionTimeout (l : Loc) (v : raft) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"electionTimeout"] ↦ v.electionTimeout') (l.[raft, go!"electionTimeout"] ↦ v.electionTimeout')
      (raftOwn l v) (raftOwn l v) := by
  raftOwn_access H_electionTimeout

theorem raftOwn_access_load_randomizedElectionTimeout (l : Loc) (v : raft) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"randomizedElectionTimeout"] ↦ v.randomizedElectionTimeout') (l.[raft, go!"randomizedElectionTimeout"] ↦ v.randomizedElectionTimeout')
      (raftOwn l v) (raftOwn l v) := by
  raftOwn_access H_randomizedElectionTimeout

theorem raftOwn_access_store_randomizedElectionTimeout (l : Loc) (v : raft) (x : w64) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"randomizedElectionTimeout"] ↦ v.randomizedElectionTimeout') (l.[raft, go!"randomizedElectionTimeout"] ↦ x)
      (raftOwn l v) (raftOwn l { v with randomizedElectionTimeout' := x }) := by
  raftOwn_access H_randomizedElectionTimeout

theorem raftOwn_access_load_disableProposalForwarding (l : Loc) (v : raft) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"disableProposalForwarding"] ↦ v.disableProposalForwarding') (l.[raft, go!"disableProposalForwarding"] ↦ v.disableProposalForwarding')
      (raftOwn l v) (raftOwn l v) := by
  raftOwn_access H_disableProposalForwarding

theorem raftOwn_access_load_tick (l : Loc) (v : raft) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"tick"] ↦ v.tick') (l.[raft, go!"tick"] ↦ v.tick')
      (raftOwn l v) (raftOwn l v) := by
  raftOwn_access H_tick

theorem raftOwn_access_store_tick (l : Loc) (v : raft) (x : GoFunc) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"tick"] ↦ v.tick') (l.[raft, go!"tick"] ↦ x)
      (raftOwn l v) (raftOwn l { v with tick' := x }) := by
  raftOwn_access H_tick

theorem raftOwn_access_load_step (l : Loc) (v : raft) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"step"] ↦ v.step') (l.[raft, go!"step"] ↦ v.step')
      (raftOwn l v) (raftOwn l v) := by
  raftOwn_access H_step

theorem raftOwn_access_store_step (l : Loc) (v : raft) (x : stepFunc) :
    AccessStrict (PROP := IProp GF) (l.[raft, go!"step"] ↦ v.step') (l.[raft, go!"step"] ↦ x)
      (raftOwn l v) (raftOwn l { v with step' := x }) := by
  raftOwn_access H_step

/-- What a new log state `ls'` must keep of `NGhost.unst` (2026-10-10): if some unstable
entry had not been handed out, some still has not (or a snapshot is pending). Every
change of the log but `acceptReady`'s (and `stableTo`'s, which `Step` takes only with
`unst` off) keeps it. And (2026-10-19, D21 M3) of the no-snapshot mode (`NGhost.ns`): the log's
boundary, its pending snapshot (none) and its storage, which only `restore` changes (excluded in
that mode). -/
def LogNsKeep (s : NState) (ls' : LogState) : Prop :=
  s.gh.ns = true → ls'.prev = s.logst.prev ∧ ls'.snap = s.logst.snap ∧
    ls'.storage = s.logst.storage ∧ uint.Z s.logst.committed ≤ uint.Z ls'.committed

/-- The ghost lower bounds' facts of the log (`ownRaftPhys`'s `Hgh_unst`): `NGhost.unst`'s and
(D22 S-d3a) `SnpOk`. -/
def GhLogOk (g : NGhost) (ls : LogState) : Prop :=
  (g.unst = true → nextUnstable ls ≠ [] ∨ ls.snap ≠ none) ∧ SnpOk g ls ∧
  -- (U8 v2) the log's storage names, mirrored (`NGhost.sn`)
  ls.sn = g.sn

def LogGhOk (s : NState) (ls' : LogState) : Prop :=
  GhLogOk s.gh ls' ∧ LogNsKeep s ls' ∧
  -- (D22 S-b′3, 2026-10-20) the storage, which the queued messages' certificates are of
  ls'.storage = s.logst.storage ∧ s.logst.ksn ⊆ ls'.ksn

theorem LogGhOk.of_fields {s : NState} {ls' : LogState} (H : LogGhOk s s.logst)
    (hu : ls'.uents = s.logst.uents) (hi : ls'.inprogress = s.logst.inprogress)
    (hp : ls'.prev.index' = s.logst.prev.index') (hs : ls'.sents.length = s.logst.sents.length)
    (hsn : ls'.snap = s.logst.snap) (hpv : ls'.prev = s.logst.prev := by rfl)
    (hst : ls'.storage = s.logst.storage := by rfl)
    (hcm : uint.Z s.logst.committed ≤ uint.Z ls'.committed := by exact Int.le_refl _)
    -- (D22 S-d3a) the fields `SnpOk` reads
    (hlt : ls'.lent = s.logst.lent := by rfl) (hsip : ls'.sip = s.logst.sip := by rfl)
    (hsat : ls'.sat = s.logst.sat := by rfl) (hk : ls'.ksn = s.logst.ksn := by rfl)
    -- (D22 S-d4 item 3) and those `SnpExt` reads
    (hx : SnpExt s.gh s.logst → SnpExt s.gh ls' := by exact fun h => h)
    (hsm : ls'.sn = s.logst.sn := by rfl)
    -- (raft-final phase 2) and the snapshot last handed out (`SnpSg`)
    (hsg : ls'.sg = s.logst.sg := by rfl) :
    LogGhOk s ls' := by
  refine ⟨⟨?_, H.1.2.1.of_fields hlt hsn hsip hsat hk hcm hx hsg, hsm.trans H.1.2.2⟩,
    fun _ => ⟨hpv, hsn, hst, hcm⟩, hst, hk ▸ List.Subset.refl _⟩
  have H := H.1.1
  unfold nextUnstable logOffset at *
  rw [hu, hi, hp, hs, hsn]; exact H

theorem LogGhOk.append {s : NState} (ents : List EntryM) (H : LogGhOk s s.logst) :
    LogGhOk s (logAppend s.logst ents) := by
  refine ⟨⟨?_, H.1.2.1.of_fields rfl rfl rfl rfl rfl (Int.le_refl _), H.1.2.2⟩,
    fun _ => ⟨rfl, rfl, rfl, Int.le_refl _⟩, rfl, List.Subset.refl _⟩
  intro h
  rcases H.1.1 h with H | H
  · left
    unfold nextUnstable logOffset logAppend at *
    simp only at *
    intro Hn
    apply H
    have Hk : (uint.Z s.logst.inprogress - (uint.Z s.logst.prev.index' +
        (s.logst.sents.length : Int) + 1)).toNat ≤ s.logst.uents.length := by
      rcases Nat.lt_or_ge s.logst.uents.length (uint.Z s.logst.inprogress -
          (uint.Z s.logst.prev.index' + (s.logst.sents.length : Int) + 1)).toNat with Hc | Hc
      · exact absurd (List.drop_eq_nil_of_le (Nat.le_of_lt Hc)) H
      · exact Hc
    rw [List.drop_append_of_le_length Hk] at Hn
    exact (List.append_eq_nil_iff.mp Hn).1
  · right; exact H

-- `nextUnstable_truncateAppend_ne` (`truncateAndAppend` of a non-empty batch at or below the end
-- of the log leaves the batch's entries still to be handed out) is in `LemmasRaftlogW.lean`
-- (ported early, stage R3, for `raftLog.maybeAppend`).

/-- A pending snapshot (`restore`): outside the no-snapshot mode. -/
theorem LogGhOk.of_snap {s : NState} {ls' : LogState} (h : ls'.snap ≠ none)
    (hns : s.gh.ns = false) (hsnp : SnpOk s.gh ls') (hsm : ls'.sn = s.gh.sn)
    (hst : ls'.storage = s.logst.storage := by rfl)
    (hks : s.logst.ksn ⊆ ls'.ksn := by first | exact List.Subset.refl _ | exact List.subset_append_left ..) : LogGhOk s ls' :=
  ⟨⟨fun _ => .inr h, hsnp, hsm⟩, fun h' => absurd (hns.symm.trans h') (by decide), hst, hks⟩

theorem LogGhOk.of_off {s : NState} {ls' : LogState} (h : s.gh.unst = false)
    (hns : LogNsKeep s ls') (hsnp : SnpOk s.gh ls') (hsm : ls'.sn = s.gh.sn)
    (hst : ls'.storage = s.logst.storage := by rfl)
    (hks : s.logst.ksn ⊆ ls'.ksn := by exact List.Subset.refl _) :
    LogGhOk s ls' := ⟨⟨fun h' => absurd (h.symm.trans h') (by decide), hsnp, hsm⟩, hns, hst, hks⟩

/-- (D21 M3) The no-snapshot mode's facts of the log (`ownRaftPhys`'s `Hnsl`): no pending snapshot,
the boundary at most `1`, the commit index at least `1` (the bootstrap log's, committed); and of
the outbox: no `MsgSnap` (what a `Ready` hands out, `isRaftMsg`). -/
def LogNsOk (s : NState) : Prop :=
  s.gh.ns = true → s.logst.snap = none ∧ uint.Z s.logst.prev.index' ≤ 1 ∧
    1 ≤ uint.Z s.logst.committed ∧ ∀ m ∈ s.outbox, m.ty ≠ .snap

theorem LogNsOk.of_ghOk {s : NState} {ls' : LogState} (H : LogNsOk s) (Hg : LogGhOk s ls') :
    LogNsOk { s with logst := ls' } := by
  intro h
  obtain ⟨h1, h2, -, h5⟩ := Hg.2.1 h
  obtain ⟨h3, h4, h6, h7⟩ := H h
  show ls'.snap = none ∧ uint.Z ls'.prev.index' ≤ 1 ∧ 1 ≤ uint.Z ls'.committed ∧
    ∀ m ∈ s.outbox, m.ty ≠ .snap
  rw [h1, h2]; exact ⟨h3, h4, by omega, h7⟩

/-- The outbox changed to `o`, every message of which is the old outbox's or no snapshot. -/
theorem LogNsOk.of_outbox {s : NState} (o : List Msg) (H : LogNsOk s)
    (Ho : s.gh.ns = true → ∀ m ∈ o, m ∈ s.outbox ∨ m.ty ≠ .snap) :
    LogNsOk { s with outbox := o } := by
  intro h
  obtain ⟨h3, h4, h6, h7⟩ := H h
  refine ⟨h3, h4, h6, fun m hm => ?_⟩
  rcases Ho h m hm with hm' | hm'
  · exact h7 m hm'
  · exact hm'

theorem LogNsOk.off {s : NState} (h : s.gh.ns = false) : LogNsOk s :=
  fun h' => absurd (h.symm.trans h') (by decide)

/-- (auth-lease S4, 2026-11-16) **The storage `st` is never compacted past `k`** (persistent): from
the contract's justification (`isStorageP`'s `Hbound`) in the cluster's no-snapshot mode
(`storBnd`'s clause), under an update at `⊤` as the contract's. -/
def storCapF (st : Storage) (k : Nat) : IProp GF :=
  iprop(□ ∀ c : Nat, storCompacted st c ={⊤}=∗ ⌜c ≤ k⌝)

instance storCapF_persistent (st : Storage) (k : Nat) : Persistent (storCapF (GF := GF) st k) := by
  unfold storCapF; infer_instance

/-- (D21 M3, 2026-10-19; U8 v2, 2026-10-29, off at raft's level; auth-lease S4, 2026-11-16, revived)
**The no-snapshot mode's cap of the storage** (`ownRaftPhys`'s `Hnscap`, at the mode `ns`): outside
the mode nothing, in it the storage never compacted past index `1` (`storCapF`), so that a leader in
the mode never falls back to a snapshot (`maybeSendAppend`: its peers' `Next` at least `2`, `PrLo`).
Set with the mode (`ownRaftPhysC_set_ns`), from the storage contract's justification. -/
def NsCap (ns : Bool) (st : Storage) : IProp GF := iprop(⌜ns = false⌝ ∨ storCapF st 1)

instance NsCap_persistent (ns : Bool) (st : Storage) : Persistent (NsCap (GF := GF) ns st) := by
  unfold NsCap; infer_instance

theorem NsCap.off (st : Storage) : ⊢ NsCap (GF := GF) false st := by
  unfold NsCap; ileft; ipureintro; rfl

/-- In the mode, the storage is compacted at most to `1` (`storPast`'s bound). -/
theorem NsCap.past_le (st : Storage) (m : Int) :
    ⊢ NsCap (GF := GF) true st -∗ storPast st m ={⊤}=∗ ⌜m ≤ 1⌝ := by
  iintro #Hc #Hp
  iunfold NsCap at Hc
  icases Hc with (%Hf | #Hc)
  · cases Hf
  iunfold storPast at Hp
  icases Hp with ⟨%n, %hn, #Hn⟩
  iunfold storCut at Hn
  iunfold storCapF at Hc
  imod Hc $$ %n.toNat Hn with %h
  imodintro
  ipureintro; omega

/-- A log change that keeps `LogNsKeep` keeps the storage in the no-snapshot mode. -/
theorem NsCap.of_keep {s : NState} {ls' : LogState} (Hg : LogNsKeep s ls') :
    NsCap (GF := GF) s.gh.ns s.logst.storage ⊢ NsCap s.gh.ns ls'.storage := by
  cases h : s.gh.ns
  · unfold NsCap; iintro _; ileft; ipureintro; rfl
  · rw [(Hg h).2.2.1]

theorem LogNsOk.of_ghOk' {s s' : NState} {ls' : LogState} (H : LogNsOk s) (Hg : LogNsKeep s ls')
    (hg : s'.gh.ns = s.gh.ns) (hl : s'.logst = ls') (ho : ∀ m ∈ s'.outbox, m ∈ s.outbox) :
    LogNsOk s' := by
  intro h
  rw [hg] at h
  obtain ⟨h1, h2, -, h5⟩ := Hg h
  obtain ⟨h3, h4, h6, h7⟩ := H h
  rw [hl, h1, h2]; exact ⟨h3, h4, by omega, fun m hm => h7 m (ho m hm)⟩

/-- (D22 S-b′3, 2026-10-20; U8 v2, 2026-10-29) Where a queued message's certificate comes from: none
is needed but a `MsgSnap`'s, whose snapshot is the storage's, valid (`svCert`), or one the node
received, certified (`ksnCert`), as the node's storage names `sn` pin them: `raft.send`'s `MsgSnap`
takes it (`maybeSendSnapshot` has it from `raftLog.snapshot`). A `Ready` turns it into the
message's `raftSnapCertD` (`storCertOk`), which the network carries (`isMessageC`). Until U8 v2:
the storage's registry (`storCert`). -/
def tsSrc (sn : StorNames) (ty : w32) (snap : Option SnapshotM) (known : SnapTrip → Prop := fun _ => True) : IProp GF :=
  iprop(⌜ty ≠ MsgSnap⌝ ∨ ∃ sv : SnapshotM, ⌜snap = some sv⌝ ∗
    (svCert sn sv ∨ (ksnCert sn (snapTrip sv sv.Metadata'.ConfState'.lists) ∗ ⌜known (snapTrip sv sv.Metadata'.ConfState'.lists)⌝)))

instance tsSrc_pers (sn : StorNames) (ty : w32) (snap : Option SnapshotM) (known : SnapTrip → Prop) :
    Persistent (tsSrc (GF := GF) sn ty snap known) := by
  unfold tsSrc; infer_instance

/-- A message other than a `MsgSnap` needs none. -/
theorem tsSrc_ne (sn : StorNames) (ty : w32) (snap : Option SnapshotM) (h : ty ≠ MsgSnap) {known : SnapTrip → Prop} :
    ⊢ tsSrc (GF := GF) sn ty snap known := by
  unfold tsSrc; ileft; ipureintro; exact h

/-- ... and a `MsgSnap`'s, from its snapshot's validity ... -/
theorem tsSrc_snap (sn : StorNames) (ty : w32) (sv : SnapshotM) {known : SnapTrip → Prop} :
    ⊢ svCert (GF := GF) sn sv -∗ tsSrc sn ty (some sv) known := by
  unfold tsSrc; iintro #H; iright; iexists sv; isplitr; · ipureintro; rfl
  ileft; iexact H

/-- ... or its certificate as received. -/
theorem tsSrc_ksn (sn : StorNames) (ty : w32) (sv : SnapshotM) (known : SnapTrip → Prop)
    (hk : known (snapTrip sv sv.Metadata'.ConfState'.lists)) :
    ⊢ ksnCert (GF := GF) sn (snapTrip sv sv.Metadata'.ConfState'.lists) -∗ tsSrc sn ty (some sv) known := by
  unfold tsSrc; iintro #H; iright; iexists sv; isplitr; · ipureintro; rfl
  iright; iframe H; ipureintro; exact hk

/-- (U8 v2, 2026-10-29) What a received message's certificate is, as the node holds it: none is needed
but a `MsgSnap`'s, whose snapshot's certificate `raft.Step` pinned (`ksnCert`, from the message's
`raftSnapCertD`, `storCertOk`): what `handleSnapshot` restores with. -/
def rcvSrc (sn : StorNames) (ty : w32) (snap : Option SnapshotM) : IProp GF :=
  iprop(⌜ty ≠ MsgSnap⌝ ∨ ∃ sv : SnapshotM, ⌜snap = some sv⌝ ∗
    ksnCert sn (snapTrip sv sv.Metadata'.ConfState'.lists))

instance rcvSrc_pers (sn : StorNames) (ty : w32) (snap : Option SnapshotM) :
    Persistent (rcvSrc (GF := GF) sn ty snap) := by
  unfold rcvSrc; infer_instance

theorem rcvSrc_ne (sn : StorNames) (ty : w32) (snap : Option SnapshotM) (h : ty ≠ MsgSnap) :
    ⊢ rcvSrc (GF := GF) sn ty snap := by
  unfold rcvSrc; ileft; ipureintro; exact h

theorem rcvSrc_snap (sn : StorNames) (ty : w32) (sv : SnapshotM) :
    ⊢ ksnCert (GF := GF) sn (snapTrip sv sv.Metadata'.ConfState'.lists) -∗ rcvSrc sn ty (some sv) := by
  unfold rcvSrc; iintro #H; iright; iexists sv; iframe H; ipureintro; rfl

/-- A queued message's. -/
def qSrc (st : StorNames) (q : QMsg) (known : SnapTrip → Prop := fun _ => True) : IProp GF := tsSrc st q.st.msg.Type' q.st.snap known

instance qSrc_pers (st : StorNames) (q : QMsg) (known : SnapTrip → Prop) : Persistent (qSrc (GF := GF) st q known) := by
  unfold qSrc; infer_instance

/-- Every queued message's (`ownRaftPhys`'s `Hscert`). -/
def qSrcs (st : StorNames) (l : List QMsg) (known : SnapTrip → Prop := fun _ => True) : IProp GF := iprop([∗list] q ∈ l, qSrc st q known)

instance qSrcs_pers (st : StorNames) (l : List QMsg) (known : SnapTrip → Prop) : Persistent (qSrcs (GF := GF) st l known) := by
  unfold qSrcs; infer_instance

theorem qSrcs_nil (st : StorNames) {known : SnapTrip → Prop} : ⊢ qSrcs (GF := GF) st [] known := by
  unfold qSrcs; iapply (BigSepL.bigSepL_nil (Φ := fun _ q => qSrc (GF := GF) st q known)).2; iempintro

theorem qSrcs_app (st : StorNames) (l1 l2 : List QMsg) (known : SnapTrip → Prop := fun _ => True) :
    qSrcs (GF := GF) st (l1 ++ l2) known ⊣⊢ qSrcs st l1 known ∗ qSrcs st l2 known := by
  unfold qSrcs; exact BigSepL.bigSepL_append

/-- A sub-list's (the queues a `Ready` leaves). -/
theorem qSrcs_sub (st : StorNames) (l l' : List QMsg) (h : ∀ q ∈ l', q ∈ l) (known : SnapTrip → Prop := fun _ => True) :
    qSrcs (GF := GF) st l known ⊢ qSrcs st l' known := by
  unfold qSrcs
  have H1 : (iprop(□ ([∗list] q ∈ l, qSrc (GF := GF) st q known)) : IProp GF) ⊢
      [∗list] q ∈ l', qSrc st q known :=
    BigSepL.bigSepL_intro (fun _ q hq => by
      iintro #H
      ihave ⟨#Hq, -⟩ := BigSepL.bigSepL_mem_acc (h q (List.mem_of_getElem? hq)) $$ H
      iexact Hq)
  iintro #H
  iapply H1
  iexact H

theorem qSrc_of_ne (st : StorNames) (q : QMsg) (h : q.st.msg.Type' ≠ MsgSnap) {known : SnapTrip → Prop} :
    ⊢ qSrc (GF := GF) st q known := tsSrc_ne st _ _ h

/-- An outbox keeps its restore certificates when the log extends its restore history. -/
theorem qSrcs_mono (st : StorNames) (ms : List QMsg) (a b : SnapTrip → Prop)
    (h : ∀ k, a k → b k) : qSrcs (GF := GF) st ms a ⊢ qSrcs st ms b := by
  unfold qSrcs
  apply BigSepL.bigSepL_mono
  intro i q _
  unfold qSrc tsSrc
  iintro H
  icases H with (%hn | ⟨%sv, %he, H⟩)
  · ileft; ipureintro; exact hn
  iright; iexists sv
  isplitr
  · ipureintro; exact he
  icases H with (H | ⟨H, %hk⟩)
  · ileft; iexact H
  · iright; iframe H; ipureintro; exact h _ hk

/-- (2026-12-01, #66 T2 (A)) **F2 of one peer**: its append response at the term recorded, or its
`PrAk` at a floor `c` the storage is compacted past (`storPast`): what `maybeSendAppend` reads, with
`raftLog.term`'s post at `k := c`, to put the floor at most `Next` once `term(Next - 1)` succeeds.
Persistent. -/
def prAkV (s : NState) (v : w64) (p : Progress) : IProp GF :=
  iprop(∃ c : Int, storPast s.logst.storage c ∗ ⌜PrAk c s v p⌝)

instance prAkV_pers (s : NState) (v : w64) (p : Progress) : Persistent (prAkV (GF := GF) s v p) := by
  unfold prAkV; infer_instance

/-- (2026-12-01, #66 T2 (A)) **F2**: every tracked peer of a leader stepping as one, but itself (`s.lead`
there: `HldOk`), has `prAkV`. A conjunct of `ownRaftPhys` (`"#Hf2"`); each peer its own floor. -/
def prAkW (s : NState) : IProp GF :=
  iprop(□ ∀ (v : w64) (p : Progress), ⌜s.role = .leader ∧ s.stepfn = stepFuncOf .leader ∧
    s.prvals !! v = some p ∧ v ≠ s.lead⌝ -∗ prAkV s v p)

instance prAkW_pers (s : NState) : Persistent (prAkW (GF := GF) s) := by
  unfold prAkW; infer_instance

/-- A peer's `prAkV` at the recorded case, or at floor `0`. -/
theorem prAkV_of_pure (s : NState) (v : w64) (p : Progress) (H : PrAk 0 s v p) :
    ⊢ prAkV (GF := GF) s v p := by
  unfold prAkV
  iexists 0
  isplitr
  · iapply storPast_zero
  ipureintro; exact H

/-- `prAkV` transported along a pure transfer at every floor, the storage unchanged. -/
theorem prAkV_transfer (s s' : NState) (v v' : w64) (p p' : Progress)
    (hst : s'.logst.storage = s.logst.storage) (h : ∀ c, PrAk c s v p → PrAk c s' v' p') :
    prAkV (GF := GF) s v p ⊢ prAkV s' v' p' := by
  unfold prAkV
  iintro ⟨%c, #Hc, %H⟩
  iexists c
  rw [hst]
  iframe Hc
  ipureintro; exact h c H

/-- `prAkV` at a higher floor the storage is compacted past. -/
theorem prAkV_raise (s : NState) (v : w64) (p p' : Progress) (n : Int)
    (h : ∀ c, PrAk c s v p → PrAk (max c n) s v p') :
    prAkV (GF := GF) s v p ⊢ storPast s.logst.storage n -∗ prAkV s v p' := by
  unfold prAkV
  iintro ⟨%c, #Hc, %H⟩ #Hn
  iexists (max c n)
  isplitr
  · by_cases hle : c ≤ n
    · rw [Int.max_eq_right hle]; iexact Hn
    · rw [Int.max_eq_left (by omega)]; iexact Hc
  ipureintro; exact h c H

/-- `prAkW` with nothing to say: not a leader stepping as one. -/
theorem prAkW_vacuous (s : NState) (h : s.role = .leader → s.stepfn = stepFuncOf .leader → False) :
    ⊢ prAkW (GF := GF) s := by
  unfold prAkW
  iintro !> %v %p %Hg
  exact absurd (h Hg.1 Hg.2.1) id

theorem prAkW_not_leader (s : NState) (h : s.role ≠ .leader) : ⊢ prAkW (GF := GF) s :=
  prAkW_vacuous s (fun hl _ => h hl)

/-- One peer's `prAkV`, at a leader stepping as one. -/
theorem prAkW_lookup (s : NState) (v : w64) (p : Progress)
    (Hg : s.role = .leader ∧ s.stepfn = stepFuncOf .leader ∧ s.prvals !! v = some p ∧ v ≠ s.lead) :
    prAkW (GF := GF) s ⊢ prAkV s v p := by
  unfold prAkW
  iintro #H
  iapply H
  ipureintro; exact Hg

/-- **`prAkW` transported**: every guarded peer of the new state is a guarded peer of the old one, its
`PrAk` transferred at every floor; the storage unchanged. -/
theorem prAkW_transfer (s s' : NState)
    (h : ∀ v p', s'.role = .leader → s'.stepfn = stepFuncOf .leader → s'.prvals !! v = some p' →
      v ≠ s'.lead → s'.logst.storage = s.logst.storage ∧
        ∃ p, s.role = .leader ∧ s.stepfn = stepFuncOf .leader ∧ s.prvals !! v = some p ∧
        v ≠ s.lead ∧ ∀ c, PrAk c s v p → PrAk c s' v p') :
    prAkW (GF := GF) s ⊢ prAkW s' := by
  unfold prAkW
  iintro #H
  iintro !> %v %p' %Hg
  obtain ⟨hst, p, h1, h2, h3, h4, h5⟩ := h v p' Hg.1 Hg.2.1 Hg.2.2.1 Hg.2.2.2
  ihave #Hv := H $$ %v %p %(⟨h1, h2, h3, h4⟩ : _ ∧ _ ∧ _ ∧ _)
  iapply prAkV_transfer s s' v v p p' hst h5 $$ Hv

/-- `prAkW` along a change of fields `PrAk` and the guards do not read (or read the same). -/
theorem prAkW_congr (s s' : NState) (hst : s'.logst.storage = s.logst.storage)
    (hr : s'.role = s.role) (hf : s'.stepfn = s.stepfn) (hp : s'.prvals = s.prvals) (hd : s'.lead = s.lead)
    (hl : s'.logst = s.logst) (ht : s'.term = s.term) (ha : s'.gh.ak = s.gh.ak) :
    prAkW (GF := GF) s ⊢ prAkW s' := by
  apply prAkW_transfer s s'
  intro v p' h1 h2 h3 h4
  rw [hr] at h1; rw [hf] at h2; rw [hp] at h3; rw [hd] at h4
  exact ⟨hst, p', h1, h2, h3, h4, fun c H => H.congr hl ht ha⟩

/-- `prAkW` with one peer's `Progress` written: the new value's `prAkV` given (at a leader stepping as
one, the peer not the node). -/
theorem prAkW_insert (s : NState) (k : w64) (p' : Progress) :
    prAkW (GF := GF) s ⊢
      □ (⌜s.role = .leader ∧ s.stepfn = stepFuncOf .leader ∧ k ≠ s.lead⌝ -∗ prAkV s k p') -∗
      prAkW { s with prvals := <[k := p']> s.prvals } := by
  iintro #H #Hk
  unfold prAkW
  iintro !> %v %p %Hg
  obtain ⟨h1, h2, h3, h4⟩ := Hg
  simp only at h1 h2 h3 h4
  by_cases hkv : k = v
  · subst hkv
    rw [GMap.lookup_insert_eq] at h3; cases h3
    ihave #Hv := Hk $$ %(⟨h1, h2, h4⟩ : _ ∧ _ ∧ _)
    iapply prAkV_transfer s { s with prvals := <[k := p']> s.prvals } k k p' p' rfl
      (fun c H => H.congr rfl rfl rfl) $$ Hv
  · rw [GMap.lookup_insert_ne _ _ hkv] at h3
    ihave #Hv := H $$ %v %p %(⟨h1, h2, h3, h4⟩ : _ ∧ _ ∧ _ ∧ _)
    iapply prAkV_transfer s { s with prvals := <[k := p']> s.prvals } v v p p rfl
      (fun c H => H.congr rfl rfl rfl) $$ Hv

/-- `prAkW` across a reconfiguration's new progress map (`PrKept`): a kept peer's fields are its old
ones (the same floor), a new one (`initProgress`: `Next = max(lastIndex, 1)`) is within the log's last
entry, of the leader's term (`LastTermOk`), at floor `0`. -/
theorem prAkW_prKept (s : NState) (prs : GMap w64 Loc) (pvs : GMap w64 Progress)
    (H : PrKept s.prvals pvs (logLast s.logst)) (Hnw : LogNoWrap s.logst)
    (Hlast : s.role = .leader → LastTermOk s.logst s.term) :
    prAkW (GF := GF) s ⊢ prAkW { s with progress := prs, prvals := pvs } := by
  iintro #H0
  unfold prAkW
  iintro !> %v %p %Hg
  obtain ⟨h1, h2, h3, h4⟩ := Hg
  simp only at h1 h2 h3 h4
  rcases H v p h3 with ⟨p0, Hp0, hm, hn, -, hst, -⟩ | ⟨-, hn, -, hst⟩
  · ihave #Hv := H0 $$ %v %p0 %(⟨h1, h2, Hp0, h4⟩ : _ ∧ _ ∧ _ ∧ _)
    iapply prAkV_transfer s { s with progress := prs, prvals := pvs } v v p0 p rfl
      (fun c Hc => (Hc.fields hn hm hst).congr rfl rfl rfl) $$ Hv
  · iapply prAkV_of_pure { s with progress := prs, prvals := pvs } v p
    refine .inr ⟨TermFromL.of_last Hnw (Hlast h1) (by simp only at hn ⊢; omega), fun hs => ?_, fun hs => ?_⟩ <;>
      (rw [hst] at hs; cases hs)

/-- `prAkW` with the log changed at a leader stepping as one (`TermsKept`: the terms kept or the
leader's, the floor not lower), the storage unchanged. -/
theorem prAkW_log (s : NState) (ls' : LogState)
    (hk : s.role = .leader → s.stepfn = stepFuncOf .leader → TermsKept s.term s.logst ls') :
    prAkW (GF := GF) s ⊢ prAkW { s with logst := ls' } := by
  apply prAkW_transfer s _
  intro v p' h1 h2 h3 h4
  exact ⟨(hk h1 h2).2.2.2, p', h1, h2, h3, h4, fun c H => H.kept (hk h1 h2)⟩

/-- Rocq `own_raft_phys_def`: the body of `ownRaftPhys` (see the file header), over any
tracker predicate `T` and voter set `V` (2026-10-13, reconfiguration stage A1):
`ownRaftPhysCV c c.voters` is it at `ownTrackerC c` and `c.voters`. -/
private def ownRaftPhysG (T : tracker.ProgressTracker → Trk → IProp GF)
    (L : Loc → LogState → IProp GF) (V : GSet w64)
    (r : Loc) (id : w64) (s : NState) : IProp GF :=
  iprop(∃ (rv : raft) (msgs msgsAA : List QMsg) (lok : GoInterfaceOk),
  -- the struct, `id` and `logger` shared (2026-10-10, `raftOwn`)
  "Hr" ∷ raftOwn r rv ∗

  -- the abstraction relation
  "%Hid" ∷ ⌜rv.id' = id⌝ ∗
  "%Hterm" ∷ ⌜rv.Term' = s.term⌝ ∗
  "%Hvote" ∷ ⌜rv.Vote' = s.vote⌝ ∗
  "%Hlead" ∷ ⌜rv.lead' = s.lead⌝ ∗
  "%Hstate" ∷ ⌜rv.state' = stateW64 s.role⌝ ∗
  -- `r.step`. Not a function of the role: `becomeFollower` assigns it before `reset`
  -- runs, and `newRaft` starts with it nil. That the two agree is `NStateWf`, which
  -- `Step` carries.
  "%Hstepfn" ∷ ⌜rv.step' = s.stepfn⌝ ∗
  -- `r.tick`, once a `becomeX` set it (2026-10-09): one of the two tick functions
  -- (`TickFnOk`), not tied to the role (`becomeFollower` assigns it after `reset`)
  "%Htick" ∷ ⌜s.ticking = true → TickFnOk r rv.tick'⌝ ∗

  -- the vote tally, the progress map and the rest of the heap the tracker points at.
  -- The tracker's own bytes are covered by `Hr` above, since `trk` is embedded by
  -- value; this is only what hangs off it. Indexed by `s.progress` and `s.prvals`:
  -- that is what lets a proof know *which* `Progress` a peer has, and what it holds,
  -- after a call it made with the struct sealed. (Until 2026-09-29 the values were
  -- existential, and a proof that needed one across a call took the tracker out of
  -- the predicate on loan, `nstate.lent`.) (From 2026-09-22 to 2026-09-23 a second,
  -- persistent copy of the progress map's points-to sat here, beside the one inside
  -- `ownTracker`; indexing `ownTracker` by the map made it redundant.)
  "Htrk" ∷ T rv.trk' ⟨s.votes, s.progress, s.prvals⟩ ∗

  -- the log, at the state `s` records (`NState.logst`). Never on loan: what
  -- `raftLog.slice` returns is read-only and the caller's for good. (Until 2026-09-28
  -- the log's state was quantified here, and the log went on loan with the tracker;
  -- until 2026-09-29 a slice `raftLog.slice` lent out was recorded in `logst.page`.)
  "%Hlogp" ∷ ⌜rv.raftLog' = s.log⌝ ∗
  -- (D22 S-d2) `L` is `ownRaftLog`, or `ownRaftLogW` in the acknowledgement's windows
  -- (`ownRaftPhysCVW`)
  "Hlog" ∷ L rv.raftLog' s.logst ∗

  -- outgoing messages. `send` routes vote/append *responses* to `msgsAfterAppend`
  -- and everything else to `msgs`; the model has a single outbox, so the
  -- abstraction is of the two together.
  --
  -- Two deliberate choices here. `filterMap` (Rocq `omap`): a message type the model
  -- does not describe (notably the `MsgAppResp` that `appendEntry` queues) simply
  -- drops out, rather than making the abstract outbox undefined. `≡ₚ`: appending to
  -- `msgs` does not append to the concatenation when `msgsAA` is non-empty, so
  -- equality would not survive a `send`; permutation is also all the model needs,
  -- since it cares which messages are out and not in what order.
  "Hmsgs" ∷ rv.msgs' ↦* msgs.map QMsg.loc ∗
  "Hmsgs_cap" ∷ ownSliceCap Loc rv.msgs' (DFrac.own 1) ∗
  "HmsgsAA" ∷ rv.msgsAfterAppend' ↦* msgsAA.map QMsg.loc ∗
  "HmsgsAA_cap" ∷ ownSliceCap Loc rv.msgsAfterAppend' (DFrac.own 1) ∗
  "Houtbox" ∷ outboxRel s.gh.sn.sz s.outbox msgs msgsAA ∗
  -- what `send` puts in `msgsAfterAppend` (2026-10-10): responses from the node, the
  -- self-addressed ones steppable by `RawNode.Advance` (`AAMsgOk`); (2026-11-01, durability stage
  -- II (m)) and none in `msgs` self-addressed (`QOk`)
  "%HmsgsAA_ok" ∷ ⌜QOk id s.term msgs msgsAA⌝ ∗
  -- the queued messages' terms (2026-10-10): at most the node's or the term ceiling
  "%Hout_term" ∷ ⌜∀ m ∈ msgs ++ msgsAA, OutTermOk s.term s.gh.tc m.st.msg⌝ ∗
  -- the ghost lower bounds for `node.go` (2026-10-10, `NGhost`)
  "%Hgh_out" ∷ ⌜s.gh.outlb ≤ msgs.length + msgsAA.length⌝ ∗
  -- (D22 S-d3a) and what the log keeps of the snapshot the last `Ready` handed out (`GhLogOk`)
  "%Hgh_unst" ∷ ⌜GhLogOk s.gh s.logst⌝ ∗
  -- only a voter leaves the follower role (2026-10-13, reconfiguration stage L): a learner
  -- never campaigns (`promotable`), so the role stores of `becomeCandidate`,
  -- `becomePreCandidate` and `becomeLeader` (`raft.wp_store_stateC`) are at a voter; (2026-10-25,
  -- T-M M2c) a candidate or pre-candidate is one, a leader need not be: removed without
  -- `StepDownOnRemoval` it stays leader outside the configuration (`switchToConfig`)
  "%Hvoter" ∷ ⌜s.role ≠ .follower → s.role ≠ .leader → id ∈ V⌝ ∗
  -- the leader's progress bound (2026-10-16, stage R8a, D11): every tracked peer's `Next` within
  -- `[1, lastIndex + 1]`, its `Match` and pending snapshot at most `lastIndex` (`PrvalsOk`,
  -- `Defs.lean`); vacuous at a non-leader
  "%Hprok" ∷ ⌜PrvalsOk s⌝ ∗
  -- (2026-10-19, D21 M3) the no-snapshot mode (`NGhost.ns`): no pending snapshot and the log's
  -- boundary at most `1` (`LogNsOk`), the storage never compacted past `1` (`NsCap`)
  "%Hnsl" ∷ ⌜LogNsOk s⌝ ∗
  "#Hnscap" ∷ NsCap s.gh.ns s.logst.storage ∗
  -- (D22 S-b′3, 2026-10-20) the queued messages' certificates' source (`qSrc`)
  "#Hscert" ∷ qSrcs s.gh.sn (msgs ++ msgsAA) (· ∈ s.logst.ksn) ∗
  -- (raft-final, 2026-10-29, U7) the queued messages' shapes, the stamped transfer requests
  -- recorded, a leader or candidate past term `0` (`XfOk`; until then the modes' facts, D21 M2r)
  "%Hxf" ∷ ⌜XfOk id s (msgs ++ msgsAA)⌝ ∗
  -- (2026-11-09, trace-check Q8 stage 1 slice 5) the messages `send` has just queued are queued
  -- (`NGhost.lq`, `LqOk`): what lends `send`'s message to its trace hook
  "%Hlq" ∷ ⌜LqOk s.gh.lq msgs msgsAA⌝ ∗
  -- (2026-11-30, #66 tier 2, T2 stage 2: F2) a leader stepping as one leads itself (`HldOk`): what
  -- makes `PrvalsOk`'s exemption `v = s.lead` the node itself
  "%Hhld" ∷ ⌜HldOk id s ∧ (s.role = .preCandidate → s.lead ≠ id)⌝ ∗
  -- (2026-12-01, #66 T2 (A): F2) each peer of a leader stepping as one, but itself, recorded or within
  -- its storage-backed floor (`prAkW`)
  "#Hf2" ∷ prAkW s ∗

  -- `r.preVote`, recorded (since 2026-10-04; until then a scope conjunct pinned it to
  -- `false`). Never written after `newRaft`.
  -- (2026-10-14, reconfiguration stage B7 part 2) and a pre-candidate has pre-vote on: only
  -- `campaign(campaignPreElection)` makes one, which `hup` calls only when `r.preVote`
  -- (`raft.wp_store_stateC`'s premise); so with pre-vote off there is no pre-candidate
  "%Hprevote" ∷ ⌜rv.preVote' = s.prevote ∧ (s.role = .preCandidate → s.prevote = true)⌝ ∗

  -- scope assumptions
  -- `Config.DisableProposalForwarding` is `false` (`newRaft`'s premise): a follower
  -- forwards a proposal to the leader it knows. Never written after `newRaft`. Added
  -- 2026-10-02.
  "%HpropForward" ∷ ⌜rv.disableProposalForwarding' = false⌝ ∗
  -- (out_size C3) `Config.MaxSizePerMsg` at most `entsCutMax` in a sized node (the starters'
  -- premise): `maybeSendAppend`'s `MsgApp` entries are cut at it. Never written after `newRaft`.
  "%Hmms" ∷ ⌜s.gh.sn.sz = true → uint.nat rv.maxMsgSize' ≤ entsCutMax⌝ ∗
  -- `Config.DisableConfChangeValidation` is `false` (`newRaft`'s premise, 2026-10-13):
  -- `stepLeader` refuses a conf change while one is pending or the configuration is not
  -- as the change expects. Never written after `newRaft`.
  "%HnoCCV" ∷ ⌜rv.disableConfChangeValidation' = false⌝ ∗
  -- `r.checkQuorum` (2026-10-17; until then a scope conjunct pinned it to `false`), recorded
  "%HnoCheckQuorum" ∷ ⌜rv.checkQuorum' = s.cq⌝ ∗
  -- `r.isLearner` (2026-10-13; until then a scope conjunct pinned it to `false`), recorded
  "%HnoLearner" ∷ ⌜rv.isLearner' = s.isLearner⌝ ∗
  -- `r.leadTransferee` (2026-10-13; until then a scope conjunct pinned it to `0`): never
  -- the node itself (`MsgTransferLeader` to self is ignored), so a `MsgTimeoutNow` to it
  -- is never self-addressed
  "%HnoTransfer" ∷ ⌜rv.leadTransferee' = s.lt ∧ s.lt ≠ id⌝ ∗
  -- `r.pendingConfIndex` (2026-10-13, reconfiguration stage D), recorded
  "%Hpci" ∷ ⌜rv.pendingConfIndex' = s.pci⌝ ∗
  -- `r.stepDownOnRemoval` (2026-10-13, reconfiguration stage A2), recorded
  "%Hsdr" ∷ ⌜rv.stepDownOnRemoval' = s.sdr⌝ ∗
  "%Hid_nz" ∷ ⌜id ≠ W64 0⌝ ∗
  -- `Config.validate` requires `ElectionTick > HeartbeatTick > 0` and `newRaft`
  -- copies it, so this is an invariant of every struct raft builds. It is needed
  -- because `resetRandomizedElectionTimeout` passes the field to `crypto/rand.Int`,
  -- which panics on a non-positive bound -- see
  -- `spec_raft__resetRandomizedElectionTimeout.v`. Never written on the election path.
  -- Added 2026-09-20.
  "%HelectionTimeout" ∷ ⌜0 < sint.Z rv.electionTimeout'⌝ ∗

  -- logging, tracing, and everything else
  "%Hlok" ∷ ⌜rv.logger' = interface.ok lok⌝ ∗
  -- (2026-11-08) the trace logger's contract (`TraceLoggerOk`, `InvLogger.lean`); (2026-11-09, Q8
  -- stage 0) at the node's trace mode `s.gh.tr` (`TraceLoggerOkS`: nil when untraced)
  "%Htl" ∷ ⌜TraceLoggerOkS s.gh.tr rv.traceLogger'⌝ ∗
  "#Hlogger" ∷ isLogger lok ∗
  "Hmisc" ∷ ownRaftMisc s.gh.sn.sz rv.readStates' rv.readOnly' rv.pendingReadIndexMessages' s.rd)

/-! ### At any configuration (2026-10-13, reconfiguration stage A1)

`ownRaftPhysCV c c.voters r id s` is `ownRaftPhys` with the tracker at the configuration `c : CfgM`
(`ownTrackerC c`, `InvTrackerC.lean`: joint, with learners and staged learners, `AutoLeave`)
and the voter set of `Hvoter` the voters of both halves (`c.voters`). Sealed the same way.
`ownRaftPhys cfg` is the special case at `CfgM.simple cfg (domSet s.progress \ cfg)`
(`ownRaftPhys_toC`, `ownRaftPhysC_toPhys`, below the accessors), so every spec stated on
`ownRaftPhys` keeps its statement; a function whose behaviour depends on the configuration
gets a spec on `ownRaftPhysC` (stage A2). Accessors so far: `ownRaftPhysC_tracker`,
`ownRaftPhysCV_reconfig`, `ownRaftPhysC_voter`; the field
lemmas are `ownRaftPhys`'s (through the equivalence when the configuration is simple; at a
joint one they are to be restated, A2). -/

/-- Physical ownership of the raft struct at the configuration `c`, with `Hvoter`'s set `V`
(2026-10-13, reconfiguration stage A2): `ownRaftPhysCV c c.voters` is it at `V = c.voters`. Another `V`
is for the one moment a struct is out of step with its configuration: a removed or demoted
leader between `switchToConfig`'s install of the new configuration and its `becomeFollower`
(`stepDownOnRemoval`), whose specs, with the field lemmas', are stated on `ownRaftPhysCV c V`. -/
@[irreducible, no_expose] def ownRaftPhysCV (c : CfgM) (V : GSet w64) (r : Loc) (id : w64)
    (s : NState) : IProp GF :=
  ownRaftPhysG (ownTrackerC c) ownRaftLog V r id s

/-- Physical ownership of the raft struct at the configuration `c`: `Hvoter` at the voters of
either half. An abbreviation, so that every lemma on `ownRaftPhysCV c V` applies. -/
abbrev ownRaftPhysC (c : CfgM) (r : Loc) (id : w64) (s : NState) : IProp GF :=
  ownRaftPhysCV c c.voters r id s

private theorem ownRaftPhysCV_unseal (c : CfgM) (V : GSet w64) (r : Loc) (id : w64) (s : NState) :
    ownRaftPhysCV (GF := GF) c V r id s = ownRaftPhysG (ownTrackerC c) ownRaftLog V r id s := by
  with_unfolding_all rfl

private theorem ownRaftPhysCV_open (c : CfgM) (V : GSet w64) (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗ ownRaftPhysG (ownTrackerC c) ownRaftLog V r id s := by
  rw [ownRaftPhysCV_unseal]; iintro H; iexact H

/-- Sealing `ownRaftPhysCV`, with the named conjuncts in the order the predicate lists them: a
re-seal is a single `iapply` (`resealC`) with named hypotheses and pure side goals. In Rocq,
`iFrame "∗#%"` against the unfolded predicate cost ~17s per use (2026-09-17). `r ↦ rv` is the
first spatial argument on purpose: it fixes `rv` at the struct value the heap holds now. -/
theorem ownRaftPhysCV_intro (c : CfgM) (V : GSet w64) (r : Loc) (id : w64) (s : NState) (rv : raft)
    (msgs msgsAA : List QMsg) (lok : GoInterfaceOk) :
    rv.id' = id →
    rv.Term' = s.term →
    rv.Vote' = s.vote →
    rv.lead' = s.lead →
    rv.state' = stateW64 s.role →
    rv.step' = s.stepfn →
    rv.preVote' = s.prevote ∧ (s.role = .preCandidate → s.prevote = true) →
    rv.disableProposalForwarding' = false →
    (s.gh.sn.sz = true → uint.nat rv.maxMsgSize' ≤ entsCutMax) →
    rv.disableConfChangeValidation' = false →
    rv.checkQuorum' = s.cq →
    rv.isLearner' = s.isLearner →
    rv.leadTransferee' = s.lt ∧ s.lt ≠ id →
    rv.pendingConfIndex' = s.pci →
    rv.stepDownOnRemoval' = s.sdr →
    id ≠ W64 0 →
    0 < sint.Z rv.electionTimeout' →
    rv.logger' = interface.ok lok →
    TraceLoggerOkS s.gh.tr rv.traceLogger' →
    rv.raftLog' = s.log →
    (s.ticking = true → TickFnOk r rv.tick') →
    QOk id s.term msgs msgsAA →
    (∀ m ∈ msgs ++ msgsAA, OutTermOk s.term s.gh.tc m.st.msg) →
    s.gh.outlb ≤ msgs.length + msgsAA.length →
    GhLogOk s.gh s.logst →
    (s.role ≠ .follower → s.role ≠ .leader → id ∈ V) →
    PrvalsOk s →
    LogNsOk s →
    XfOk id s (msgs ++ msgsAA) →
    LqOk s.gh.lq msgs msgsAA →
    HldOk id s ∧ (s.role = .preCandidate → s.lead ≠ id) →
    ⊢ raftOwn (GF := GF) r rv -∗
      isLogger lok -∗
      ownTrackerC c rv.trk' ⟨s.votes, s.progress, s.prvals⟩ -∗
      ownRaftLog rv.raftLog' s.logst -∗
      rv.msgs' ↦* msgs.map QMsg.loc -∗
      ownSliceCap Loc rv.msgs' (DFrac.own 1) -∗
      rv.msgsAfterAppend' ↦* msgsAA.map QMsg.loc -∗
      ownSliceCap Loc rv.msgsAfterAppend' (DFrac.own 1) -∗
      ownRaftMisc s.gh.sn.sz rv.readStates' rv.readOnly' rv.pendingReadIndexMessages' s.rd -∗
      outboxRel s.gh.sn.sz s.outbox msgs msgsAA -∗
      NsCap s.gh.ns s.logst.storage -∗
      qSrcs s.gh.sn (msgs ++ msgsAA) (· ∈ s.logst.ksn) -∗
      prAkW s -∗
      ownRaftPhysCV c V r id s := by
  intro Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum
    HnoLearner HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok Hout_term
    Hgh_out Hgh_unst Hvoter Hprok Hnsl Hxf Hlq Hhld
  iintro Hr #Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox #Hnscap #Hscert #Hf2
  rw [ownRaftPhysCV_unseal]; unfold ownRaftPhysG
  iexists rv, msgs, msgsAA, lok
  simp only [named]
  iframe Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2
  ipureintro
  exact ⟨Hid, Hterm, Hvote, Hlead, Hstate, Hstepfn, Htick, Hlogp, HmsgsAA_ok, Hout_term,
    Hgh_out, Hgh_unst, Hvoter, Hprok, Hnsl, Hxf, Hlq, Hhld, Hprevote,
    HpropForward, Hmms, HnoCCV, HnoCheckQuorum, HnoLearner, HnoTransfer, Hpci, Hsdr, Hid_nz, HelectionTimeout, Hlok, Htl⟩
/-! ### The acknowledgement's windows at the raft layer (D22 S-d2, 2026-10-21)

`ownRaftPhysCVW c V r id s` is `ownRaftPhysCV` with the log as `ownRaftLogW` (the windows `sapp`,
`aps` admitted, `InvRaftlog.lean`): the state of the raft struct inside the arm of `Step` that
steps a snapshot's acknowledgement, between the absorption of the application's receipt and
`appliedSnap`'s `appliedTo`. Only `raft.appliedSnap` and `raft.appliedTo` are specified on it;
the accessors are the few their proofs and that arm need. Sealed like `ownRaftPhysCV`. -/

@[irreducible, no_expose] def ownRaftPhysCVW (c : CfgM) (V : GSet w64) (r : Loc) (id : w64)
    (s : NState) : IProp GF :=
  ownRaftPhysG (ownTrackerC c) ownRaftLogW V r id s

private theorem ownRaftPhysCVW_unseal (c : CfgM) (V : GSet w64) (r : Loc) (id : w64) (s : NState) :
    ownRaftPhysCVW (GF := GF) c V r id s = ownRaftPhysG (ownTrackerC c) ownRaftLogW V r id s := by
  with_unfolding_all rfl

private theorem ownRaftPhysCVW_open (c : CfgM) (V : GSet w64) (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCVW (GF := GF) c V r id s -∗ ownRaftPhysG (ownTrackerC c) ownRaftLogW V r id s := by
  rw [ownRaftPhysCVW_unseal]; iintro H; iexact H

/-- Sealing `ownRaftPhysCVW`, as `ownRaftPhysCV_intro` with the log as `ownRaftLogW`. -/
theorem ownRaftPhysCVW_intro (c : CfgM) (V : GSet w64) (r : Loc) (id : w64) (s : NState) (rv : raft)
    (msgs msgsAA : List QMsg) (lok : GoInterfaceOk) :
    rv.id' = id →
    rv.Term' = s.term →
    rv.Vote' = s.vote →
    rv.lead' = s.lead →
    rv.state' = stateW64 s.role →
    rv.step' = s.stepfn →
    rv.preVote' = s.prevote ∧ (s.role = .preCandidate → s.prevote = true) →
    rv.disableProposalForwarding' = false →
    (s.gh.sn.sz = true → uint.nat rv.maxMsgSize' ≤ entsCutMax) →
    rv.disableConfChangeValidation' = false →
    rv.checkQuorum' = s.cq →
    rv.isLearner' = s.isLearner →
    rv.leadTransferee' = s.lt ∧ s.lt ≠ id →
    rv.pendingConfIndex' = s.pci →
    rv.stepDownOnRemoval' = s.sdr →
    id ≠ W64 0 →
    0 < sint.Z rv.electionTimeout' →
    rv.logger' = interface.ok lok →
    TraceLoggerOkS s.gh.tr rv.traceLogger' →
    rv.raftLog' = s.log →
    (s.ticking = true → TickFnOk r rv.tick') →
    QOk id s.term msgs msgsAA →
    (∀ m ∈ msgs ++ msgsAA, OutTermOk s.term s.gh.tc m.st.msg) →
    s.gh.outlb ≤ msgs.length + msgsAA.length →
    GhLogOk s.gh s.logst →
    (s.role ≠ .follower → s.role ≠ .leader → id ∈ V) →
    PrvalsOk s →
    LogNsOk s →
    XfOk id s (msgs ++ msgsAA) →
    LqOk s.gh.lq msgs msgsAA →
    HldOk id s ∧ (s.role = .preCandidate → s.lead ≠ id) →
    ⊢ raftOwn (GF := GF) r rv -∗
      isLogger lok -∗
      ownTrackerC c rv.trk' ⟨s.votes, s.progress, s.prvals⟩ -∗
      ownRaftLogW rv.raftLog' s.logst -∗
      rv.msgs' ↦* msgs.map QMsg.loc -∗
      ownSliceCap Loc rv.msgs' (DFrac.own 1) -∗
      rv.msgsAfterAppend' ↦* msgsAA.map QMsg.loc -∗
      ownSliceCap Loc rv.msgsAfterAppend' (DFrac.own 1) -∗
      ownRaftMisc s.gh.sn.sz rv.readStates' rv.readOnly' rv.pendingReadIndexMessages' s.rd -∗
      outboxRel s.gh.sn.sz s.outbox msgs msgsAA -∗
      NsCap s.gh.ns s.logst.storage -∗
      qSrcs s.gh.sn (msgs ++ msgsAA) (· ∈ s.logst.ksn) -∗
      prAkW s -∗
      ownRaftPhysCVW c V r id s := by
  intro Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum
    HnoLearner HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok Hout_term
    Hgh_out Hgh_unst Hvoter Hprok Hnsl Hxf Hlq Hhld
  iintro Hr #Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox #Hnscap #Hscert #Hf2
  rw [ownRaftPhysCVW_unseal]; unfold ownRaftPhysG
  iexists rv, msgs, msgsAA, lok
  simp only [named]
  iframe Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2
  ipureintro
  exact ⟨Hid, Hterm, Hvote, Hlead, Hstate, Hstepfn, Htick, Hlogp, HmsgsAA_ok, Hout_term,
    Hgh_out, Hgh_unst, Hvoter, Hprok, Hnsl, Hxf, Hlq, Hhld, Hprevote,
    HpropForward, Hmms, HnoCCV, HnoCheckQuorum, HnoLearner, HnoTransfer, Hpci, Hsdr, Hid_nz, HelectionTimeout, Hlok, Htl⟩

end proof

set_option hygiene false in
/-- The pure premises of `ownRaftPhysCV_intro` after a field access: each is a
hypothesis of the opened predicate up to computation, or holds by computation. -/
local macro "phys_pure" : tactic =>
  `(tactic| first | assumption | rfl | exact Htick | exact Hout_term | exact Hgh_out | exact Hgh_unst | exact Hvoter | exact Hprok | exact Hprok.of_off rfl rfl rfl rfl Hhl | exact Hprok.of_off rfl rfl rfl rfl Hhf | exact Hnsl | exact Hxf | exact Hxf.lt_zero | exact Hxf.lt_set _ Hxs | exact Hlq | exact Hhld | exact ⟨fun h => ⟨rfl, (Hxf.1 h).2⟩, Hxf.2⟩ | exact ⟨fun h => absurd (Hxo.symm.trans h) (by decide), Hxf.2⟩ | exact ⟨rfl, fun h => Hid_nz h.symm⟩ | exact ⟨rfl, Hx⟩)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-! ## The interface: field lemmas and accessors

**Program proofs do not unfold `ownRaftPhys`.** Every access to the raft struct goes
through one of the lemmas below, so that the struct's representation -- `r ↦ rv`, the
abstraction relation, the scope assumptions -- is written down, and relied on, in this
file alone. Changing the representation then means re-proving this section, not the
program proofs. (Decided 2026-09-24; notes/decisions.md, "Program proofs do not unfold
`own_raft_phys`".)

`wp_auto` is *not* used for these accesses. Its field automation builds on full
ownership of the struct, `r ↦ rv`, which is exactly the representation this predicate
hides: with `ownRaftPhys` sealed, `wp_auto` stops in front of a load or store of a raft
field, and the proof continues with the lemma for that field, named explicitly:
`wp_apply raft.wp_load_Term $$ Hphys as Hphys`. There is deliberately no tactic that
searches the lemmas for the one that applies: each failed `wp_apply` walks the whole
program, and a proof that names its lemma says which field it touches.

There are three kinds.

- **Scalar fields**, one Hoare triple per load and per store, stated at the expression
  `wp_auto` leaves behind: `App (Val (GoInstruction (GoLoad t))) (Val #(r.[raft, f]))`
  and `App (Val (GoInstruction (GoStore t))) (Val (PairV #(r.[raft, f]) #v))`. A field
  `NState` tracks is loaded at its abstract value and a store updates `s`; a field
  pinned by a scope assumption is loaded at the pinned value and has no store (or only
  a store of that value); a field the abstraction does not track is loaded at an
  unknown value and stored freely. If a proof needs to know more about one of the
  latter -- that two loads agree, say -- the rule is the usual one: add it to `NState`.
- **Heap hanging off a field**: the tracker, the log, the two message queues, the
  `readOnly` object. An *accessor* hands out the field's points-to and the object's own
  predicate, together with a wand that takes them back -- possibly changed -- and gives
  `ownRaftPhys` at the correspondingly changed state. What the object is then used for
  (a map lookup in `trk.Progress`, `raftLog` methods, `append` on a queue) is the
  object's business, specified by its own predicate, so no operation on it is
  duplicated here.

Nothing is ever lent out of the predicate: an accessor's wand is the only way to hold
part of the struct across a step, and a call on the struct needs the predicate whole.
(Until 2026-09-29 there were loans, `own_raft_phys_lend` / `own_raft_phys_unlend`,
which moved the tracker's heap out of the predicate for the length of a function body;
`nstate.lent`.) -/

private theorem wp_load_access {V : Type} {t : go.GoType} [ZeroVal V]
    [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V t]
    (l : Loc) (v : V) (P : IProp GF) (h : AccessStrict (l ↦ v) (l ↦ v) P P) :
    {{ P }} (App (Val (GoInstruction (GoLoad t))) (Val #l)) {{ RET #v; P }} := by
  iintro %Φ HP HΦ
  icases h.access_strict $$ HP with ⟨Hl, Hback⟩
  iapply IntoValTyped.wp_load (t := t) l (DFrac.own 1) v $$ Hl
  inext
  iintro Hl
  iapply HΦ
  iapply Hback $$ Hl

private theorem wp_store_access {V : Type} {t : go.GoType} [ZeroVal V]
    [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V t]
    (l : Loc) (v w : V) (P P' : IProp GF) (h : AccessStrict (l ↦ v) (l ↦ w) P P') :
    {{ P }} (App (Val (GoInstruction (GoStore t))) (Val (PairV #l #w))) {{ RET #(); P' }} := by
  iintro %Φ HP HΦ
  icases h.access_strict $$ HP with ⟨Hl, Hback⟩
  iapply IntoValTyped.wp_store (t := t) l v w $$ Hl
  inext
  iintro Hl
  iapply HΦ
  iapply Hback $$ Hl

/-- A load from a persistent points-to (`raftOwn`'s `id` and `logger`, 2026-10-10). -/
theorem wp_load_pers {V : Type} {t : go.GoType} [ZeroVal V]
    [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V t] (l : Loc) (v : V) :
    {{ (l ↦□ v : IProp GF) }} (App (Val (GoInstruction (GoLoad t))) (Val #l))
    {{ RET #v; True }} := by
  iintro %Φ #Hl HΦ
  iapply IntoValTyped.wp_load (t := t) l DFrac.discard v $$ Hl
  inext
  iintro -
  iapply HΦ
  itrivial

end proof

/-! ### Accessors -/

set_option hygiene false in
/-- Rocq `split_field_proof`: one field of the struct points-to, with a wand taking
back *any* value. The generated `AccessStrict` store instance fixes the new value when
it is applied, which is too early for a value a later call produces (see
notes/gotchas.md); these unseal `l ↦ rv` instead. The pattern names the field `Hx` by
position and keeps every later field in one hypothesis `Hrest` (in Rocq, framing the 33
field points-tos one by one cost ~40s per lemma, this ~6s; 2026-09-24). -/
local macro "split_field_proof " f:ident : tactic =>
  `(tactic| (unfold raftOwn
             iintro Hf
             iNamed Hf
             iframe $f:ident
             iintro %x $f:ident
             simp only [named]
             iframe H_id H_Term H_Vote H_readStates H_raftLog H_maxMsgSize H_maxUncommittedSize
                H_trk H_state H_isLearner H_msgs H_msgsAfterAppend H_lead H_leadTransferee
                H_pendingConfIndex H_disableConfChangeValidation H_uncommittedSize H_readOnly
                H_electionElapsed H_heartbeatElapsed H_checkQuorum H_preVote H_heartbeatTimeout
                H_electionTimeout H_randomizedElectionTimeout H_disableProposalForwarding
                H_stepDownOnRemoval H_tick H_step H_logger H_pendingReadIndexMessages H_traceLogger))

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

private theorem raft_split_trk (l : Loc) (rv : raft) :
    ⊢ raftOwn (GF := GF) l rv -∗
      l.[raft, go!"trk"] ↦ rv.trk' ∗
      (∀ x, l.[raft, go!"trk"] ↦ x -∗ raftOwn l { rv with trk' := x }) := by
  split_field_proof H_trk

private theorem raft_split_msgs (l : Loc) (rv : raft) :
    ⊢ raftOwn (GF := GF) l rv -∗
      l.[raft, go!"msgs"] ↦ rv.msgs' ∗
      (∀ x, l.[raft, go!"msgs"] ↦ x -∗ raftOwn l { rv with msgs' := x }) := by
  split_field_proof H_msgs

private theorem raft_split_msgsAA (l : Loc) (rv : raft) :
    ⊢ raftOwn (GF := GF) l rv -∗
      l.[raft, go!"msgsAfterAppend"] ↦ rv.msgsAfterAppend' ∗
      (∀ x, l.[raft, go!"msgsAfterAppend"] ↦ x -∗ raftOwn l { rv with msgsAfterAppend' := x }) := by
  split_field_proof H_msgsAfterAppend

/-- The fields `RawNode.Ready`/`HasReady` touch, out of the struct at once (2026-10-05).
`readyWithoutAccept` sets `rd.Messages := r.msgs` and appends `r.msgsAfterAppend`'s
outgoing messages to it -- *in place*, into `r.msgs`' spare capacity -- and only
`acceptReady` then sets both queues to `nil`; in between it reads `r.id`, `r.Term`,
`r.raftLog` and the log. The struct is not `ownRaftPhys` in between (the queue's slack
belongs to `rd.Messages`, and a `send` would overwrite it), so the whole of `Ready` is
proved with the struct open through this accessor: the scalar fields it reads, the two
queues with their contents and capacity, the log, and a wand that takes them back with
any queues, any abstract outbox they relate to, and the log at any state. `readStates`
goes back at any value (2026-10-13: `acceptReady` sets it to `nil`). -/
private theorem raft_split_view (l : Loc) (rv : raft) :
    ⊢ raftOwn (GF := GF) l rv -∗
      l.[raft, go!"id"] ↦□ rv.id' ∗
      l.[raft, go!"Term"] ↦ rv.Term' ∗
      l.[raft, go!"Vote"] ↦ rv.Vote' ∗
      l.[raft, go!"readStates"] ↦ rv.readStates' ∗
      l.[raft, go!"raftLog"] ↦ rv.raftLog' ∗
      l.[raft, go!"state"] ↦ rv.state' ∗
      l.[raft, go!"msgs"] ↦ rv.msgs' ∗
      l.[raft, go!"msgsAfterAppend"] ↦ rv.msgsAfterAppend' ∗
      l.[raft, go!"lead"] ↦ rv.lead' ∗
      (∀ x y z, l.[raft, go!"Term"] ↦ rv.Term' -∗
              l.[raft, go!"Vote"] ↦ rv.Vote' -∗
              l.[raft, go!"readStates"] ↦ z -∗
              l.[raft, go!"raftLog"] ↦ rv.raftLog' -∗
              l.[raft, go!"state"] ↦ rv.state' -∗
              l.[raft, go!"msgs"] ↦ x -∗
              l.[raft, go!"msgsAfterAppend"] ↦ y -∗
              l.[raft, go!"lead"] ↦ rv.lead' -∗
              raftOwn l { rv with msgs' := x, msgsAfterAppend' := y, readStates' := z }) := by
  unfold raftOwn
  iintro Hf
  iNamed Hf
  iframe H_id H_Term H_Vote H_readStates H_raftLog H_state H_msgs H_msgsAfterAppend H_lead
  iintro %x %y %z H_Term H_Vote H_readStates H_raftLog H_state H_msgs H_msgsAfterAppend H_lead
  simp only [named]
  iframe
  try iframe #

/-- The three read-index fields (2026-10-12): `ownRaftPhysC_misc`. -/
private theorem raft_split_misc (l : Loc) (rv : raft) :
    ⊢ raftOwn (GF := GF) l rv -∗
      l.[raft, go!"readStates"] ↦ rv.readStates' ∗
      l.[raft, go!"readOnly"] ↦ rv.readOnly' ∗
      l.[raft, go!"pendingReadIndexMessages"] ↦ rv.pendingReadIndexMessages' ∗
      (∀ x y z, l.[raft, go!"readStates"] ↦ x -∗
              l.[raft, go!"readOnly"] ↦ y -∗
              l.[raft, go!"pendingReadIndexMessages"] ↦ z -∗
              raftOwn l { rv with readStates' := x, readOnly' := y,
                                  pendingReadIndexMessages' := z }) := by
  unfold raftOwn
  iintro Hf
  iNamed Hf
  iframe H_readStates H_readOnly H_pendingReadIndexMessages
  iintro %x %y %z H_readStates H_readOnly H_pendingReadIndexMessages
  simp only [named]
  iframe
  try iframe #

private theorem raft_split_readOnly (l : Loc) (rv : raft) :
    ⊢ raftOwn (GF := GF) l rv -∗
      l.[raft, go!"readOnly"] ↦ rv.readOnly' ∗
      (∀ x, l.[raft, go!"readOnly"] ↦ x -∗ raftOwn l { rv with readOnly' := x }) := by
  split_field_proof H_readOnly

/-- Two fields at once, `raftLog` (read-only here) and `trk`: for
`ownRaftPhysC_retrack`. -/
private theorem raft_split_raftLog_trk (l : Loc) (rv : raft) :
    ⊢ raftOwn (GF := GF) l rv -∗
      l.[raft, go!"raftLog"] ↦ rv.raftLog' ∗
      l.[raft, go!"trk"] ↦ rv.trk' ∗
      (∀ x, l.[raft, go!"raftLog"] ↦ rv.raftLog' -∗
            l.[raft, go!"trk"] ↦ x -∗ raftOwn l { rv with trk' := x }) := by
  unfold raftOwn
  iintro Hf
  iNamed Hf
  iframe H_raftLog H_trk
  iintro %x H_raftLog H_trk
  simp only [named]
  iframe
  try iframe #

/-- Two fields at once, `trk` and `readOnly`: for `ownRaftPhysC_readOnly_trk`
(2026-10-13). -/
private theorem raft_split_trk_readOnly (l : Loc) (rv : raft) :
    ⊢ raftOwn (GF := GF) l rv -∗
      l.[raft, go!"trk"] ↦ rv.trk' ∗
      l.[raft, go!"readOnly"] ↦ rv.readOnly' ∗
      (∀ x y, l.[raft, go!"trk"] ↦ x -∗
            l.[raft, go!"readOnly"] ↦ y -∗ raftOwn l { rv with trk' := x, readOnly' := y }) := by
  unfold raftOwn
  iintro Hf
  iNamed Hf
  iframe H_trk H_readOnly
  iintro %x %y H_trk H_readOnly
  simp only [named]
  iframe
  try iframe #

end proof

/-! ### `ownRaftPhysC`: the equivalence with `ownRaftPhys` and the accessors (2026-10-13) -/

set_option hygiene false in
/-- `iNamed_phys` for `ownRaftPhysC`. In this file only. -/
local macro "iNamed_physC " H:ident : tactic =>
  `(tactic| (ihave $H:ident := ownRaftPhysCV_open _ _ _ _ _ $$ $H:ident;
             iunfold ownRaftPhysG at $H:ident;
             icases $H:ident with ⟨%rv, %msgs, %msgsAA, %lok, $H:ident⟩;
             iNamed $H:ident))

set_option hygiene false in
/-- `reseal` for `ownRaftPhysC`, at the configuration `c` and the state `s'`. -/
local macro "resealC " c:term:max s:term:max : tactic =>
  `(tactic| (try (ihave #Hf2 := prAkW_congr (GF := GF) s $s rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2);
             iapply ownRaftPhysCV_intro $c _ _ _ $s _ msgs msgsAA lok
                (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure)
                (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure)
                (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure)
                (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure)
                (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure)
                (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure)
                $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2))

set_option hygiene false in
/-- (D22 S-d2) `iNamed_physC` for `ownRaftPhysCVW`. In this file only. -/
local macro "iNamed_physCW " H:ident : tactic =>
  `(tactic| (ihave $H:ident := ownRaftPhysCVW_open _ _ _ _ _ $$ $H:ident;
             iunfold ownRaftPhysG at $H:ident;
             icases $H:ident with ⟨%rv, %msgs, %msgsAA, %lok, $H:ident⟩;
             iNamed $H:ident))

set_option hygiene false in
/-- (D22 S-d2) `resealC` for `ownRaftPhysCVW`. -/
local macro "resealCW " c:term:max s:term:max : tactic =>
  `(tactic| (try (ihave #Hf2 := prAkW_congr (GF := GF) s $s rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2);
             iapply ownRaftPhysCVW_intro $c _ _ _ $s _ msgs msgsAA lok
                (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure)
                (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure)
                (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure)
                (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure)
                (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure)
                (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure)
                $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2))

section physC
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- The tracker, as the tracker's own specs take it (`ownRaftPhys_tracker_same` at `c`, with a new tally): given
back at any tracker value and tally, at the same progress map and `Progress` values. -/
theorem ownRaftPhysC_tracker (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ∃ tv, r.[raft, go!"trk"] ↦ tv ∗
        ownTrackerC c tv ⟨s.votes, s.progress, s.prvals⟩ ∗
        (∀ tv' votes', r.[raft, go!"trk"] ↦ tv' -∗
           ownTrackerC c tv' ⟨votes', s.progress, s.prvals⟩ -∗
           ownRaftPhysCV c V r id { s with votes := votes' }) := by
  iintro H
  iNamed_physC H
  icases raft_split_trk r rv $$ Hr with ⟨Hf, Hback⟩
  iexists rv.trk'
  iframe Hf Htrk
  iintro %tv' %votes' Hf Htrk
  ihave Hr := Hback $$ %tv' Hf
  resealC c { s with votes := votes' }

/-- (D19p, 2026-10-18) The progress map tracks the configuration's voters and learners. -/
theorem ownRaftPhysC_dom (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜domSet s.progress ⊆ c.voters ∪ c.learners⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  icases ownRaftPhysC_tracker c r id s $$ H with ⟨%tv, Hf, Htrk, Hback⟩
  icases ownTrackerC_pure c tv _ $$ Htrk with ⟨%Hp, Htrk⟩
  isplitr
  · ipureintro
    have h : domSet s.progress = c.voters ∪ c.learners := Hp.2.1
    rw [h]; exact GMap.subseteq_refl _
  iapply Hback $$ %tv %s.votes Hf Htrk

/-- The tracker, given back with new `Progress` values. -/
theorem ownRaftPhysC_tracker_prvals (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ∃ tv, r.[raft, go!"trk"] ↦ tv ∗
        ownTrackerC c tv ⟨s.votes, s.progress, s.prvals⟩ ∗
        -- (2026-12-01, T2 (A)) F2 of the old values, to derive the new ones'
        prAkW s ∗
        (∀ tv' pvs', r.[raft, go!"trk"] ↦ tv' -∗
           ownTrackerC c tv' ⟨s.votes, s.progress, pvs'⟩ -∗
           ⌜PrvalsOk { s with prvals := pvs' }⌝ -∗
           prAkW { s with prvals := pvs' } -∗
           ownRaftPhysCV c V r id { s with prvals := pvs' }) := by
  iintro H
  iNamed_physC H
  icases raft_split_trk r rv $$ Hr with ⟨Hf, Hback⟩
  iexists rv.trk'
  iframe Hf Htrk Hf2
  iintro %tv' %pvs' Hf Htrk %Hok #Hf2
  ihave Hr := Hback $$ %tv' Hf
  resealC c { s with prvals := pvs' }

/-- I-R. `prAkW` across cleared `active` flags (`PrvalsClr`, CheckQuorum's `Visit`): `PrAk` does not
read the flag. -/
theorem prAkW_clr (s : NState) (pvs : GMap w64 Progress) (h : PrvalsClr s.prvals pvs) :
    prAkW (GF := GF) s ⊢ prAkW { s with prvals := pvs } := by
  apply prAkW_transfer s { s with prvals := pvs }
  intro v p' h1 h2 h3 h4
  rcases h v with e | ⟨q, hq, e⟩
  · rw [e] at h3; exact ⟨rfl, p', h1, h2, h3, h4, fun c H => H.congr rfl rfl rfl⟩
  · rw [e] at h3; cases h3
    exact ⟨rfl, q, h1, h2, hq, h4, fun c H => (H.congr rfl rfl rfl).fields rfl rfl rfl⟩

/-- (2026-12-01, T2 (A)) F2, read out. -/
theorem ownRaftPhysC_f2 (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗ prAkW s ∗ ownRaftPhysCV c V r id s := by
  iintro H
  iNamed_physC H
  iframe Hf2
  resealC c s

/-- At `c` (2026-10-16, stage R8a): the leader's progress bound and that
`lastIndex() + 1` does not wrap, read out without consuming anything. -/
theorem ownRaftPhysC_prvals_ok (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜PrvalsOk s⌝ ∗ ⌜LogNoWrap s.logst⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  iNamed_physC H
  icases ownRaftLog_nowrap _ _ $$ Hlog with ⟨%Hnw, Hlog⟩
  isplitr
  · ipureintro; exact Hprok
  isplitr
  · ipureintro; exact Hnw
  clear Hnw
  resealC c s

/-- (2026-11-30, T2 stage 2) `HldOk`: a leader stepping as one leads itself. -/
theorem ownRaftPhysC_hld (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜HldOk id s⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  iNamed_physC H
  isplitr
  · ipureintro; exact Hhld.1
  resealC c s

/-- Pre-candidates cannot name themselves in a SoftState. The protocol projection
clears this field, so the fact must be read from the physical representation. -/
theorem ownRaftPhysC_preLead (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜s.role = .preCandidate → s.lead ≠ id⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  iNamed_physC H
  isplitr
  · ipureintro; exact Hhld.2
  resealC c s

/-- Only a voter (of either half) is out of the follower role. -/
theorem ownRaftPhysC_voter (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜s.role ≠ .follower → s.role ≠ .leader → id ∈ V⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  iNamed_physC H
  isplitr
  · ipureintro; exact Hvoter
  resealC c s

/-- A pre-candidate has pre-vote on (2026-10-14, reconfiguration stage B7 part 2). -/
theorem ownRaftPhysC_precand (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜s.role = .preCandidate → s.prevote = true⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  iNamed_physC H
  isplitr
  · ipureintro; exact Hprevote.2
  resealC c s

end physC

/-! ### `ownRaftPhysC`: the field lemmas and accessors (2026-10-13, reconfiguration stage A2)

`ownRaftPhys`'s interface restated on `ownRaftPhysCV c c.voters` (the same statements with `ownRaftPhysCV c c.voters`
for `ownRaftPhys cfg`, `ownTrackerC c` for `ownTracker cfg`, `c.voters` for `cfg` in the voter
premise of `raft.wp_store_stateC`); the names are `ownRaftPhys`'s with a `C`: `raft.wp_load_TermC`,
`ownRaftPhysC_log_at`, ... The proofs are `ownRaftPhys`'s (generated from them by
`iNamed_physC`/`resealC` for `iNamed_phys`/`reseal`: a field access never reads the tracker's
configuration), so the old lemmas keep their own proofs rather than being derived through
`ownRaftPhys_toC` (a derivation per lemma would be longer than the proof). -/

section physCfields
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

variable (c : CfgM) {V : GSet w64}

/-- The node's id is nonzero (2026-10-14, stage B7 part 2). -/
theorem ownRaftPhysC_id_nz (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗ ⌜id ≠ W64 0⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  iNamed_physC H
  isplitr
  · ipureintro; exact Hid_nz
  resealC c s

/-- The leader-transfer target is never the node itself (2026-10-13): read out without
consuming anything. -/
theorem ownRaftPhysC_lt_ne (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗ ⌜s.lt ≠ id⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  iNamed_physC H
  isplitr
  · ipureintro; exact HnoTransfer.2
  resealC c s

/-- (raft-final, 2026-10-29, U7: the design's §2.2) **A leader or candidate is past term `0`**
(`XfOk`): what `send`'s stamped clauses take (until then, D21 M2r, `ownRaftPhysC_xf`: the modes'
facts, no transferee with transfer off and the term past `0` past term `0` for good). -/
theorem ownRaftPhysC_term_nz (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜(s.role = .leader ∨ s.role = .candidate) → s.term ≠ W64 0⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  iNamed_physC H
  isplitr
  · ipureintro; exact Hxf.term_nz
  resealC c s

/-- (2026-11-24, the lifetime law) The attachment's term floor: the term at least it, past it at a
leader or candidate (`LifeOk`). -/
theorem ownRaftPhysC_t0 (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜uint.Z s.gh.sn.t0 ≤ uint.Z s.term ∧
        ((s.role = .leader ∨ s.role = .candidate) → uint.Z s.gh.sn.t0 < uint.Z s.term)⌝ ∗
      ownRaftPhysCV c V r id s := by
  iintro H
  iNamed_physC H
  isplitr
  · ipureintro; exact ⟨Hxf.life.1, Hxf.life.2.1⟩
  resealC c s

/-- (raft-final, 2026-10-29, U7: the design's §2.2) **Recording a stamped transfer request** (a
ghost step, `NGhost.xw`): the physical state does not read it, and `XfOk` only gains a record. With
`ownStepGhost_xw_record` (its witness), what `raft.Step`'s transfer arm does before `stepFollower`
forwards the request. -/
theorem ownRaftPhysC_xw_record (r : Loc) (id : w64) (s : NState) (p : w64 × w64) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ownRaftPhysCV c V r id { s with gh := { s.gh with xw := insert p s.gh.xw } } := by
  iintro H
  iNamed_physC H
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with gh := { s.gh with xw := insert p s.gh.xw } } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro c _ _ _ { s with gh := { s.gh with xw := insert p s.gh.xw } } _ msgs
    msgsAA lok
    Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum HnoLearner
    HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok Hout_term Hgh_out Hgh_unst
    Hvoter Hprok Hnsl (Hxf.xw_insert p) Hlq Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

/-- (antithesis parity B1, option (b)) **A timeout record added** (a ghost step, `NGhost.xt`): the
physical state does not read it. `raft.Step` does it before a step that may queue a
`MsgTimeoutNow`. -/
theorem ownRaftPhysC_xt_record (r : Loc) (id : w64) (s : NState) (p : w64 × w64) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ownRaftPhysCV c V r id { s with gh := { s.gh with xt := insert p s.gh.xt } } := by
  iintro H
  iNamed_physC H
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with gh := { s.gh with xt := insert p s.gh.xt } } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro c _ _ _ { s with gh := { s.gh with xt := insert p s.gh.xt } } _ msgs
    msgsAA lok
    Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum HnoLearner
    HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok Hout_term Hgh_out Hgh_unst
    Hvoter Hprok Hnsl (Hxf.xt_insert p) Hlq Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

/-- (2026-11-30, #66 tier 2, T2 stage 2) **An append response recorded** (a ghost step, `NGhost.ak`):
the physical state does not read it (yet). `raft.Step` does it before a leader steps a rejecting
`MsgAppResp`, or one accepting a non-zero index. -/
theorem ownRaftPhysC_ak_record (r : Loc) (id : w64) (s : NState) (p : w64 × w64) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ownRaftPhysCV c V r id { s with gh := { s.gh with ak := insert p s.gh.ak } } := by
  iintro H
  iNamed_physC H
  ihave #Hf2 := prAkW_transfer (GF := GF) s { s with gh := { s.gh with ak := insert p s.gh.ak } }
    (fun v p' h1 h2 h3 h4 => ⟨rfl, p', h1, h2, h3, h4, fun c H => H.ak_grow rfl rfl (fun k hk => by
      show ((<[p := ()]> s.gh.ak) !! k).isSome = true
      by_cases hp : p = k
      · rw [hp, GMap.lookup_insert]; rfl
      · rw [GMap.lookup_insert_ne _ _ hp]; exact hk)⟩) $$ Hf2
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with gh := { s.gh with ak := insert p s.gh.ak } } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro c _ _ _ { s with gh := { s.gh with ak := insert p s.gh.ak } } _ msgs
    msgsAA lok
    Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum HnoLearner
    HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok Hout_term Hgh_out Hgh_unst
    Hvoter Hprok Hnsl (Hxf.ak_insert p) Hlq Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

/-- I-R. (W02 `hBF`, stage 2) **A peer recorded** (a ghost step, `NGhost.pe`): the physical state does
not read it. `raft.Step`'s network caller does it before the step (the reply's sender, `PeRec`). -/
theorem ownRaftPhysC_pe_record (r : Loc) (id : w64) (s : NState) (k : w64) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ownRaftPhysCV c V r id { s with gh := { s.gh with pe := insert k s.gh.pe } } := by
  iintro H
  iNamed_physC H
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with gh := { s.gh with pe := insert k s.gh.pe } } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro c _ _ _ { s with gh := { s.gh with pe := insert k s.gh.pe } } _ msgs
    msgsAA lok
    Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum HnoLearner
    HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok Hout_term Hgh_out Hgh_unst
    Hvoter (Hprok.of_fields rfl rfl rfl rfl (fun _ h => ⟨h, rfl, fun v hv => by
      show ((<[k := ()]> s.gh.pe : GMap w64 Unit) !! v).isSome = true
      by_cases hk : k = v
      · subst hk; rw [GMap.lookup_insert_eq]; rfl
      · rw [GMap.lookup_insert_ne _ _ hk]; exact hv⟩)) Hnsl (Hxf.pe_insert k) Hlq Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

/-- (antithesis parity B1, transfer source) **A sender record added** (a ghost step, `NGhost.xsrc`):
the physical state does not read it. `raft.Step`'s transfer arm does it before the step (the
forward's `From`, `send`'s transfer clause). -/
theorem ownRaftPhysC_xsrc_record (r : Loc) (id : w64) (s : NState) (f : w64) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ownRaftPhysCV c V r id { s with gh := { s.gh with xsrc := insert f s.gh.xsrc } } := by
  iintro H
  iNamed_physC H
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with gh := { s.gh with xsrc := insert f s.gh.xsrc } } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro c _ _ _ { s with gh := { s.gh with xsrc := insert f s.gh.xsrc } } _ msgs
    msgsAA lok
    Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum HnoLearner
    HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok Hout_term Hgh_out Hgh_unst
    Hvoter Hprok Hnsl (Hxf.xsrc_insert f) Hlq Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

/-- (2026-11-24, #33 S4) **A transfer request stepped** (a ghost step, `NGhost.xs`): the physical
state does not read it, and `XfOk`'s last clause becomes vacuous. `raft.Step`'s transfer arm does it
before the step. -/
theorem ownRaftPhysC_set_xs (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ownRaftPhysCV c V r id { s with gh := { s.gh with xs := true } } := by
  iintro H
  iNamed_physC H
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with gh := { s.gh with xs := true } } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro c _ _ _ { s with gh := { s.gh with xs := true } } _ msgs
    msgsAA lok
    Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum HnoLearner
    HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok Hout_term Hgh_out Hgh_unst
    Hvoter Hprok Hnsl Hxf.set_xs Hlq Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

/-- (2026-11-24, #33 S4) **A transferee only once a transfer request was stepped** (`XfOk`'s last
clause): what `stepLeader`'s append-response arm needs for `sendTimeoutNow`. -/
theorem ownRaftPhysC_xs_of_lt (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜s.lt ≠ W64 0 → s.gh.xs = true⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  iNamed_physC H
  isplitr
  · ipureintro; exact Hxf.xs_of_lt
  resealC c s

/-- Changing only the outbox, up to permutation. -/
theorem ownRaftPhysC_outbox (r : Loc) (id : w64) (s : NState) (o : List Msg) :
    o ≡ₚ s.outbox →
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗ ownRaftPhysCV c V r id { s with outbox := o } := by
  intro Ho
  iintro H
  iNamed_physC H
  have Hnsl := LogNsOk.of_outbox o Hnsl (fun _ m hm => .inl (Ho.subset hm))
  ihave Houtbox' := outboxRel_perm _ o _ _ Ho $$ Houtbox
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with outbox := o } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro c _ _ _ { s with outbox := o } _ msgs msgsAA lok
    Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum HnoLearner
    HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok Hout_term Hgh_out Hgh_unst Hvoter
    Hprok Hnsl (by first | exact Hxf | exact Hxf.term_le Hle) Hlq Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox' Hnscap Hscert Hf2

/-- Sending nothing, in both directions: an exit that sends nothing proves a
postcondition stated at `sendMsgs s ms` with `ms = []`, and a `send` of a message the
model does not see comes back at `sendMsgs s []`. -/
theorem ownRaftPhysC_send_nil (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗ ownRaftPhysCV c V r id (sendMsgs s []) := by
  have H : sendMsgs s [] = s := by cases s; simp [sendMsgs]
  rw [H]; iintro H; iexact H

theorem ownRaftPhysC_unsend (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id (sendMsgs s []) -∗ ownRaftPhysCV c V r id s := by
  have H : sendMsgs s [] = s := by cases s; simp [sendMsgs]
  rw [H]; iintro H; iexact H

theorem raft.wp_load_idC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad go.uint64))) (Val #(r.[raft, go!"id"])))
    {{ RET #id; ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  ihave #Hfid := raftOwn_id _ _ $$ Hr
  wp_apply wp_load_pers _ rv.id' $$ Hfid
  rw [Hid]; iapply HΦ; resealC c s

theorem raft.wp_load_TermC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad go.uint64))) (Val #(r.[raft, go!"Term"])))
    {{ RET #s.term; ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_load_access _ rv.Term' _ (raftOwn_access_load_Term _ _) $$ Hr as Hr
  rw [Hterm]; iapply HΦ; resealC c s

theorem raft.wp_load_VoteC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad go.uint64))) (Val #(r.[raft, go!"Vote"])))
    {{ RET #s.vote; ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_load_access _ rv.Vote' _ (raftOwn_access_load_Vote _ _) $$ Hr as Hr
  rw [Hvote]; iapply HΦ; resealC c s

theorem raft.wp_load_leadC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad go.uint64))) (Val #(r.[raft, go!"lead"])))
    {{ RET #s.lead; ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_load_access _ rv.lead' _ (raftOwn_access_load_lead _ _) $$ Hr as Hr
  rw [Hlead]; iapply HΦ; resealC c s

theorem raft.wp_load_stateC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad StateType.ty))) (Val #(r.[raft, go!"state"])))
    {{ RET #(stateW64 s.role); ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_load_access _ rv.state' _ (raftOwn_access_load_state _ _) $$ Hr as Hr
  rw [Hstate]; iapply HΦ; resealC c s

theorem raft.wp_load_stepC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad stepFunc.ty))) (Val #(r.[raft, go!"step"])))
    {{ RET #s.stepfn; ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_load_access _ rv.step' _ (raftOwn_access_load_step _ _) $$ Hr as Hr
  rw [Hstepfn]; iapply HΦ; resealC c s

/-- The log's *location*. Its contents are `ownRaftPhys_log_at`'s. -/
theorem raft.wp_load_raftLogC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad (go.GoType.PointerType raftLog.ty))))
        (Val #(r.[raft, go!"raftLog"])))
    {{ RET #s.log; ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_load_access _ rv.raftLog' _ (raftOwn_access_load_raftLog _ _) $$ Hr as Hr
  rw [show (#rv.raftLog' : val) = #s.log by rw [Hlogp]]; iapply HΦ; resealC c s

theorem raft.wp_load_loggerC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad Logger.ty))) (Val #(r.[raft, go!"logger"])))
    {{ (lok : GoInterfaceOk), RET #(interface.ok lok);
        ownRaftPhysCV c V r id s ∗ isLogger lok }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  ihave #Hflg := raftOwn_logger _ _ $$ Hr
  wp_apply wp_load_pers _ rv.logger' $$ Hflg
  rw [Hlok]; iapply HΦ
  isplitl
  · resealC c s
  · iexact Hlogger

/-- The two fields shared with other goroutines (2026-10-10, `raftOwn`): `node.go`'s
`Tick` reads `r.logger` and `r.id` while `run` owns the struct. -/
theorem ownRaftPhysC_shared (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ∃ lok : GoInterfaceOk, r.[raft, go!"id"] ↦□ id ∗
        r.[raft, go!"logger"] ↦□ (interface.ok lok : GoInterface) ∗ isLogger lok ∗
        ownRaftPhysCV c V r id s := by
  iintro H
  iNamed_physC H
  ihave #Hfid := raftOwn_id _ _ $$ Hr
  ihave #Hflg := raftOwn_logger _ _ $$ Hr
  ihave #Hfid' : r.[raft, go!"id"] ↦□ id $$ [Hfid]
  · rw [← Hid]; iexact Hfid
  ihave #Hflg' : r.[raft, go!"logger"] ↦□ (interface.ok lok : GoInterface) $$ [Hflg]
  · rw [← Hlok]; iexact Hflg
  iexists lok
  iframe Hfid' Hflg' Hlogger
  resealC c s

/-- The trace logger (2026-11-08, `notes/trace-validation-hooks.md`): the field, persistent,
and its contract (nil: an untraced node's, `htr`, stage 0 of Q8's, to be replaced by the traced
capability in stage 1), handed out before a caller opens the struct (the trace hooks read the field where
`send`, `switchToConfig` and `acceptReady` hold the struct open). -/
theorem ownRaftPhysC_traceLogger (r : Loc) (id : w64) (s : NState) (htr : s.gh.tr = none) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ∃ tl : GoInterface, r.[raft, go!"traceLogger"] ↦□ tl ∗ ⌜TraceLoggerOk tl⌝ ∗
        ownRaftPhysCV c V r id s := by
  iintro H
  iNamed_physC H
  ihave #Hftl := raftOwn_traceLogger _ _ $$ Hr
  iexists rv.traceLogger'
  iframe Hftl
  isplitr
  · ipureintro; exact Htl.untraced htr
  resealC c s

theorem raft.wp_load_checkQuorumC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad go.bool))) (Val #(r.[raft, go!"checkQuorum"])))
    {{ RET #s.cq; ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  ihave #Hf := raftOwn_cq _ _ $$ Hr
  wp_apply wp_load_pers _ rv.checkQuorum' $$ Hf
  rw [HnoCheckQuorum]; iapply HΦ; resealC c s

/-- (2026-11-11, Q8 stage 1 slice 25n) The field `checkQuorum`, persistent at `s.cq`: nobody writes it
after `newRaft`, so a later state of the same struct has the same `cq` (as `ownRaftPhysC_sdr`). -/
theorem ownRaftPhysC_cq (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      r.[raft, go!"checkQuorum"] ↦□ s.cq ∗ ownRaftPhysCV c V r id s := by
  iintro H
  iNamed_physC H
  ihave #Hf := raftOwn_cq _ _ $$ Hr
  isplitr
  · rw [← HnoCheckQuorum]; iexact Hf
  resealC c s

theorem raft.wp_load_preVoteC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad go.bool))) (Val #(r.[raft, go!"preVote"])))
    {{ RET #s.prevote; ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_load_access _ rv.preVote' _ (raftOwn_access_load_preVote _ _) $$ Hr as Hr
  rw [Hprevote.1]; iapply HΦ; resealC c s

theorem raft.wp_load_disableProposalForwardingC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad go.bool)))
        (Val #(r.[raft, go!"disableProposalForwarding"])))
    {{ RET #false; ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_load_access _ rv.disableProposalForwarding' _ (raftOwn_access_load_disableProposalForwarding _ _) $$ Hr as Hr
  rw [HpropForward]; iapply HΦ; resealC c s

/-- `false` (2026-10-13): `ownRaftPhysC`'s scope conjunct. -/
theorem raft.wp_load_disableConfChangeValidationC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad go.bool)))
        (Val #(r.[raft, go!"disableConfChangeValidation"])))
    {{ RET #false; ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_load_access _ rv.disableConfChangeValidation' _ (raftOwn_access_load_disableConfChangeValidation _ _) $$ Hr as Hr
  rw [HnoCCV]; iapply HΦ; resealC c s

theorem raft.wp_load_isLearnerC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad go.bool))) (Val #(r.[raft, go!"isLearner"])))
    {{ RET #s.isLearner; ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_load_access _ rv.isLearner' _ (raftOwn_access_load_isLearner _ _) $$ Hr as Hr
  rw [HnoLearner]; iapply HΦ; resealC c s

/-- `r.stepDownOnRemoval` (2026-10-13, reconfiguration stage A2): `NState.sdr`. -/
theorem raft.wp_load_stepDownOnRemovalC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad go.bool))) (Val #(r.[raft, go!"stepDownOnRemoval"])))
    {{ RET #s.sdr; ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  ihave #Hf := raftOwn_sdr _ _ $$ Hr
  wp_apply wp_load_pers _ rv.stepDownOnRemoval' $$ Hf
  rw [Hsdr]; iapply HΦ; resealC c s

/-- The field `stepDownOnRemoval`, persistent at `s.sdr` (2026-10-14, stage B7 part 2): nobody
writes it after `newRaft`, so a later state of the same struct has the same `sdr`. -/
theorem ownRaftPhysC_sdr (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      r.[raft, go!"stepDownOnRemoval"] ↦□ s.sdr ∗ ownRaftPhysCV c V r id s := by
  iintro H
  iNamed_physC H
  ihave #Hf := raftOwn_sdr _ _ $$ Hr
  isplitr
  · rw [← Hsdr]; iexact Hf
  resealC c s

theorem raft.wp_load_leadTransfereeC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad go.uint64))) (Val #(r.[raft, go!"leadTransferee"])))
    {{ RET #s.lt; ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_load_access _ rv.leadTransferee' _ (raftOwn_access_load_leadTransferee _ _) $$ Hr as Hr
  rw [HnoTransfer.1]; iapply HΦ; resealC c s

theorem raft.wp_load_electionTimeoutC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad go.int))) (Val #(r.[raft, go!"electionTimeout"])))
    {{ (v : w64), RET #v; ownRaftPhysCV c V r id s ∗ ⌜0 < sint.Z v⌝ }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_load_access _ rv.electionTimeout' _ (raftOwn_access_load_electionTimeout _ _) $$ Hr as Hr
  iapply HΦ
  isplitl
  · resealC c s
  · ipureintro; exact HelectionTimeout

theorem raft.wp_load_electionElapsedC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad go.int))) (Val #(r.[raft, go!"electionElapsed"])))
    {{ (v : w64), RET #v; ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_load_access _ rv.electionElapsed' _ (raftOwn_access_load_electionElapsed _ _) $$ Hr as Hr
  iapply HΦ; resealC c s

theorem raft.wp_load_heartbeatElapsedC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad go.int))) (Val #(r.[raft, go!"heartbeatElapsed"])))
    {{ (v : w64), RET #v; ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_load_access _ rv.heartbeatElapsed' _ (raftOwn_access_load_heartbeatElapsed _ _) $$ Hr as Hr
  iapply HΦ; resealC c s

theorem raft.wp_load_heartbeatTimeoutC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad go.int))) (Val #(r.[raft, go!"heartbeatTimeout"])))
    {{ (v : w64), RET #v; ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_load_access _ rv.heartbeatTimeout' _ (raftOwn_access_load_heartbeatTimeout _ _) $$ Hr as Hr
  iapply HΦ; resealC c s

theorem raft.wp_load_randomizedElectionTimeoutC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad go.int)))
        (Val #(r.[raft, go!"randomizedElectionTimeout"])))
    {{ (v : w64), RET #v; ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_load_access _ rv.randomizedElectionTimeout' _ (raftOwn_access_load_randomizedElectionTimeout _ _) $$ Hr as Hr
  iapply HΦ; resealC c s

theorem raft.wp_load_pendingConfIndexC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad go.uint64))) (Val #(r.[raft, go!"pendingConfIndex"])))
    {{ RET #s.pci; ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_load_access _ rv.pendingConfIndex' _ (raftOwn_access_load_pendingConfIndex _ _) $$ Hr as Hr
  rw [Hpci]; iapply HΦ; resealC c s

theorem raft.wp_load_uncommittedSizeC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad entryPayloadSize.ty)))
        (Val #(r.[raft, go!"uncommittedSize"])))
    {{ (v : entryPayloadSize), RET #v; ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_load_access _ rv.uncommittedSize' _ (raftOwn_access_load_uncommittedSize _ _) $$ Hr as Hr
  iapply HΦ; resealC c s

theorem raft.wp_load_maxUncommittedSizeC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad entryPayloadSize.ty)))
        (Val #(r.[raft, go!"maxUncommittedSize"])))
    {{ (v : entryPayloadSize), RET #v; ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_load_access _ rv.maxUncommittedSize' _ (raftOwn_access_load_maxUncommittedSize _ _) $$ Hr as Hr
  iapply HΦ; resealC c s

theorem raft.wp_load_maxMsgSizeC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad entryEncodingSize.ty)))
        (Val #(r.[raft, go!"maxMsgSize"])))
    {{ (v : entryEncodingSize), RET #v;
        ⌜s.gh.sn.sz = true → uint.nat v ≤ entsCutMax⌝ ∗ ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_load_access _ rv.maxMsgSize' _ (raftOwn_access_load_maxMsgSize _ _) $$ Hr as Hr
  iapply HΦ
  isplitr
  · ipureintro; exact Hmms
  resealC c s

/-- The term never moves back (2026-10-10): `msgsAfterAppend`'s term bounds
(`AAMsgOk`) are relative to it. -/
theorem raft.wp_store_TermC (r : Loc) (id : w64) (s : NState) (v : w64)
    (Hle : uint.Z s.term ≤ uint.Z v)
    -- (2026-11-30, T2 stage 2: F2) not at a leader stepping as one (`PrAkOk` reads the term)
    (Hpt : s.role = .leader → s.stepfn = stepFuncOf .leader → False) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoStore go.uint64))) (Val (PairV #(r.[raft, go!"Term"]) #v)))
    {{ RET #(); ownRaftPhysCV c V r id { s with term := v } }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_store_access _ rv.Term' v _ _ (raftOwn_access_store_Term _ _ _) $$ Hr as Hr
  have HmsgsAA_ok' : QOk id v msgs msgsAA := HmsgsAA_ok.mono Hle
  have Hout_term' : ∀ m ∈ msgs ++ msgsAA, OutTermOk v s.gh.tc m.st.msg :=
    fun m Hm => (Hout_term m Hm).mono Hle
  ihave #Hf2 := prAkW_vacuous (GF := GF) { s with term := v } Hpt
  iapply HΦ
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with term := v } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro c _ _ _ { s with term := v } _ msgs msgsAA lok
    (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) HmsgsAA_ok' Hout_term' Hgh_out Hgh_unst Hvoter (by phys_pure) Hnsl (by first | exact Hxf | exact Hxf.term_le Hle) Hlq Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

/-- (2026-10-17) The term ceiling (`NGhost.tc`) raised: a ghost step; the queued messages' bound
(`OutTermOk`) only weakens. The `RawNode` does it before a step, to a term the budget covers. -/
theorem ownRaftPhysC_raise_tc (r : Loc) (id : w64) (s : NState) (tc : w64)
    (Hle : uint.Z s.gh.tc ≤ uint.Z tc) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ownRaftPhysCV c V r id { s with gh := { s.gh with tc := tc } } := by
  iintro H
  iNamed_physC H
  have Hout_term' : ∀ m ∈ msgs ++ msgsAA, OutTermOk s.term tc m.st.msg :=
    fun m Hm => (Hout_term m Hm).mono_tc Hle
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with gh := { s.gh with tc := tc } } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro c _ _ _ { s with gh := { s.gh with tc := tc } } _ msgs msgsAA lok
    (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) HmsgsAA_ok Hout_term' Hgh_out Hgh_unst Hvoter (by phys_pure) Hnsl (by first | exact Hxf | exact Hxf.term_le Hle) Hlq Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

/-- (2026-10-19, D21 M3; U8 v2 removed it; auth-lease S4, 2026-11-16, revived) **The no-snapshot mode
set** (a ghost step, `NGhost.ns`): at a node that leads no one (so `PrvalsOk` asks nothing more), with
no pending snapshot, its log's boundary at most `1`, its commit index at least `1`, no `MsgSnap` in its
outbox, and its storage never compacted past `1` (`storCapF`). -/
theorem ownRaftPhysC_set_ns (r : Loc) (id : w64) (s : NState) (Hrole : s.role ≠ .leader)
    (Hsn : s.logst.snap = none) (Hp : uint.Z s.logst.prev.index' ≤ 1)
    (Hc : 1 ≤ uint.Z s.logst.committed) (Ho : ∀ m ∈ s.outbox, m.ty ≠ .snap) :
    ⊢ storCapF (GF := GF) s.logst.storage 1 -∗ ownRaftPhysCV c V r id s -∗
      ownRaftPhysCV c V r id { s with gh := { s.gh with ns := true } } := by
  iintro #Hcap H
  iNamed_physC H
  ihave #Hnscap' : NsCap (GF := GF) true s.logst.storage $$ []
  · unfold NsCap; iright; iexact Hcap
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with gh := { s.gh with ns := true } } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro c _ _ _ { s with gh := { s.gh with ns := true } } _ msgs msgsAA lok
    (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure)
    (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure)
    (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure)
    (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) HmsgsAA_ok Hout_term Hgh_out Hgh_unst Hvoter
    (PrvalsOk.not_leader Hrole) (fun _ => ⟨Hsn, Hp, Hc, Ho⟩)
    (by first | exact Hxf | exact Hxf.of_fields rfl rfl rfl rfl) Hlq Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap' Hscert Hf2

-- (raft-final phase 1, 2026-10-29, U9) `ownRaftPhysC_set_bt` and `ownRaftPhysC_xf_off` (the
-- no-transfer mode's ghost steps, `NGhost.bt`/`xf`) deleted with the mode.

/-- (2026-10-19, D21 M3) In the no-snapshot mode the log is not empty: its last index is at least
the commit index, at least `1`. -/
theorem ownRaftPhysC_ns_last (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜s.gh.ns = true → 1 ≤ uint.Z (logLast s.logst)⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  iNamed_physC H
  icases ownRaftLog_fl _ _ $$ Hlog with ⟨%Hfl, Hlog⟩
  icases ownRaftLog_nowrap _ _ $$ Hlog with ⟨%Hnw', Hlog⟩
  isplitr
  · ipureintro
    intro hns
    have h1 := (Hnsl hns).2.2
    have h2 := Hfl.2.2.1
    have h3 := (show LogNoWrap s.logst from Hnw').logLast_Z
    omega
  clear Hfl Hnw'
  resealC c s

/-- (2026-10-19, D21 M3) The no-snapshot mode's facts, read out without consuming anything. -/
theorem ownRaftPhysC_ns (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜LogNsOk s⌝ ∗ NsCap s.gh.ns s.logst.storage ∗ ownRaftPhysCV c V r id s := by
  iintro H
  iNamed_physC H
  isplitr
  · ipureintro; exact Hnsl
  iframe Hnscap
  resealC c s

/-- (U8 v2, 2026-10-29) The no-snapshot mode's facts of the log (`LogNsOk`; auth-lease S4, 2026-11-16:
until then the mode off, `NsCap`), and the log's storage names are the ghost state's mirror
(`GhLogOk`), read out. -/
theorem ownRaftPhysC_sn (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜LogNsOk s ∧ s.logst.sn = s.gh.sn⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  iNamed_physC H
  isplitr
  · ipureintro; exact ⟨Hnsl, Hgh_unst.2.2⟩
  resealC c s

theorem raft.wp_store_VoteC (r : Loc) (id : w64) (s : NState) (v : w64) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoStore go.uint64))) (Val (PairV #(r.[raft, go!"Vote"]) #v)))
    {{ RET #(); ownRaftPhysCV c V r id { s with vote := v } }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_store_access _ rv.Vote' v _ _ (raftOwn_access_store_Vote _ _ _) $$ Hr as Hr
  iapply HΦ; resealC c { s with vote := v }

theorem raft.wp_store_leadC (r : Loc) (id : w64) (s : NState) (v : w64)
    -- (2026-11-30, T2 stage 2) not at a leader stepping as one (`HldOk`, `PrAkOk` read `lead`)
    (Hhl : s.role = .leader → s.stepfn = stepFuncOf .leader → False)
    (Hother : id ≠ W64 0 → v ≠ id := by intro h; exact Ne.symm h) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoStore go.uint64))) (Val (PairV #(r.[raft, go!"lead"]) #v)))
    {{ RET #(); ownRaftPhysCV c V r id { s with lead := v } }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_store_access _ rv.lead' v _ _ (raftOwn_access_store_lead _ _ _) $$ Hr as Hr
  ihave #Hf2 := prAkW_vacuous (GF := GF) { s with lead := v } Hhl
  have Hhld : HldOk id { s with lead := v } ∧ (s.role = .preCandidate → v ≠ id) :=
    ⟨fun hl hf => (Hhl hl hf).elim, fun _ => Hother Hid_nz⟩
  iapply HΦ; resealC c { s with lead := v }

/-- Stated at `stateW64 ro`, so the caller names the role; the Go code stores the
constant (`StateFollower` = `W64 0`), which unifies with `stateW64 .follower` by
computation. -/
theorem raft.wp_store_stateC (r : Loc) (id : w64) (s : NState) (ro : PRole)
    (Hro : ro ≠ .follower → ro ≠ .leader → id ∈ V)
    (Hpc : ro = .preCandidate → s.prevote = true := by intro h; cases h)
    (HpcLead : id ≠ W64 0 → ro = .preCandidate → s.lead ≠ id := by intro _ h; cases h)
    (Hpr : ro = .leader → ∀ v p, s.prvals !! v = some p → PrOkN s.gh.ns s.logst p ∧ PrActOk s v p := by
      intro h; cases h)
    -- (raft-final, 2026-10-29, U7) a leader or candidate past term `0` (`XfOk`'s last clause)
    (Hrt : (ro = .leader ∨ ro = .candidate) → s.term ≠ W64 0 := by
      intro h; rcases h with h | h <;> cases h)
    -- (2026-11-24, the lifetime law) and past the attachment's term floor (`LifeOk`)
    (Hrt0 : (ro = .leader ∨ ro = .candidate) → uint.Z s.gh.sn.t0 < uint.Z s.term := by
      intro h; rcases h with h | h <;> cases h)
    -- (2026-11-30, T2 stage 2) `HldOk`: the role `StateLeader` stored with `r.lead` the node, if
    -- `r.step` is `stepLeader`
    (Hhs : ro = .leader → s.stepfn = stepFuncOf .leader → s.lead = id := by intro h; cases h)
    -- (2026-11-30, T2 stage 2: F2) and `PrAk` of every peer but itself
    (Hpa : ro = .leader → s.stepfn = stepFuncOf .leader → ∀ v p, s.prvals !! v = some p →
      v ≠ s.lead → PrAk 0 s v p := by intro h; cases h) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoStore StateType.ty)))
        (Val (PairV #(r.[raft, go!"state"]) #(stateW64 ro))))
    {{ RET #(); ownRaftPhysCV c V r id { s with role := ro } }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_store_access _ rv.state' (stateW64 ro) _ _ (raftOwn_access_store_state _ _ _) $$ Hr as Hr
  have Hvoter' : ({ s with role := ro } : NState).role ≠ .follower →
      ({ s with role := ro } : NState).role ≠ .leader → id ∈ V := Hro
  have Hpv' : rv.preVote' = ({ s with role := ro } : NState).prevote ∧
      (({ s with role := ro } : NState).role = .preCandidate →
        ({ s with role := ro } : NState).prevote = true) := ⟨Hprevote.1, Hpc⟩
  ihave #Hf2 : prAkW (GF := GF) { s with role := ro } $$ []
  · unfold prAkW
    iintro !> %v %p %Hg
    obtain ⟨h1, h2, h3, h4⟩ := Hg
    iapply prAkV_of_pure { s with role := ro } v p (Hpa h1 h2 v p h3 h4)
  iapply HΦ
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with role := ro } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro c _ _ _ { s with role := ro } _ msgs msgsAA lok
    (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) Hvoter' Hpr Hnsl (Hxf.role Hrt Hrt0) Hlq ⟨Hhs, HpcLead Hid_nz⟩
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

/-- Between storing the new leader and storing the new role, the old role
need not agree with the new leader. Close the physical predicate after both writes. -/
def rolePending (r : Loc) (ro : PRole) (P : IProp GF) : IProp GF :=
  iprop(∃ rv : raft, raftOwn r rv ∗ (raftOwn r { rv with state' := stateW64 ro } -∗ P))

theorem raft.wp_store_rolePending (r : Loc) (ro : PRole) (P : IProp GF) :
    {{ rolePending r ro P }}
      (App (Val (GoInstruction (GoStore StateType.ty)))
        (Val (PairV #(r.[raft, go!"state"]) #(stateW64 ro))))
    {{ RET #(); P }} := by
  iintro %Φ H HΦ
  iunfold rolePending at H
  icases H with ⟨%rv, Hr, Hback⟩
  wp_apply wp_store_access _ rv.state' (stateW64 ro) _ _ (raftOwn_access_store_state _ _ _) $$ Hr as Hr
  iapply HΦ
  iapply Hback $$ Hr

theorem raft.wp_store_leadRoleC (r : Loc) (id : w64) (s : NState) (lead : w64) (ro : PRole)
    (Hro : ro ≠ .follower → ro ≠ .leader → id ∈ V)
    (Hpc : ro ≠ .preCandidate := by decide)
    (Hpr : ro = .leader → ∀ v p, s.prvals !! v = some p → PrOkN s.gh.ns s.logst p ∧
      PrActOk { s with lead := lead } v p := by intro h; cases h)
    (Hrt : (ro = .leader ∨ ro = .candidate) → s.term ≠ W64 0 := by
      intro h; rcases h with h | h <;> cases h)
    (Hrt0 : (ro = .leader ∨ ro = .candidate) → uint.Z s.gh.sn.t0 < uint.Z s.term := by
      intro h; rcases h with h | h <;> cases h)
    (Hhs : ro = .leader → s.stepfn = stepFuncOf .leader → lead = id := by intro h; cases h)
    (Hpa : ro = .leader → s.stepfn = stepFuncOf .leader → ∀ v p, s.prvals !! v = some p →
      v ≠ lead → PrAk 0 { s with lead := lead } v p := by intro h; cases h) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoStore go.uint64))) (Val (PairV #(r.[raft, go!"lead"]) #lead)))
    {{ RET #(); rolePending r ro (ownRaftPhysCV c V r id { s with lead := lead, role := ro }) }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_store_access _ rv.lead' lead _ _ (raftOwn_access_store_lead _ _ _) $$ Hr as Hr
  iapply HΦ
  unfold rolePending
  iexists { rv with lead' := lead }
  iframe Hr
  iintro Hr
  have Hvoter' : ({ s with role := ro, lead := lead } : NState).role ≠ .follower →
      ({ s with role := ro, lead := lead } : NState).role ≠ .leader → id ∈ V := Hro
  have Hpv' : rv.preVote' = ({ s with role := ro, lead := lead } : NState).prevote ∧
      (({ s with role := ro, lead := lead } : NState).role = .preCandidate →
        ({ s with role := ro, lead := lead } : NState).prevote = true) := ⟨Hprevote.1, fun h => (Hpc h).elim⟩
  ihave #Hf2 : prAkW (GF := GF) { s with role := ro, lead := lead } $$ []
  · unfold prAkW
    iintro !> %v %p %Hg
    obtain ⟨h1, h2, h3, h4⟩ := Hg
    iapply prAkV_of_pure { s with role := ro, lead := lead } v p (Hpa h1 h2 v p h3 h4)
  iapply ownRaftPhysCV_intro c _ _ _ { s with role := ro, lead := lead } _ msgs msgsAA lok
    (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) Hvoter' Hpr Hnsl (Hxf.role Hrt Hrt0) Hlq ⟨Hhs, fun h => (Hpc h).elim⟩
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

theorem raft.wp_store_stepC (r : Loc) (id : w64) (s : NState) (f : GoFunc)
    -- (2026-11-30, T2 stage 2) `stepLeader` never stored at a leader (`HldOk`, `PrAkOk` read `r.step`)
    (Hhf : s.role = .leader → f = stepFuncOf .leader → False) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoStore stepFunc.ty))) (Val (PairV #(r.[raft, go!"step"]) #f)))
    {{ RET #(); ownRaftPhysCV c V r id { s with stepfn := f } }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_store_access _ rv.step' f _ _ (raftOwn_access_store_step _ _ _) $$ Hr as Hr
  ihave #Hf2 := prAkW_vacuous (GF := GF) { s with stepfn := f } Hhf
  have Hhld : HldOk id { s with stepfn := f } ∧ (s.role = .preCandidate → s.lead ≠ id) :=
    ⟨fun hl hf => (Hhf hl hf).elim, Hhld.2⟩
  iapply HΦ; resealC c { s with stepfn := f }

/-- `r.tick = f`, for one of the two tick functions: `r.tick` is set from now on. -/
theorem raft.wp_store_tickC (r : Loc) (id : w64) (s : NState) (f : GoFunc)
    (Hf : TickFnOk r f) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoStore (go.GoType.FunctionType (go.signature.Signature [] false [])))))
        (Val (PairV #(r.[raft, go!"tick"]) #f)))
    {{ RET #(); ownRaftPhysCV c V r id { s with ticking := true } }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_store_access _ rv.tick' f _ _ (raftOwn_access_store_tick _ _ _) $$ Hr as Hr
  iapply HΦ
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with ticking := true } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro c _ _ _ { s with ticking := true } _ msgs msgsAA lok
    (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (by phys_pure) (fun _ => Hf) (by phys_pure) (by phys_pure) Hgh_out Hgh_unst Hvoter (by phys_pure) Hnsl (by first | exact Hxf | exact Hxf.term_le Hle) Hlq Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

/-- `r.tick`, once set: one of the two tick functions. -/
theorem raft.wp_load_tickC (r : Loc) (id : w64) (s : NState) (Ht : s.ticking = true) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad (go.GoType.FunctionType (go.signature.Signature [] false [])))))
        (Val #(r.[raft, go!"tick"])))
    {{ (f : GoFunc), RET #f; ownRaftPhysCV c V r id s ∗ ⌜TickFnOk r f⌝ }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_load_access _ rv.tick' _ (raftOwn_access_load_tick _ _) $$ Hr as Hr
  iapply HΦ
  isplitl
  · resealC c s
  ipureintro; exact Htick Ht

theorem raft.wp_store_electionElapsedC (r : Loc) (id : w64) (s : NState) (v : w64) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoStore go.int)))
        (Val (PairV #(r.[raft, go!"electionElapsed"]) #v)))
    {{ RET #(); ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_store_access _ rv.electionElapsed' v _ _ (raftOwn_access_store_electionElapsed _ _ _) $$ Hr as Hr
  iapply HΦ; resealC c s

theorem raft.wp_store_heartbeatElapsedC (r : Loc) (id : w64) (s : NState) (v : w64) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoStore go.int)))
        (Val (PairV #(r.[raft, go!"heartbeatElapsed"]) #v)))
    {{ RET #(); ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_store_access _ rv.heartbeatElapsed' v _ _ (raftOwn_access_store_heartbeatElapsed _ _ _) $$ Hr as Hr
  iapply HΦ; resealC c s

theorem raft.wp_store_randomizedElectionTimeoutC (r : Loc) (id : w64) (s : NState) (v : w64) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoStore go.int)))
        (Val (PairV #(r.[raft, go!"randomizedElectionTimeout"]) #v)))
    {{ RET #(); ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_store_access _ rv.randomizedElectionTimeout' v _ _ (raftOwn_access_store_randomizedElectionTimeout _ _ _) $$ Hr as Hr
  iapply HΦ; resealC c s

theorem raft.wp_store_pendingConfIndexC (r : Loc) (id : w64) (s : NState) (v : w64) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoStore go.uint64)))
        (Val (PairV #(r.[raft, go!"pendingConfIndex"]) #v)))
    {{ RET #(); ownRaftPhysCV c V r id { s with pci := v } }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_store_access _ rv.pendingConfIndex' v _ _ (raftOwn_access_store_pendingConfIndex _ _ _) $$ Hr as Hr
  iapply HΦ; resealC c { s with pci := v }

theorem raft.wp_store_uncommittedSizeC (r : Loc) (id : w64) (s : NState) (v : entryPayloadSize) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoStore entryPayloadSize.ty)))
        (Val (PairV #(r.[raft, go!"uncommittedSize"]) #v)))
    {{ RET #(); ownRaftPhysCV c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_store_access _ rv.uncommittedSize' v _ _ (raftOwn_access_store_uncommittedSize _ _ _) $$ Hr as Hr
  iapply HΦ; resealC c s

/-- `switchToConfig` stores `ok && pr.IsLearner` (any value since 2026-10-13, recorded in
`NState.isLearner`; until then only `false`). -/
theorem raft.wp_store_isLearnerC (r : Loc) (id : w64) (s : NState) (b : Bool) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoStore go.bool)))
        (Val (PairV #(r.[raft, go!"isLearner"]) #b)))
    {{ RET #(); ownRaftPhysCV c V r id { s with isLearner := b } }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_store_access _ rv.isLearner' b _ _ (raftOwn_access_store_isLearner _ _ _) $$ Hr as Hr
  iapply HΦ; resealC c { s with isLearner := b }

/-- `None` (`W64 0`, `abortLeaderTransfer`). -/
theorem raft.wp_store_leadTransfereeC (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoStore go.uint64)))
        (Val (PairV #(r.[raft, go!"leadTransferee"]) #(W64 0))))
    {{ RET #(); ownRaftPhysCV c V r id { s with lt := W64 0 } }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_store_access _ rv.leadTransferee' (W64 0) _ _ (raftOwn_access_store_leadTransferee _ _ _) $$ Hr as Hr
  iapply HΦ; resealC c { s with lt := W64 0 }

/-- Another node (2026-10-13, `stepLeader`'s `MsgTransferLeader`); (raft-final, 2026-10-29, U9) in
every cluster (from 2026-10-19, D21 M2r, until then with leader transfer on, `NGhost.xf`). -/
theorem raft.wp_store_leadTransferee_toC (r : Loc) (id : w64) (s : NState) (x : w64)
    (Hx : x ≠ id)
    -- (2026-11-24, #33 S4) once a transfer request was stepped (`XfOk`'s last clause)
    (Hxs : s.gh.xs = true) :
    {{ ownRaftPhysCV (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoStore go.uint64)))
        (Val (PairV #(r.[raft, go!"leadTransferee"]) #x)))
    {{ RET #(); ownRaftPhysCV c V r id { s with lt := x } }} := by
  iintro %Φ H HΦ
  iNamed_physC H
  wp_apply wp_store_access _ rv.leadTransferee' x _ _ (raftOwn_access_store_leadTransferee _ _ _) $$ Hr as Hr
  iapply HΦ; resealC c { s with lt := x }

/-- Two states that are equal: for a state reached by a run of field stores and the
name a spec gives it (`becomeFollower s t l`, say). Proving the `=` with `rfl` is
cheap; leaving it to unification inside `iframe` can run for minutes (in Rocq;
notes/gotchas.md). -/
theorem ownRaftPhysC_eq (r : Loc) (id : w64) (s1 s2 : NState) :
    s1 = s2 → ⊢ ownRaftPhysCV (GF := GF) c V r id s1 -∗ ownRaftPhysCV c V r id s2 := by
  intro H; subst H; iintro H; iexact H

/-- The same, put back at the same tally: the wand gives `ownRaftPhysC` at `s` itself
rather than at `{ s with votes := s.votes }`, so a read-only use (a map lookup,
`JointConfig.IDs`), or a split and re-seal repeated inside a `Visit` closure, does not
pile up setters. -/
theorem ownRaftPhysC_tracker_same (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ∃ tv, r.[raft, go!"trk"] ↦ tv ∗
        ownTrackerC c tv ⟨s.votes, s.progress, s.prvals⟩ ∗
        (∀ tvx, r.[raft, go!"trk"] ↦ tvx -∗
           ownTrackerC c tvx ⟨s.votes, s.progress, s.prvals⟩ -∗
           ownRaftPhysCV c V r id s) := by
  iintro Hphys
  icases ownRaftPhysC_tracker c r id s $$ Hphys with ⟨%tv, Htrkf, Htrk, Hback⟩
  iexists tv
  iframe Htrkf Htrk
  iintro %tvx Htrkf Htrk
  ihave Hphys := Hback $$ %tvx %s.votes Htrkf Htrk
  iapply ownRaftPhysC_eq c r id _ _ (by cases s; rfl) $$ Hphys

/-- One peer's `Progress`, borrowed out of the struct by its key at the value
`NState.prvals` records, and given back at that value -- for a read (`IsPaused`, field
loads, `Inflights.Full`). The lookup of `r.trk.Progress[to]` itself goes through
`ownRaftPhys_tracker_same`: it reads the tracker field. The two lookups are premises
inside the logic, so that `s` is fixed by the struct hypothesis the lemma is applied
to, not by the lookups' types: `icases ownRaftPhysC_pr … $$ Hphys %Hlk %Hv with …`. -/
theorem ownRaftPhysC_pr (r : Loc) (id : w64) (s : NState) (to : w64) (pr : Loc)
    (p : Progress) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜s.progress !! to = some pr⌝ -∗
      ⌜s.prvals !! to = some p⌝ -∗
      ownProgress pr p ∗ (ownProgress pr p -∗ ownRaftPhysCV c V r id s) := by
  iintro Hphys %Hlk %Hv
  icases ownRaftPhysC_tracker_same c r id s $$ Hphys with ⟨%tv, Htrkf, Htrk, Hback⟩
  icases ownTrackerC_lookup_same c tv ⟨s.votes, s.progress, s.prvals⟩ to pr Hlk $$ Htrk
    with ⟨%p', %Hv', Hp, Hpb⟩
  have Heq : p = p' := Option.some.inj (Hv.symm.trans Hv')
  subst Heq
  iframe Hp
  iintro Hp
  ihave Htrk := Hpb $$ Hp
  iapply Hback $$ Htrkf Htrk

/-- I-R. **The active-peer fact** (2026-12-13, W02 `hBF` stage 3; agreed with stage 4, #92 7680093889): at a
leader stepping as one, a peer other than the node whose `RecentActive` flag is set is recorded in `NGhost.pe`
(`PrvalsOk`'s `PrActOk`, `HldOk`). What `maybeSendSnapshot` reads before `BecomeSnapshot` (`queuedPeer`). -/
theorem ownRaftPhysC_activePeer (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) (to : w64)
    (p : Progress) (Hl : s.role = .leader) (Hs : s.stepfn = stepFuncOf .leader) (Hne : to ≠ id)
    (Hv : s.prvals !! to = some p) (Ha : p.active = true) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜(s.gh.pe !! to).isSome = true⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro Hphys
  icases ownRaftPhysC_prvals_ok c r id s $$ Hphys with ⟨%Hok, -, Hphys⟩
  icases ownRaftPhysC_hld c r id s $$ Hphys with ⟨%Hhl, Hphys⟩
  iframe Hphys
  ipureintro
  rcases Hok.lookup_active Hl Hv Hs Ha with h | h
  · exact absurd (h.trans (Hhl Hl Hs)) Hne
  · exact h

/-- The same, given back at new values, which the state then records -- for a write
(`SentEntries`). (2026-12-01, T2 (A)) F2 as `prAkV`, its floor not chosen: for a write that raises it
(`maybeSendSnapshot`'s `BecomeSnapshot`); `ownRaftPhysC_pr_upd` fixes it. -/
theorem ownRaftPhysC_pr_updV (r : Loc) (id : w64) (s : NState) (to : w64) (pr : Loc)
    (p : Progress) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜s.progress !! to = some pr⌝ -∗
      ⌜s.prvals !! to = some p⌝ -∗
      ⌜s.role = .leader → PrOkN s.gh.ns s.logst p⌝ ∗
      -- (2026-11-30, T2 stage 2: F2; 2026-12-01, (A): with its storage-backed floor) and `prAkV`
      -- but at the node itself (`s.lead` there: `HldOk`)
      □ (⌜s.role = .leader ∧ s.stepfn = stepFuncOf .leader ∧ to ≠ id⌝ -∗ prAkV s to p) ∗
      ⌜LogNoWrap s.logst⌝ ∗
      ownProgress pr p ∗
      (∀ p', ownProgress pr p' -∗ ⌜p'.learner = p.learner⌝ -∗
         ⌜s.role = .leader → PrOkN s.gh.ns s.logst p'⌝ -∗
         □ (⌜s.role = .leader ∧ s.stepfn = stepFuncOf .leader ∧ to ≠ id⌝ -∗ prAkV s to p') -∗
         -- (2026-12-13, W02 `hBF` stage 3) the `active` flag set only where it was, at the node
         -- itself, or at a recorded peer (`PrActOk`)
         ⌜PrActUpd id s to p p'⌝ -∗
         ownRaftPhysCV c V r id { s with prvals := <[to := p']> s.prvals }) := by
  iintro Hphys %Hlk %Hv
  icases ownRaftPhysC_prvals_ok c r id s $$ Hphys with ⟨%Hok, %Hnw, Hphys⟩
  icases ownRaftPhysC_hld c r id s $$ Hphys with ⟨%Hhl, Hphys⟩
  isplitr
  · ipureintro; exact fun Hl => Hok.lookup Hl Hv
  icases ownRaftPhysC_tracker_prvals c r id s $$ Hphys with ⟨%tv, Htrkf, Htrk, #Hf2, Hback⟩
  isplitr
  · iintro !> %Hg
    obtain ⟨h1, h2, h3⟩ := Hg
    iapply prAkW_lookup s to p ⟨h1, h2, Hv, by rw [Hhl h1 h2]; exact h3⟩ $$ Hf2
  isplitr
  · ipureintro; exact Hnw
  icases ownTrackerC_lookup c tv ⟨s.votes, s.progress, s.prvals⟩ to pr Hlk $$ Htrk
    with ⟨%p', %Hv', Hp, Hpb⟩
  have Heq : p = p' := Option.some.inj (Hv.symm.trans Hv')
  subst Heq
  iframe Hp
  iintro %p'' Hp %Hl %Hok' #Hak' %Hact
  ihave Htrk := Hpb $$ %p'' Hp %Hl
  ihave #Hak'' : □ (⌜s.role = .leader ∧ s.stepfn = stepFuncOf .leader ∧ to ≠ s.lead⌝ -∗
      prAkV (GF := GF) s to p'') $$ []
  · iintro !> %Hg
    obtain ⟨h1, h2, h3⟩ := Hg
    iapply Hak'
    ipureintro; exact ⟨h1, h2, by rw [← Hhl h1 h2]; exact h3⟩
  ihave #Hf2' := prAkW_insert s to p'' $$ Hf2 Hak''
  iapply Hback $$ Htrkf Htrk %(Hok.insert Hok' (fun hl => Hact.prActOk Hhl (Hok.lookup_active hl Hv) hl)) Hf2'

/-- The same, given back at new values, which the state then records -- for a write
(`SentEntries`). (2026-12-01, T2 (A)) F2 at the peer's floor `cf` (`prAkV`), kept for the new value. -/
theorem ownRaftPhysC_pr_upd (r : Loc) (id : w64) (s : NState) (to : w64) (pr : Loc)
    (p : Progress) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜s.progress !! to = some pr⌝ -∗
      ⌜s.prvals !! to = some p⌝ -∗
      ⌜s.role = .leader → PrOkN s.gh.ns s.logst p⌝ ∗
      ∃ cf : Int, ⌜s.role = .leader → s.stepfn = stepFuncOf .leader → to ≠ id → PrAk cf s to p⌝ ∗
      ⌜LogNoWrap s.logst⌝ ∗
      ownProgress pr p ∗
      (∀ p', ownProgress pr p' -∗ ⌜p'.learner = p.learner⌝ -∗
         ⌜s.role = .leader → PrOkN s.gh.ns s.logst p'⌝ -∗
         ⌜s.role = .leader → s.stepfn = stepFuncOf .leader → to ≠ id → PrAk cf s to p'⌝ -∗
         ⌜PrActUpd id s to p p'⌝ -∗
         ownRaftPhysCV c V r id { s with prvals := <[to := p']> s.prvals }) := by
  iintro Hphys %Hlk %Hv
  icases ownRaftPhysC_pr_updV c r id s to pr p $$ Hphys %Hlk %Hv with ⟨%Hok, #Hak, %Hnw, Hp, Hback⟩
  isplitr
  · ipureintro; exact Hok
  by_cases Hg : s.role = .leader ∧ s.stepfn = stepFuncOf .leader ∧ to ≠ id
  · ihave #Hv' := Hak $$ %Hg
    iunfold prAkV at Hv'
    icases Hv' with ⟨%cf, #Hcf, %Hpk⟩
    iexists cf
    isplitr
    · ipureintro; exact fun _ _ _ => Hpk
    isplitr
    · ipureintro; exact Hnw
    iframe Hp
    iintro %p' Hp %Hl %Hok' %Hak' %Hact
    iapply Hback $$ %p' Hp %Hl %Hok' [] %Hact
    iintro !> %Hg'
    iunfold prAkV
    iexists cf
    iframe Hcf
    ipureintro; exact Hak' Hg'.1 Hg'.2.1 Hg'.2.2
  · iexists 0
    isplitr
    · ipureintro; exact fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ Hg
    isplitr
    · ipureintro; exact Hnw
    iframe Hp
    iintro %p' Hp %Hl %Hok' %Hak' %Hact
    iapply Hback $$ %p' Hp %Hl %Hok' [] %Hact
    iintro !> %Hg'
    exact absurd Hg' Hg

/-- The log, at the state `s` records, put back at any state. This is the accessor for
a function that changes the log (`appendEntry`'s `append`, `loadState`'s `committed`,
`newRaft`'s `appliedTo`). -/
theorem ownRaftPhysC_log_at (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ownRaftLog s.log s.logst ∗ ⌜LogGhOk s s.logst⌝ ∗
      (∀ ls', ownRaftLog s.log ls' -∗ ⌜LogGhOk s ls'⌝ -∗
        ⌜s.role = .leader → uint.Z (logLast s.logst) ≤ uint.Z (logLast ls')⌝ -∗
        ⌜s.role = .leader → s.stepfn = stepFuncOf .leader → TermsKept s.term s.logst ls'⌝ -∗
        ownRaftPhysCV c V r id { s with logst := ls' }) := by
  iintro H
  iNamed_physC H
  ihave Hlog : ownRaftLog (GF := GF) s.log s.logst $$ [Hlog]
  · rw [← Hlogp]; iexact Hlog
  iframe Hlog
  isplitr
  · ipureintro; exact ⟨Hgh_unst, fun _ => ⟨rfl, rfl, rfl, Int.le_refl _⟩, rfl, List.Subset.refl _⟩
  iintro %ls' Hlog %Hgh_unst' %Hle' %Hkt'
  ihave #Hnscap := NsCap.of_keep Hgh_unst'.2.1 $$ Hnscap
  ihave #Hscert := qSrcs_mono s.gh.sn (msgs ++ msgsAA) (· ∈ s.logst.ksn) (· ∈ ls'.ksn)
    (fun _ h => Hgh_unst'.2.2.2 h) $$ Hscert
  have Hnsl := Hnsl.of_ghOk Hgh_unst'
  ihave #Hf2 := prAkW_log (GF := GF) s ls' Hkt' $$ Hf2
  have Hgh_unst' := Hgh_unst'.1
  ihave Hlog : ownRaftLog (GF := GF) rv.raftLog' ls' $$ [Hlog]
  · rw [Hlogp]; iexact Hlog
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with logst := ls' } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro c _ _ _ { s with logst := ls' } _ msgs msgsAA lok
    Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum HnoLearner
    HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok Hout_term Hgh_out
    Hgh_unst' Hvoter (Hprok.mono_log Hle') Hnsl (by first | exact Hxf | exact Hxf.term_le Hle) Hlq Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

/-- (D22 S-d3a, 2026-10-21) `ownRaftPhysC_log_at` with the snapshot loan's ghost mirror moved too
(`NGhost.slent`, `NGhost.snp`, `SnpOk`): the `RawNode`'s ghost steps around a snapshot `Ready`
(the receipt's absorption, `Advance`'s end). -/
theorem ownRaftPhysC_log_at_snp (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ownRaftLog s.log s.logst ∗ ⌜LogGhOk s s.logst⌝ ∗
      (∀ (ls' : LogState) (b : Bool) (o : Option SnapTrip), ownRaftLog s.log ls' -∗
        ⌜LogGhOk { s with gh := { s.gh with slent := b, snp := o } } ls'⌝ -∗
        ⌜s.role = .leader → uint.Z (logLast s.logst) ≤ uint.Z (logLast ls')⌝ -∗
        ⌜s.role = .leader → s.stepfn = stepFuncOf .leader → TermsKept s.term s.logst ls'⌝ -∗
        ownRaftPhysCV c V r id { s with logst := ls', gh := { s.gh with slent := b, snp := o } }) := by
  iintro H
  iNamed_physC H
  ihave Hlog : ownRaftLog (GF := GF) s.log s.logst $$ [Hlog]
  · rw [← Hlogp]; iexact Hlog
  iframe Hlog
  isplitr
  · ipureintro; exact ⟨Hgh_unst, fun _ => ⟨rfl, rfl, rfl, Int.le_refl _⟩, rfl, List.Subset.refl _⟩
  iintro %ls' %b %o Hlog %Hgh_unst' %Hle' %Hkt'
  ihave #Hnscap := NsCap.of_keep Hgh_unst'.2.1 $$ Hnscap
  ihave #Hscert := qSrcs_mono s.gh.sn (msgs ++ msgsAA) (· ∈ s.logst.ksn) (· ∈ ls'.ksn)
    (fun _ h => Hgh_unst'.2.2.2 h) $$ Hscert
  have Hnsl := LogNsOk.of_ghOk (s := { s with gh := { s.gh with slent := b, snp := o } }) Hnsl Hgh_unst'
  ihave #Hf2 := prAkW_log (GF := GF) s ls' Hkt' $$ Hf2
  ihave #Hf2 := prAkW_congr (GF := GF) { s with logst := ls' }
    { s with logst := ls', gh := { s.gh with slent := b, snp := o } } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2
  have Hgh_unst' := Hgh_unst'.1
  ihave Hlog : ownRaftLog (GF := GF) rv.raftLog' ls' $$ [Hlog]
  · rw [Hlogp]; iexact Hlog
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with logst := ls', gh := { s.gh with slent := b, snp := o } } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro c _ _ _ { s with logst := ls', gh := { s.gh with slent := b, snp := o } }
    _ msgs msgsAA lok
    Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum HnoLearner
    HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok Hout_term Hgh_out
    Hgh_unst' Hvoter (Hprok.mono_log Hle') Hnsl (by first | exact Hxf | exact Hxf.term_le Hle) Hlq Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

/-- The log at the state `s` records, put back at that same state: for a read through
`ownRaftLog` (a `raftLog` method that keeps its state, a field load through
`ownRaftLog_struct`). The wand gives `ownRaftPhysC` at `s` itself, so no
`ownRaftPhys_eq` is needed afterwards. -/
theorem ownRaftPhysC_log_same (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ownRaftLog s.log s.logst ∗
      (ownRaftLog s.log s.logst -∗ ownRaftPhysCV c V r id s) := by
  iintro H
  icases ownRaftPhysC_log_at c r id s $$ H with ⟨Hlog, %Hgh, Hback⟩
  iframe Hlog
  iintro Hlog
  ihave H := Hback $$ %s.logst Hlog %Hgh %(fun _ => Int.le_refl _) %(fun _ _ => TermsKept.of_eq rfl rfl)
  iapply ownRaftPhysC_eq c r id _ _ (by cases s; rfl) $$ H

/-! #### The acknowledgement's windows (D22 S-d2, 2026-10-21): `ownRaftPhysCVW`'s accessors -/

/-- A quiet raft struct is one with the windows admitted. -/
theorem ownRaftPhysCV_toW (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗ ownRaftPhysCVW c V r id s := by
  iintro H
  iNamed_physC H
  ihave Hlog := ownRaftLog_toW _ _ $$ Hlog
  resealCW c s

/-- `ownRaftPhysC_log_at`, put back in the windows: for the acknowledgement's arm of `Step`, which
opens the `sapp` window on the log (`ownRaftLog_sapp`) before its `stableTo`. -/
theorem ownRaftPhysC_log_atW (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ownRaftLog s.log s.logst ∗ ⌜LogGhOk s s.logst⌝ ∗
      (∀ ls', ownRaftLogW s.log ls' -∗ ⌜LogGhOk s ls'⌝ -∗
        ⌜s.role = .leader → uint.Z (logLast s.logst) ≤ uint.Z (logLast ls')⌝ -∗
        ⌜s.role = .leader → s.stepfn = stepFuncOf .leader → TermsKept s.term s.logst ls'⌝ -∗
        ownRaftPhysCVW c V r id { s with logst := ls' }) := by
  iintro H
  iNamed_physC H
  ihave Hlog : ownRaftLog (GF := GF) s.log s.logst $$ [Hlog]
  · rw [← Hlogp]; iexact Hlog
  iframe Hlog
  isplitr
  · ipureintro; exact ⟨Hgh_unst, fun _ => ⟨rfl, rfl, rfl, Int.le_refl _⟩, rfl, List.Subset.refl _⟩
  iintro %ls' Hlog %Hgh_unst' %Hle' %Hkt'
  ihave #Hnscap := NsCap.of_keep Hgh_unst'.2.1 $$ Hnscap
  ihave #Hscert := qSrcs_mono s.gh.sn (msgs ++ msgsAA) (· ∈ s.logst.ksn) (· ∈ ls'.ksn)
    (fun _ h => Hgh_unst'.2.2.2 h) $$ Hscert
  have Hnsl := Hnsl.of_ghOk Hgh_unst'
  ihave #Hf2 := prAkW_log (GF := GF) s ls' Hkt' $$ Hf2
  have Hgh_unst' := Hgh_unst'.1
  ihave Hlog : ownRaftLogW (GF := GF) rv.raftLog' ls' $$ [Hlog]
  · rw [Hlogp]; iexact Hlog
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with logst := ls' } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCVW_intro c _ _ _ { s with logst := ls' } _ msgs msgsAA lok
    Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum HnoLearner
    HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok Hout_term Hgh_out
    Hgh_unst' Hvoter (Hprok.mono_log Hle') Hnsl (by first | exact Hxf | exact Hxf.term_le Hle) Hlq Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

/-- The log in the windows, put back at any state in them. -/
theorem ownRaftPhysCVW_log_at (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCVW (GF := GF) c V r id s -∗
      ownRaftLogW s.log s.logst ∗ ⌜LogGhOk s s.logst⌝ ∗
      (∀ ls', ownRaftLogW s.log ls' -∗ ⌜LogGhOk s ls'⌝ -∗
        ⌜s.role = .leader → uint.Z (logLast s.logst) ≤ uint.Z (logLast ls')⌝ -∗
        ⌜s.role = .leader → s.stepfn = stepFuncOf .leader → TermsKept s.term s.logst ls'⌝ -∗
        ownRaftPhysCVW c V r id { s with logst := ls' }) := by
  iintro H
  iNamed_physCW H
  ihave Hlog : ownRaftLogW (GF := GF) s.log s.logst $$ [Hlog]
  · rw [← Hlogp]; iexact Hlog
  iframe Hlog
  isplitr
  · ipureintro; exact ⟨Hgh_unst, fun _ => ⟨rfl, rfl, rfl, Int.le_refl _⟩, rfl, List.Subset.refl _⟩
  iintro %ls' Hlog %Hgh_unst' %Hle' %Hkt'
  ihave #Hnscap := NsCap.of_keep Hgh_unst'.2.1 $$ Hnscap
  ihave #Hscert := qSrcs_mono s.gh.sn (msgs ++ msgsAA) (· ∈ s.logst.ksn) (· ∈ ls'.ksn)
    (fun _ h => Hgh_unst'.2.2.2 h) $$ Hscert
  have Hnsl := Hnsl.of_ghOk Hgh_unst'
  ihave #Hf2 := prAkW_log (GF := GF) s ls' Hkt' $$ Hf2
  have Hgh_unst' := Hgh_unst'.1
  ihave Hlog : ownRaftLogW (GF := GF) rv.raftLog' ls' $$ [Hlog]
  · rw [Hlogp]; iexact Hlog
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with logst := ls' } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCVW_intro c _ _ _ { s with logst := ls' } _ msgs msgsAA lok
    Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum HnoLearner
    HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok Hout_term Hgh_out
    Hgh_unst' Hvoter (Hprok.mono_log Hle') Hnsl (by first | exact Hxf | exact Hxf.term_le Hle) Hlq Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

/-- The log in the windows, put back quiet: the struct is then quiet too. -/
theorem ownRaftPhysCVW_log_atQ (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCVW (GF := GF) c V r id s -∗
      ownRaftLogW s.log s.logst ∗ ⌜LogGhOk s s.logst⌝ ∗
      (∀ ls', ownRaftLog s.log ls' -∗ ⌜LogGhOk s ls'⌝ -∗
        ⌜s.role = .leader → uint.Z (logLast s.logst) ≤ uint.Z (logLast ls')⌝ -∗
        ⌜s.role = .leader → s.stepfn = stepFuncOf .leader → TermsKept s.term s.logst ls'⌝ -∗
        ownRaftPhysCV c V r id { s with logst := ls' }) := by
  iintro H
  iNamed_physCW H
  ihave Hlog : ownRaftLogW (GF := GF) s.log s.logst $$ [Hlog]
  · rw [← Hlogp]; iexact Hlog
  iframe Hlog
  isplitr
  · ipureintro; exact ⟨Hgh_unst, fun _ => ⟨rfl, rfl, rfl, Int.le_refl _⟩, rfl, List.Subset.refl _⟩
  iintro %ls' Hlog %Hgh_unst' %Hle' %Hkt'
  ihave #Hnscap := NsCap.of_keep Hgh_unst'.2.1 $$ Hnscap
  ihave #Hscert := qSrcs_mono s.gh.sn (msgs ++ msgsAA) (· ∈ s.logst.ksn) (· ∈ ls'.ksn)
    (fun _ h => Hgh_unst'.2.2.2 h) $$ Hscert
  have Hnsl := Hnsl.of_ghOk Hgh_unst'
  ihave #Hf2 := prAkW_log (GF := GF) s ls' Hkt' $$ Hf2
  have Hgh_unst' := Hgh_unst'.1
  ihave Hlog : ownRaftLog (GF := GF) rv.raftLog' ls' $$ [Hlog]
  · rw [Hlogp]; iexact Hlog
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with logst := ls' } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro c _ _ _ { s with logst := ls' } _ msgs msgsAA lok
    Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum HnoLearner
    HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok Hout_term Hgh_out
    Hgh_unst' Hvoter (Hprok.mono_log Hle') Hnsl (by first | exact Hxf | exact Hxf.term_le Hle) Hlq Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

theorem ownRaftPhysCVW_eq (r : Loc) (id : w64) (s1 s2 : NState) :
    s1 = s2 → ⊢ ownRaftPhysCVW (GF := GF) c V r id s1 -∗ ownRaftPhysCVW c V r id s2 := by
  intro H; subst H; iintro H; iexact H

/-- The log's location, in the windows. -/
theorem raft.wp_load_raftLogCW (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhysCVW (GF := GF) c V r id s }}
      (App (Val (GoInstruction (GoLoad (go.GoType.PointerType raftLog.ty))))
        (Val #(r.[raft, go!"raftLog"])))
    {{ RET #s.log; ownRaftPhysCVW c V r id s }} := by
  iintro %Φ H HΦ
  iNamed_physCW H
  wp_apply wp_load_access _ rv.raftLog' _ (raftOwn_access_load_raftLog _ _) $$ Hr as Hr
  rw [show (#rv.raftLog' : val) = #s.log by rw [Hlogp]]; iapply HΦ; resealCW c s

/-- The ghost flag `unst` holds of the log (2026-10-10, `NGhost`), read out. -/
theorem ownRaftPhysC_gh (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗ ⌜LogGhOk s s.logst⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  icases ownRaftPhysC_log_at c r id s $$ H with ⟨Hlog, %Hgh, Hback⟩
  isplitr
  · ipureintro; exact Hgh
  ihave H := Hback $$ %s.logst Hlog %Hgh %(fun _ => Int.le_refl _) %(fun _ _ => TermsKept.of_eq rfl rfl)
  iapply ownRaftPhysC_eq c r id _ _ (by cases s; rfl) $$ H

/-- `r.msgs`, append-only: a message appended joins the abstract outbox (at the end, up to
permutation -- see `Houtbox`) as whatever `msgAbs` says it contributes: nothing for a type the
model does not describe, else its abstraction. (Stage R4: the queue holds pointers; the
appended one, `l'`, is owned, holding `st'`, and the queue keeps it.) -/
theorem ownRaftPhysC_msgs (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ∃ (sl : GoSlice) (ls : List Loc), r.[raft, go!"msgs"] ↦ sl ∗ sl ↦* ls ∗
        ownSliceCap Loc sl (DFrac.own 1) ∗
        (∀ (sl' : GoSlice) (l' : Loc) (st' : MsgSt) (a : Option Msg),
           r.[raft, go!"msgs"] ↦ sl' -∗ sl' ↦* (ls ++ [l']) -∗
           ownSliceCap Loc sl' (DFrac.own 1) -∗
           msgOwnZ s.gh.sn.sz l' (DFrac.own 1) st' -∗ ⌜msgAbs st' a⌝ -∗
           ⌜OutTermOk s.term s.gh.tc st'.msg⌝ -∗
           -- (2026-10-19, D21 M3) no snapshot in the no-snapshot mode
           ⌜s.gh.ns = true → ∀ x ∈ a.toList, x.ty ≠ .snap⌝ -∗
           -- (raft-final, 2026-10-29, U7) the shape raft sends, a `MsgApp` the node's own, a
           -- stamped transfer request recorded (`XfOk`; until then the modes' facts, D21 M2r)
           ⌜SentMsgShape st' ∧ replicationFrom id st' ∧
             (st'.msg.Type' = MsgTransferLeader →
               (s.gh.xw !! (st'.msg.To', st'.msg.Term')).isSome) ∧
             -- (2026-11-12, trace-check implementation step 3) at a traced node of a described type
             (s.gh.tr.isSome → mtypeOf st'.msg.Type' ≠ none) ∧
             -- (2026-11-24, #33 S4) until a transfer request is stepped, of a described type
             (s.gh.xs = false → mtypeOf st'.msg.Type' ≠ none) ∧
             -- (antithesis parity B1, Q3) an untyped message's sender, destination and term
             XQOk id s st' ∧
             -- (2026-11-24, the lifetime law) a `MsgSnap` past the attachment's term floor (`LifeOk`)
             (st'.msg.Type' = MsgSnap → uint.Z s.gh.sn.t0 < uint.Z st'.msg.Term')⌝ -∗
           -- (2026-11-01, durability stage II (m)) not self-addressed (`send`'s panic); (2026-11-12,
           -- trace-check step 4) no append response (`send` routes responses to `msgsAfterAppend`)
           ⌜st'.msg.To' ≠ id ∧ st'.msg.Type' ≠ MsgAppResp⌝ -∗
           -- (D22 S-b′3) the message's certificate's source
           tsSrc s.gh.sn st'.msg.Type' st'.snap (· ∈ s.logst.ksn) -∗
           -- (2026-11-09, Q8 stage 1 slice 5) the message recorded as just queued (`NGhost.lq`), for
           -- `send`'s trace hook (`ownRaftPhysC_lq_lend`); `send` pops it (`ownRaftPhysC_lq_pop`)
           ownRaftPhysCV (GF := GF) c V r id
             { s with outbox := s.outbox ++ absList [a], gh := { s.gh with lq := (l', st') :: s.gh.lq } }) := by
  iintro H
  iNamed_physC H
  icases raft_split_msgs r rv $$ Hr with ⟨Hf, Hback⟩
  iexists rv.msgs', msgs.map QMsg.loc
  iframe Hf Hmsgs Hmsgs_cap
  iintro %sl' %l' %st' %a Hf Hmsgs Hmsgs_cap Hm %Ha %Hot %Hans %Hxq %Hto #Hq
  have HmsgsAA_ok : QOk id s.term (msgs ++ [(⟨l', st'⟩ : QMsg)]) msgsAA := by
    refine ⟨HmsgsAA_ok.1, fun m Hm => ?_⟩
    rcases List.mem_append.1 Hm with Hm | Hm
    · exact HmsgsAA_ok.2 m Hm
    · rw [List.mem_singleton.1 Hm]; exact Hto
  ihave #Hscert : qSrcs (GF := GF) s.gh.sn ((msgs ++ [(⟨l', st'⟩ : QMsg)]) ++ msgsAA) (· ∈ s.logst.ksn) $$ []
  · icases (qSrcs_app (GF := GF) s.gh.sn msgs msgsAA (· ∈ s.logst.ksn)).1 $$ Hscert with ⟨#H1, #H2⟩
    iapply (qSrcs_app (GF := GF) s.gh.sn _ msgsAA (· ∈ s.logst.ksn)).2
    iframe H2
    iapply (qSrcs_app (GF := GF) s.gh.sn msgs _ (· ∈ s.logst.ksn)).2
    iframe H1
    unfold qSrcs
    iapply (BigSepL.bigSepL_singleton (Φ := fun _ q => qSrc (GF := GF) s.gh.sn q (· ∈ s.logst.ksn))).2
    unfold qSrc; iexact Hq
  have Hxf' : XfOk id s ((msgs ++ [(⟨l', st'⟩ : QMsg)]) ++ msgsAA) :=
    Hxf.snoc (q := ⟨l', st'⟩) Hxq.1 Hxq.2.1 Hxq.2.2.1 Hxq.2.2.2.1 Hxq.2.2.2.2.1 Hxq.2.2.2.2.2.1 Hxq.2.2.2.2.2.2 _ (fun m hm => by
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with (hm | rfl) | hm
      · exact .inl (List.mem_append_left _ hm)
      · exact .inr rfl
      · exact .inl (List.mem_append_right _ hm))
  have Hnsl := LogNsOk.of_outbox (s.outbox ++ absList [a]) Hnsl (fun h m hm => by
    rcases List.mem_append.1 hm with hm | hm
    · exact .inl hm
    · right; apply Hans h; cases a <;> simp_all [absList])
  have Hout_term' : ∀ m ∈ (msgs ++ [(⟨l', st'⟩ : QMsg)]) ++ msgsAA,
      OutTermOk s.term s.gh.tc m.st.msg := by
    intro m Hm
    simp only [List.mem_append, List.mem_singleton] at Hm
    rcases Hm with (Hm | rfl) | Hm
    · exact Hout_term m (List.mem_append_left _ Hm)
    · exact Hot
    · exact Hout_term m (List.mem_append_right _ Hm)
  ihave Hr := Hback $$ %sl' Hf
  ihave Hmsgs : (sl' ↦* (msgs ++ [(⟨l', st'⟩ : QMsg)]).map QMsg.loc : IProp GF) $$ [Hmsgs]
  · simp only [List.map_append, List.map_cons, List.map_nil]; iexact Hmsgs
  ihave Houtbox := outboxRel_snoc _ _ _ ⟨l', st'⟩ a $$ Houtbox [Hm]
  · unfold msgQ; iframe Hm; ipureintro; exact Ha
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with outbox := s.outbox ++ absList [a], gh := { s.gh with lq := (l', st') :: s.gh.lq } } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro c _ _ _
      { s with outbox := s.outbox ++ absList [a], gh := { s.gh with lq := (l', st') :: s.gh.lq } }
      { rv with msgs' := sl' } (msgs ++ [(⟨l', st'⟩ : QMsg)]) msgsAA lok
    Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum HnoLearner
    HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok Hout_term'
    (by simp only [List.length_append, List.length_singleton]; omega) Hgh_unst Hvoter
    (Hprok.of_fields rfl rfl rfl) Hnsl Hxf' (Hlq.snoc ⟨l', st'⟩) Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

/-- `r.msgsAfterAppend`, likewise; the appended message is `AAMsgOk`. -/
theorem ownRaftPhysC_msgsAA (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ∃ (sl : GoSlice) (ls : List Loc), r.[raft, go!"msgsAfterAppend"] ↦ sl ∗ sl ↦* ls ∗
        ownSliceCap Loc sl (DFrac.own 1) ∗
        (∀ (sl' : GoSlice) (l' : Loc) (st' : MsgSt) (a : Option Msg),
           r.[raft, go!"msgsAfterAppend"] ↦ sl' -∗
           sl' ↦* (ls ++ [l']) -∗
           ownSliceCap Loc sl' (DFrac.own 1) -∗
           msgOwnZ s.gh.sn.sz l' (DFrac.own 1) st' -∗ ⌜msgAbs st' a⌝ -∗
           ⌜AAMsgOk id s.term st'⌝ -∗
           ⌜OutTermOk s.term s.gh.tc st'.msg⌝ -∗
           -- (2026-10-19, D21 M3) no snapshot in the no-snapshot mode
           ⌜s.gh.ns = true → ∀ x ∈ a.toList, x.ty ≠ .snap⌝ -∗
           -- (raft-final, 2026-10-29, U7) the shape raft sends, a `MsgApp` the node's own, a
           -- stamped transfer request recorded (`XfOk`; until then the modes' facts, D21 M2r)
           ⌜SentMsgShape st' ∧ replicationFrom id st' ∧
             (st'.msg.Type' = MsgTransferLeader →
               (s.gh.xw !! (st'.msg.To', st'.msg.Term')).isSome) ∧
             -- (2026-11-12, trace-check implementation step 3) at a traced node of a described type
             (s.gh.tr.isSome → mtypeOf st'.msg.Type' ≠ none) ∧
             -- (2026-11-24, #33 S4) until a transfer request is stepped, of a described type
             (s.gh.xs = false → mtypeOf st'.msg.Type' ≠ none) ∧
             -- (antithesis parity B1, Q3) an untyped message's sender, destination and term
             XQOk id s st' ∧
             -- (2026-11-24, the lifetime law) a `MsgSnap` past the attachment's term floor (`LifeOk`)
             (st'.msg.Type' = MsgSnap → uint.Z s.gh.sn.t0 < uint.Z st'.msg.Term')⌝ -∗
           -- (D22 S-b′3) the message's certificate's source
           tsSrc s.gh.sn st'.msg.Type' st'.snap (· ∈ s.logst.ksn) -∗
           -- (2026-11-09, Q8 stage 1 slice 5) the message recorded as just queued (`NGhost.lq`), for
           -- `send`'s trace hook (`ownRaftPhysC_lq_lend`); `send` pops it (`ownRaftPhysC_lq_pop`)
           ownRaftPhysCV (GF := GF) c V r id
             { s with outbox := s.outbox ++ absList [a], gh := { s.gh with lq := (l', st') :: s.gh.lq } }) := by
  iintro H
  iNamed_physC H
  icases raft_split_msgsAA r rv $$ Hr with ⟨Hf, Hback⟩
  iexists rv.msgsAfterAppend', msgsAA.map QMsg.loc
  iframe Hf HmsgsAA HmsgsAA_cap
  iintro %sl' %l' %st' %a Hf HmsgsAA HmsgsAA_cap Hm %Ha %Hok %Hot %Hans %Hxq #Hq
  ihave #Hscert : qSrcs (GF := GF) s.gh.sn (msgs ++ (msgsAA ++ [(⟨l', st'⟩ : QMsg)])) (· ∈ s.logst.ksn) $$ []
  · icases (qSrcs_app (GF := GF) s.gh.sn msgs msgsAA (· ∈ s.logst.ksn)).1 $$ Hscert with ⟨#H1, #H2⟩
    iapply (qSrcs_app (GF := GF) s.gh.sn msgs _ (· ∈ s.logst.ksn)).2
    iframe H1
    iapply (qSrcs_app (GF := GF) s.gh.sn msgsAA _ (· ∈ s.logst.ksn)).2
    iframe H2
    unfold qSrcs
    iapply (BigSepL.bigSepL_singleton (Φ := fun _ q => qSrc (GF := GF) s.gh.sn q (· ∈ s.logst.ksn))).2
    unfold qSrc; iexact Hq
  have Hxf' : XfOk id s (msgs ++ (msgsAA ++ [(⟨l', st'⟩ : QMsg)])) :=
    Hxf.snoc (q := ⟨l', st'⟩) Hxq.1 Hxq.2.1 Hxq.2.2.1 Hxq.2.2.2.1 Hxq.2.2.2.2.1 Hxq.2.2.2.2.2.1 Hxq.2.2.2.2.2.2 _ (fun m hm => by
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm | rfl
      · exact .inl (List.mem_append_left _ hm)
      · exact .inl (List.mem_append_right _ hm)
      · exact .inr rfl)
  have Hnsl := LogNsOk.of_outbox (s.outbox ++ absList [a]) Hnsl (fun h m hm => by
    rcases List.mem_append.1 hm with hm | hm
    · exact .inl hm
    · right; apply Hans h; cases a <;> simp_all [absList])
  have Hout_term' : ∀ m ∈ msgs ++ (msgsAA ++ [(⟨l', st'⟩ : QMsg)]),
      OutTermOk s.term s.gh.tc m.st.msg := by
    intro m Hm
    simp only [List.mem_append, List.mem_singleton] at Hm
    rcases Hm with Hm | Hm | rfl
    · exact Hout_term m (List.mem_append_left _ Hm)
    · exact Hout_term m (List.mem_append_right _ Hm)
    · exact Hot
  have HmsgsAA_ok' : QOk id s.term msgs (msgsAA ++ [(⟨l', st'⟩ : QMsg)]) := by
    refine ⟨fun m Hm => ?_, HmsgsAA_ok.2⟩
    rcases List.mem_append.1 Hm with Hm | Hm
    · exact HmsgsAA_ok.1 m Hm
    · rw [List.mem_singleton.1 Hm]; exact Hok
  ihave Hr := Hback $$ %sl' Hf
  ihave HmsgsAA : (sl' ↦* (msgsAA ++ [(⟨l', st'⟩ : QMsg)]).map QMsg.loc : IProp GF) $$ [HmsgsAA]
  · simp only [List.map_append, List.map_cons, List.map_nil]; iexact HmsgsAA
  ihave Houtbox := outboxRel_snocAA _ _ _ ⟨l', st'⟩ a $$ Houtbox [Hm]
  · unfold msgQ; iframe Hm; ipureintro; exact Ha
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with outbox := s.outbox ++ absList [a], gh := { s.gh with lq := (l', st') :: s.gh.lq } } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro c _ _ _
      { s with outbox := s.outbox ++ absList [a], gh := { s.gh with lq := (l', st') :: s.gh.lq } }
      { rv with msgsAfterAppend' := sl' } msgs (msgsAA ++ [(⟨l', st'⟩ : QMsg)]) lok
    Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum HnoLearner
    HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok' Hout_term'
    (by simp only [List.length_append, List.length_singleton]; omega) Hgh_unst Hvoter
    (Hprok.of_fields rfl rfl rfl) Hnsl Hxf' (Hlq.snocAA ⟨l', st'⟩) Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

/-- The `readOnly` object (2026-10-12: at `s.rd.ro`, and back at any record, which the state
then records). `reset` replaces it; `bcastHeartbeat` reads its context. -/
theorem ownRaftPhysC_readOnly (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ∃ (ro : Loc),
        r.[raft, go!"readOnly"] ↦ ro ∗ ownReadOnly s.gh.sn.sz ro s.rd.ro ∗
        (∀ (ro' : Loc) (rr' : ReadOnly),
           r.[raft, go!"readOnly"] ↦ ro' -∗ ownReadOnly s.gh.sn.sz ro' rr' -∗
           ownRaftPhysCV c V r id { s with rd := { s.rd with ro := rr' } }) := by
  iintro H
  iNamed_physC H
  iunfold ownRaftMisc at Hmisc
  iNamed Hmisc
  icases raft_split_readOnly r rv $$ Hr with ⟨Hf, Hback⟩
  iexists rv.readOnly'
  iframe Hf Hro_obj
  iintro %ro' %rr' Hf Hro_obj
  ihave Hr := Hback $$ %ro' Hf
  ihave Hmisc : ownRaftMisc (GF := GF) s.gh.sn.sz rv.readStates' ro' rv.pendingReadIndexMessages'
      { s.rd with ro := rr' } $$ [HreadStates HreadStates_cap Hro_obj Hpri Hpri_cap]
  · unfold ownRaftMisc
    simp only [named]
    iframe HreadStates HreadStates_cap Hro_obj Hpri Hpri_cap
  resealC c { s with rd := { s.rd with ro := rr' } }

/-- The tracker and the `readOnly` object together (2026-10-13): `stepLeader`'s
`r.readOnly.maybeAdvance(r.trk.Voters)` lends the tracker's voter map to the read-only
object's method. Back at any tracker value (same tally, progress map and values) and any
read-only record, which the state then records. -/
theorem ownRaftPhysC_readOnly_trk (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ∃ (tv : tracker.ProgressTracker) (ro : Loc),
        r.[raft, go!"trk"] ↦ tv ∗
        ownTrackerC c tv ⟨s.votes, s.progress, s.prvals⟩ ∗
        r.[raft, go!"readOnly"] ↦ ro ∗ ownReadOnly s.gh.sn.sz ro s.rd.ro ∗
        (∀ (tv' : tracker.ProgressTracker) (ro' : Loc) (rr' : ReadOnly),
           r.[raft, go!"trk"] ↦ tv' -∗
           ownTrackerC c tv' ⟨s.votes, s.progress, s.prvals⟩ -∗
           r.[raft, go!"readOnly"] ↦ ro' -∗ ownReadOnly s.gh.sn.sz ro' rr' -∗
           ownRaftPhysCV c V r id { s with rd := { s.rd with ro := rr' } }) := by
  iintro H
  iNamed_physC H
  iunfold ownRaftMisc at Hmisc
  iNamed Hmisc
  icases raft_split_trk_readOnly r rv $$ Hr with ⟨Hft, Hf, Hback⟩
  iexists rv.trk', rv.readOnly'
  iframe Hft Htrk Hf Hro_obj
  iintro %tv' %ro' %rr' Hft Htrk Hf Hro_obj
  ihave Hr := Hback $$ %tv' %ro' Hft Hf
  ihave Hmisc : ownRaftMisc (GF := GF) s.gh.sn.sz rv.readStates' ro' rv.pendingReadIndexMessages'
      { s.rd with ro := rr' } $$ [HreadStates HreadStates_cap Hro_obj Hpri Hpri_cap]
  · unfold ownRaftMisc
    simp only [named]
    iframe HreadStates HreadStates_cap Hro_obj Hpri Hpri_cap
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with rd := { s.rd with ro := rr' } } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro c _ r id { s with rd := { s.rd with ro := rr' } }
      { rv with trk' := tv', readOnly' := ro' } msgs msgsAA lok
    Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum HnoLearner
    HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok Hout_term Hgh_out Hgh_unst Hvoter
    Hprok Hnsl (by first | exact Hxf | exact Hxf.term_le Hle) Hlq Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

/-- The three read-index fields with what hangs off them (2026-10-12), back at any values
and any read state, which the state then records. -/
theorem ownRaftPhysC_misc (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ∃ (rs : GoSlice) (ro : Loc) (pr : GoSlice),
        r.[raft, go!"readStates"] ↦ rs ∗ r.[raft, go!"readOnly"] ↦ ro ∗
        r.[raft, go!"pendingReadIndexMessages"] ↦ pr ∗
        ownRaftMisc s.gh.sn.sz rs ro pr s.rd ∗
        (∀ (rs' : GoSlice) (ro' : Loc) (pr' : GoSlice) (rd' : RdState),
           r.[raft, go!"readStates"] ↦ rs' -∗ r.[raft, go!"readOnly"] ↦ ro' -∗
           r.[raft, go!"pendingReadIndexMessages"] ↦ pr' -∗
           ownRaftMisc s.gh.sn.sz rs' ro' pr' rd' -∗
           ownRaftPhysCV c V r id { s with rd := rd' }) := by
  iintro H
  iNamed_physC H
  icases raft_split_misc r rv $$ Hr with ⟨Hf1, Hf2, Hf3, Hback⟩
  iexists rv.readStates', rv.readOnly', rv.pendingReadIndexMessages'
  iframe Hf1 Hf2 Hf3 Hmisc
  iintro %rs' %ro' %pr' %rd' Hf1 Hf2 Hf3 Hmisc
  ihave Hr := Hback $$ %rs' %ro' %pr' Hf1 Hf2 Hf3
  resealC c { s with rd := rd' }

/-- (2026-11-09, trace-check Q8 stage 1 slice 5) **A just-queued message, lent out of raft's state**
(`NGhost.lq`, `LqOk`): the message `send` queued and recorded, back at the same state. What lends
`send`'s message to its trace hook, which runs after the message is queued (`MsgLend`, `TracedMsg.lean`). -/
theorem ownRaftPhysC_lq_lend (r : Loc) (id : w64) (s : NState) (l : Loc) (st : MsgSt)
    (h : (l, st) ∈ s.gh.lq) :
    ownRaftPhysCV (GF := GF) c V r id s ⊢
      msgOwn l dqh st ∗ (msgOwn l dqh st -∗ ownRaftPhysCV c V r id s) := by
  iintro H
  iNamed_physC H
  icases outboxRel_lend s.outbox msgs msgsAA ⟨l, st⟩ (Hlq _ h) $$ Houtbox with ⟨Hm, Hb⟩
  iframe Hm
  iintro Hm
  ihave Houtbox := Hb $$ Hm
  resealC c s

/-- (2026-11-09, trace-check Q8 stage 1 slice 5) **The newest just-queued message forgotten**
(`NGhost.lq`): what `send` does before it returns, back to its caller's record. -/
theorem ownRaftPhysC_lq_pop (r : Loc) (id : w64) (s : NState) :
    ownRaftPhysCV (GF := GF) c V r id s ⊢
      ownRaftPhysCV c V r id { s with gh := { s.gh with lq := s.gh.lq.tail } } := by
  iintro H
  iNamed_physC H
  have Hlq := Hlq.tail
  resealC c { s with gh := { s.gh with lq := s.gh.lq.tail } }

/-- Rocq `own_raft_phys_view`: the struct open for `RawNode.Ready` (see
`raft_split_view`). Since 2026-10-13 with the `ReadState`s' slice (read-only, and its
capacity), and `Hclose` takes `readStates` back at any slice and any read state that
changes only the `ReadState`s (`acceptReady` sets the field to `nil`). -/
theorem ownRaftPhysC_view (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      iprop(∃ (rs sl1 sl2 : GoSlice) (ms1 ms2 : List QMsg),
        "#Hf_id" ∷ r.[raft, go!"id"] ↦□ id ∗
        "Hf_Term" ∷ r.[raft, go!"Term"] ↦ s.term ∗
        "Hf_Vote" ∷ r.[raft, go!"Vote"] ↦ s.vote ∗
        "Hf_readStates" ∷ r.[raft, go!"readStates"] ↦ rs ∗
        "%Hrs" ∷ ⌜s.rd.states.length = sint.nat rs.len ∧ 0 ≤ sint.Z rs.len⌝ ∗
        "#HreadStates" ∷ readStatesPts rs s.rd.states ∗
        "HreadStates_cap" ∷ ownSliceCap ReadState rs (DFrac.own 1) ∗
        "Hf_raftLog" ∷ r.[raft, go!"raftLog"] ↦ s.log ∗
        "Hf_state" ∷ r.[raft, go!"state"] ↦ stateW64 s.role ∗
        "Hf_lead" ∷ r.[raft, go!"lead"] ↦ s.lead ∗
        "Hf_msgs" ∷ r.[raft, go!"msgs"] ↦ sl1 ∗ "Hmsgs" ∷ sl1 ↦* ms1.map QMsg.loc ∗
        "Hmsgs_cap" ∷ ownSliceCap Loc sl1 (DFrac.own 1) ∗
        "Hf_msgsAA" ∷ r.[raft, go!"msgsAfterAppend"] ↦ sl2 ∗ "HmsgsAA" ∷ sl2 ↦* ms2.map QMsg.loc ∗
        "HmsgsAA_cap" ∷ ownSliceCap Loc sl2 (DFrac.own 1) ∗
        "Houtbox" ∷ outboxRel s.gh.sn.sz s.outbox ms1 ms2 ∗
        "%HmsgsAA_ok" ∷ ⌜QOk id s.term ms1 ms2⌝ ∗
        "%Hout_term" ∷ ⌜∀ m ∈ ms1 ++ ms2, OutTermOk s.term s.gh.tc m.st.msg⌝ ∗
        "%Hgh_out" ∷ ⌜s.gh.outlb ≤ ms1.length + ms2.length⌝ ∗
        "%Hgh_unst" ∷ ⌜LogGhOk s s.logst⌝ ∗
        -- (2026-10-19, D21 M2r) the modes' facts of the queues
        "%Hxf" ∷ ⌜XfOk id s (ms1 ++ ms2)⌝ ∗
        -- (2026-11-09, Q8 stage 1 slice 5) the messages `send` has just queued (`NGhost.lq`)
        "%Hlq" ∷ ⌜LqOk s.gh.lq ms1 ms2⌝ ∗
        -- (D22 S-b′3) their certificates' source
        "#Hscert" ∷ qSrcs s.gh.sn (ms1 ++ ms2) (· ∈ s.logst.ksn) ∗
        "Hlog" ∷ ownRaftLog s.log s.logst ∗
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
            -- (2026-10-19, D21 M3) the no-snapshot mode kept, with the log's boundary, its pending
            -- snapshot and its storage
            ⌜g.ns = s.gh.ns ∧ LogNsKeep s ls' ∧ ∀ m ∈ o, m ∈ s.outbox⌝ -∗
            ⌜s.role = .leader → uint.Z (logLast s.logst) ≤ uint.Z (logLast ls')⌝ -∗
            -- (2026-11-30, T2 stage 2: F2) at a leader stepping as one, its terms kept and `NGhost.ak`
            ⌜s.role = .leader → s.stepfn = stepFuncOf .leader →
              TermsKept s.term s.logst ls' ∧ g.ak = s.gh.ak ∧ g.pe = s.gh.pe⌝ -∗
            -- (2026-10-19, D21 M2r) the modes' facts of the new queues
            ⌜XfOk id { s with outbox := o, logst := ls', gh := g, rd := rd' } (ms1' ++ ms2')⌝ -∗
            qSrcs g.sn (ms1' ++ ms2') (· ∈ ls'.ksn) -∗
            -- (2026-11-09, Q8 stage 0) the trace mode kept
            ⌜g.tr = s.gh.tr⌝ -∗
            -- (2026-11-09, Q8 stage 1 slice 5) the messages `send` has just queued, queued (`LqOk`):
            -- a closure that drains the queues needs `g.lq = []`, which the `RawNode` predicates record
            ⌜LqOk g.lq ms1' ms2'⌝ -∗
            ownRaftLog s.log ls' -∗
            ownRaftPhysCV c V r id { s with outbox := o, logst := ls', gh := g, rd := rd' })) := by
  iintro H
  iNamed_physC H
  iunfold ownRaftMisc at Hmisc
  iNamed Hmisc
  ihave #HreadStates := HreadStates
  ihave %Hrl := readStatesPts_len _ _ $$ HreadStates
  icases raft_split_view r rv $$ Hr with
    ⟨Hfid, HfTerm, HfVote, Hfrs, Hflog, Hfst, Hfm, Hfma, Hfld, Hback⟩
  ihave #Hfid : r.[raft, go!"id"] ↦□ id $$ [Hfid]
  · rw [← Hid]; iexact Hfid
  ihave HfTerm : r.[raft, go!"Term"] ↦ s.term $$ [HfTerm]
  · rw [← Hterm]; iexact HfTerm
  ihave HfVote : r.[raft, go!"Vote"] ↦ s.vote $$ [HfVote]
  · rw [← Hvote]; iexact HfVote
  ihave Hflog : r.[raft, go!"raftLog"] ↦ s.log $$ [Hflog]
  · rw [← Hlogp]; iexact Hflog
  ihave Hfst : r.[raft, go!"state"] ↦ stateW64 s.role $$ [Hfst]
  · rw [← Hstate]; iexact Hfst
  ihave Hfld : r.[raft, go!"lead"] ↦ s.lead $$ [Hfld]
  · rw [← Hlead]; iexact Hfld
  ihave Hlog : ownRaftLog (GF := GF) s.log s.logst $$ [Hlog]
  · rw [← Hlogp]; iexact Hlog
  iexists rv.readStates', rv.msgs', rv.msgsAfterAppend', msgs, msgsAA
  simp only [named]
  iframe Hfid HfTerm HfVote Hfrs Hflog Hfst Hfld Hfm Hfma Hmsgs Hmsgs_cap HmsgsAA
    HmsgsAA_cap Houtbox Hlog HreadStates HreadStates_cap Hscert
  isplitr
  · ipureintro; exact Hrl
  isplitr
  · ipureintro; exact HmsgsAA_ok
  isplitr
  · ipureintro; exact Hout_term
  isplitr
  · ipureintro; exact Hgh_out
  isplitr
  · ipureintro; exact ⟨Hgh_unst, fun _ => ⟨rfl, rfl, rfl, Int.le_refl _⟩, rfl, List.Subset.refl _⟩
  isplitr
  · ipureintro; exact Hxf
  isplitr
  · ipureintro; exact Hlq
  iintro %sl1' %sl2' %ms1' %ms2' %o %ls' %g %rs' %rd' HfTerm HfVote Hfrs Hrs' Hrs'_cap
    %Hrd' Hflog Hfst Hfld Hfm Hmsgs
    Hmsgs_cap Hfma HmsgsAA HmsgsAA_cap Houtbox' %HmsgsAA_ok' %Hout_term' %Hg1 %Hg2 %Hgns %Hle' %Hkv' %Hxf'
    #Hscert' %Hgtr %Hlq' Hlog
  have Hgk : LogNsKeep s ls' := Hgns.2.1
  ihave #Hnscap : NsCap (GF := GF) g.ns ls'.storage $$ [Hnscap]
  · rw [Hgns.1]; iapply NsCap.of_keep Hgk $$ Hnscap
  have Hnsl : LogNsOk { s with outbox := o, logst := ls', gh := g, rd := rd' } :=
    LogNsOk.of_ghOk' Hnsl Hgk Hgns.1 rfl Hgns.2.2
  ihave Hmisc : ownRaftMisc (GF := GF) g.sn.sz rs' rv.readOnly' rv.pendingReadIndexMessages' rd'
      $$ [Hrs' Hrs'_cap Hro_obj Hpri Hpri_cap]
  · unfold ownRaftMisc
    simp only [named]
    rw [Hrd'.1, Hrd'.2.1, Hrd'.2.2]
    iframe Hrs' Hrs'_cap Hro_obj Hpri Hpri_cap
  ihave HfTerm : r.[raft, go!"Term"] ↦ rv.Term' $$ [HfTerm]
  · rw [Hterm]; iexact HfTerm
  ihave HfVote : r.[raft, go!"Vote"] ↦ rv.Vote' $$ [HfVote]
  · rw [Hvote]; iexact HfVote
  ihave Hflog : r.[raft, go!"raftLog"] ↦ rv.raftLog' $$ [Hflog]
  · rw [Hlogp]; iexact Hflog
  ihave Hfst : r.[raft, go!"state"] ↦ rv.state' $$ [Hfst]
  · rw [Hstate]; iexact Hfst
  ihave Hfld : r.[raft, go!"lead"] ↦ rv.lead' $$ [Hfld]
  · rw [Hlead]; iexact Hfld
  ihave Hlog : ownRaftLog (GF := GF) rv.raftLog' ls' $$ [Hlog]
  · rw [Hlogp]; iexact Hlog
  ihave Hr := Hback $$ %sl1' %sl2' %rs' HfTerm HfVote Hfrs Hflog Hfst Hfm Hfma Hfld
  ihave #Hf2 := prAkW_transfer (GF := GF) s { s with outbox := o, logst := ls', gh := g, rd := rd' }
    (fun v p' h1 h2 h3 h4 => ⟨(Hkv' h1 h2).1.2.2.2, p', h1, h2, h3, h4, fun c H =>
      (H.kept (Hkv' h1 h2).1).congr rfl rfl (Hkv' h1 h2).2.1⟩) $$ Hf2
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with outbox := o, logst := ls', gh := g, rd := rd' } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro c _ _ _ { s with outbox := o, logst := ls', gh := g, rd := rd' }
      { rv with msgs' := sl1', msgsAfterAppend' := sl2', readStates' := rs' } ms1' ms2' lok
    Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward
    (fun h => Hmms (by rw [← Hrd'.2.2]; exact h)) HnoCCV HnoCheckQuorum HnoLearner
    HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok (by simp only; rw [Hgtr]; exact Htl) Hlogp Htick HmsgsAA_ok' Hout_term' Hg1 Hg2 Hvoter
    ((Hprok.mono_log Hle').of_fields rfl rfl rfl Hgns.1 (fun hl hs => ⟨hs, rfl, fun v hv => by
      have he : g.pe = s.gh.pe := ((Hkv' hl hs).2.2)
      show (g.pe !! v).isSome = true
      rw [he]; exact hv⟩)) Hnsl Hxf' Hlq' Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox' Hnscap Hscert' Hf2


/-- The tracker replaced while the log is in use (at any configurations): `restore` at a node of any configuration `c0` installs the snapshot's `c`. -/
theorem ownRaftPhysC_retrack (c0 : CfgM) (V0 V' : GSet w64) (r : Loc) (id : w64) (s : NState)
    (Hv : s.role ≠ .follower → s.role ≠ .leader → id ∈ V') :
    ⊢ ownRaftPhysCV (GF := GF) c0 V0 r id s -∗
      ∃ tv, r.[raft, go!"trk"] ↦ tv ∗
        ownTrackerC c0 tv ⟨s.votes, s.progress, s.prvals⟩ ∗
        r.[raft, go!"raftLog"] ↦ s.log ∗
        ownRaftLog s.log s.logst ∗
        -- (2026-12-01, T2 (A)) F2 of the old state, to derive the new one's
        prAkW s ∗
        (∀ tv' votes' prs' pvs' ls',
           r.[raft, go!"raftLog"] ↦ s.log -∗
           r.[raft, go!"trk"] ↦ tv' -∗
           ownTrackerC c tv' ⟨votes', prs', pvs'⟩ -∗
           ownRaftLog s.log ls' -∗ ⌜LogGhOk s ls'⌝ -∗
           ⌜PrvalsOk { s with votes := votes', progress := prs', prvals := pvs', logst := ls' }⌝ -∗
           prAkW { s with votes := votes', progress := prs', prvals := pvs', logst := ls' } -∗
           ownRaftPhysCV c V' r id
             { s with votes := votes', progress := prs', prvals := pvs', logst := ls' }) := by
  iintro H
  iNamed_physC H
  icases raft_split_raftLog_trk r rv $$ Hr with ⟨Hlf, Hf, Hback⟩
  iexists rv.trk'
  iframe Hf Htrk
  ihave Hlf : r.[raft, go!"raftLog"] ↦ s.log $$ [Hlf]
  · rw [← Hlogp]; iexact Hlf
  ihave Hlog : ownRaftLog (GF := GF) s.log s.logst $$ [Hlog]
  · rw [← Hlogp]; iexact Hlog
  iframe Hlf Hlog Hf2
  iintro %tv' %votes' %prs' %pvs' %ls' Hlf Hf Htrk Hlog %Hgh_unst' %Hok #Hf2
  ihave #Hnscap := NsCap.of_keep Hgh_unst'.2.1 $$ Hnscap
  ihave #Hscert := qSrcs_mono s.gh.sn (msgs ++ msgsAA) (· ∈ s.logst.ksn) (· ∈ ls'.ksn)
    (fun _ h => Hgh_unst'.2.2.2 h) $$ Hscert
  have Hnsl : LogNsOk { s with votes := votes', progress := prs', prvals := pvs', logst := ls' } :=
    LogNsOk.of_ghOk' Hnsl Hgh_unst'.2.1 rfl rfl (fun _ h => h)
  have Hgh_unst' := Hgh_unst'.1
  ihave Hlf : r.[raft, go!"raftLog"] ↦ rv.raftLog' $$ [Hlf]
  · rw [Hlogp]; iexact Hlf
  ihave Hlog : ownRaftLog (GF := GF) rv.raftLog' ls' $$ [Hlog]
  · rw [Hlogp]; iexact Hlog
  ihave Hr := Hback $$ %tv' Hlf Hf
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with votes := votes', progress := prs', prvals := pvs', logst := ls' } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro c V' r id
      { s with votes := votes', progress := prs', prvals := pvs', logst := ls' }
      { rv with trk' := tv' } msgs msgsAA lok
    Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum HnoLearner
    HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok Hout_term Hgh_out
    Hgh_unst' Hv Hok Hnsl (by first | exact Hxf | exact Hxf.term_le Hle) Hlq Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

/-- `Hvoter`'s set changed to any `V'` that holds of the role (a superset, or any set at a
follower). -/
theorem ownRaftPhysCV_widen (V' : GSet w64) (r : Loc) (id : w64) (s : NState)
    (Hv : (s.role ≠ .follower → s.role ≠ .leader → id ∈ V) → s.role ≠ .follower → s.role ≠ .leader → id ∈ V') :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗ ownRaftPhysCV c V' r id s := by
  iintro H
  iNamed_physC H
  have Hvoter' : s.role ≠ .follower → s.role ≠ .leader → id ∈ V' := Hv Hvoter
  iapply ownRaftPhysCV_intro c V' _ _ s _ msgs msgsAA lok
    Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum HnoLearner
    HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok Hout_term Hgh_out
    Hgh_unst Hvoter' Hprok Hnsl (by first | exact Hxf | exact Hxf.term_le Hle) Hlq Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

/-- At any `Hvoter` set: the tracker at `c0` handed out, taken back at
`c` with `Hvoter` at `V'` (which must hold of the role now). -/
theorem ownRaftPhysCV_reconfig (c' : CfgM) (V' : GSet w64) (r : Loc) (id : w64) (s : NState)
    (Hv : s.role ≠ .follower → s.role ≠ .leader → id ∈ V') :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ∃ tv, r.[raft, go!"trk"] ↦ tv ∗
        ownTrackerC c tv ⟨s.votes, s.progress, s.prvals⟩ ∗
        -- (2026-12-01, T2 (A)) F2 of the old state, to derive the new one's
        prAkW s ∗
        (∀ tv' prs' pvs', r.[raft, go!"trk"] ↦ tv' -∗
           ownTrackerC c' tv' ⟨s.votes, prs', pvs'⟩ -∗
           ⌜PrvalsOk { s with progress := prs', prvals := pvs' }⌝ -∗
           prAkW { s with progress := prs', prvals := pvs' } -∗
           ownRaftPhysCV c' V' r id { s with progress := prs', prvals := pvs' }) := by
  iintro H
  iNamed_physC H
  icases raft_split_trk r rv $$ Hr with ⟨Hf, Hback⟩
  iexists rv.trk'
  iframe Hf Htrk Hf2
  iintro %tv' %prs' %pvs' Hf Htrk %Hok #Hf2
  ihave Hr := Hback $$ %tv' Hf
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with progress := prs', prvals := pvs' } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro c' V' r id { s with progress := prs', prvals := pvs' }
      { rv with trk' := tv' } msgs msgsAA lok
    Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum HnoLearner
    HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok Hout_term Hgh_out Hgh_unst Hv
    Hok Hnsl (by first | exact Hxf | exact Hxf.term_le Hle) Hlq Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

end physCfields

/-! ### The static `ownRaftPhys`: `ownRaftPhysC` at the simple configuration (2026-10-24)

`ownRaftPhys cfg r id s` is `ownRaftPhysC` at `CfgM.simple cfg (domSet s.progress \ cfg)`: the
voters `cfg`, the learners the other tracked ids. Sealed, as the other variants, so that a static
proof does not see the configuration; its interface is the `C` lemmas' at that configuration
(`ownRaftPhys_toC`/`ownRaftPhys_ofC`), the tracker at that
configuration. (Until 2026-10-24 it was a second instance of the body, at `ownTracker cfg`.) -/

section physS
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

-- The (fixed) set of voters.
variable (cfg : GSet w64)

/-- Physical ownership of the raft struct at a simple configuration (see the file header).

Sealed: outside this file `ownRaftPhys` cannot be unfolded, so a program proof that
reaches into the representation does not compile. Every access goes through the
interface below. -/
@[irreducible, no_expose] def ownRaftPhys (r : Loc) (id : w64) (s : NState) : IProp GF :=
  ownRaftPhysC (CfgM.simple cfg (domSet s.progress \ cfg)) r id s

private theorem ownRaftPhys_unseal (r : Loc) (id : w64) (s : NState) :
    ownRaftPhys (GF := GF) cfg r id s =
      ownRaftPhysC (CfgM.simple cfg (domSet s.progress \ cfg)) r id s := by
  with_unfolding_all rfl

/-- `ownRaftPhys` is `ownRaftPhysC` at its simple configuration: the voters `cfg`, the
learners the other tracked ids. -/
theorem ownRaftPhys_toC (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhys (GF := GF) cfg r id s -∗
      ownRaftPhysC (CfgM.simple cfg (domSet s.progress \ cfg)) r id s := by
  rw [ownRaftPhys_unseal]; iintro H; iexact H

/-- `ownRaftPhys_toC` with implicit arguments. -/
theorem ownRaftPhys_toC' {cfg : GSet w64} {r : Loc} {id : w64} {s : NState} :
    ⊢ ownRaftPhys (GF := GF) cfg r id s -∗
      ownRaftPhysC (CfgM.simple cfg (domSet s.progress \ cfg)) r id s :=
  ownRaftPhys_toC cfg r id s

/-- Back from `ownRaftPhys_toC`. -/
theorem ownRaftPhys_ofC (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysC (GF := GF) (CfgM.simple cfg (domSet s.progress \ cfg)) r id s -∗
      ownRaftPhys cfg r id s := by
  rw [ownRaftPhys_unseal]; iintro H; iexact H

/-- Back: at a non-joint configuration `ownRaftPhysC` is `ownRaftPhys` at the incoming
voters, the learners the tracked ids outside them. -/
theorem ownRaftPhysC_toPhys (c : CfgM) (r : Loc) (id : w64) (s : NState)
    (ho : c.outgoing = ∅) :
    ⊢ ownRaftPhysCV (GF := GF) c c.voters r id s -∗
      ownRaftPhys c.incoming r id s ∗ ⌜c.learners = domSet s.progress \ c.incoming⌝ := by
  iintro H
  icases ownRaftPhysC_voter c r id s $$ H with ⟨%Hv, H⟩
  icases ownRaftPhysC_prvals_ok c r id s $$ H with ⟨%Hok, -, H⟩
  icases ownRaftPhysCV_reconfig c (CfgM.simple c.incoming (domSet s.progress \ c.incoming))
    (CfgM.simple c.incoming (domSet s.progress \ c.incoming)).voters r id s
    (by rw [CfgM.voters_simple, ← CfgM.voters_of_out ho]; exact Hv) $$ H
    with ⟨%tv, Hf, Htrk, #Hf2, Hback⟩
  icases ownTrackerC_resimple c tv _ ho $$ Htrk with ⟨Htrk, %Hl⟩
  ihave #Hf2 := prAkW_congr (GF := GF) s { s with progress := s.progress, prvals := s.prvals }
    rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2
  ihave H := Hback $$ %tv %s.progress %s.prvals Hf Htrk %Hok Hf2
  isplitl
  · iapply ownRaftPhys_ofC
    iapply ownRaftPhysC_eq _ r id _ _ (by cases s; rfl) $$ H
  · ipureintro; exact Hl

/-- `ownRaftPhysC_toPhys` at `CfgM.simple`. -/
theorem ownRaftPhysC_simple_toPhys (cfg lrn : GSet w64) (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysC (GF := GF) (CfgM.simple cfg lrn) r id s -∗
      ownRaftPhys cfg r id s ∗ ⌜lrn = domSet s.progress \ cfg⌝ :=
  ownRaftPhysC_toPhys (CfgM.simple cfg lrn) r id s rfl

/-- `ownRaftPhysC_simple_toPhys` without the learners' fact: what a `spec_simple` derivation
does with a postcondition. -/
theorem ownRaftPhysC_toS {cfg lrn : GSet w64} {r : Loc} {id : w64} {s : NState} :
    ⊢ ownRaftPhysC (GF := GF) (CfgM.simple cfg lrn) r id s -∗ ownRaftPhys cfg r id s := by
  iintro H
  icases ownRaftPhysC_simple_toPhys cfg lrn r id s $$ H with ⟨H, -⟩
  iexact H

/-- The tracker's pure facts the static proofs read: the voters tracked, at most `2^62` ids. -/
private theorem ownRaftPhys_trk_pure (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhys (GF := GF) cfg r id s -∗
      ⌜cfg ⊆ domSet s.progress ∧ (GMap.size s.progress : Int) ≤ 2 ^ 62⌝ ∗
      ownRaftPhys cfg r id s := by
  iintro H
  ihave H := ownRaftPhys_toC cfg r id s $$ H
  icases ownRaftPhysC_tracker_same _ r id s $$ H with ⟨%tv, Hf, Htrk, Hback⟩
  icases ownTrackerC_pure _ tv _ $$ Htrk with ⟨%Hp, Htrk⟩
  isplitr
  · ipureintro
    refine ⟨?_, Hp.2.2.2.1⟩
    have Hdom : domSet s.progress = (CfgM.simple cfg (domSet s.progress \ cfg)).ids := Hp.2.1
    rw [Hdom]; unfold CfgM.ids CfgM.voters
    rw [GMap.elem_of_subseteq]; intro k hk
    exact GMap.elem_of_union_l _ (GMap.elem_of_union_l _ hk)
  iapply ownRaftPhys_ofC
  iapply Hback $$ Hf Htrk

/-- The progress map in `s` is the tracker's, and so tracks every voter (and the
learners: since 2026-10-13 its domain is no longer `cfg`). Read out without consuming
anything. -/
theorem ownRaftPhys_progress_dom (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhys (GF := GF) cfg r id s -∗
      ⌜cfg ⊆ domSet s.progress⌝ ∗ ownRaftPhys cfg r id s := by
  iintro H
  icases ownRaftPhys_trk_pure cfg r id s $$ H with ⟨%Hp, H⟩
  iframe H; ipureintro; exact Hp.1

/-- The progress map tracks at most `2^62` ids (2026-10-13): read out without consuming
anything. -/
theorem ownRaftPhys_progress_size (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhys (GF := GF) cfg r id s -∗
      ⌜(GMap.size s.progress : Int) ≤ 2 ^ 62⌝ ∗ ownRaftPhys cfg r id s := by
  iintro H
  icases ownRaftPhys_trk_pure cfg r id s $$ H with ⟨%Hp, H⟩
  iframe H; ipureintro; exact Hp.2

/-- Only a voter is out of the follower role (2026-10-13): read out without consuming
anything. -/
theorem ownRaftPhys_voter (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhys (GF := GF) cfg r id s -∗
      ⌜s.role ≠ .follower → s.role ≠ .leader → id ∈ cfg⌝ ∗ ownRaftPhys cfg r id s := by
  iintro H
  ihave H := ownRaftPhys_toC cfg r id s $$ H
  icases ownRaftPhysC_voter _ r id s $$ H with ⟨%Hv, H⟩
  isplitr
  · ipureintro; rw [CfgM.voters_simple] at Hv; exact Hv
  iapply ownRaftPhys_ofC $$ H

theorem raft.wp_load_id (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhys (GF := GF) cfg r id s }}
      (App (Val (GoInstruction (GoLoad go.uint64))) (Val #(r.[raft, go!"id"])))
    {{ RET #id; ownRaftPhys cfg r id s }} := by
  simp only [ownRaftPhys_unseal]; exact raft.wp_load_idC _ r id s

theorem raft.wp_load_Term (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhys (GF := GF) cfg r id s }}
      (App (Val (GoInstruction (GoLoad go.uint64))) (Val #(r.[raft, go!"Term"])))
    {{ RET #s.term; ownRaftPhys cfg r id s }} := by
  simp only [ownRaftPhys_unseal]; exact raft.wp_load_TermC _ r id s

/-- The log's *location*. Its contents are `ownRaftPhys_log_at`'s. -/
theorem raft.wp_load_raftLog (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhys (GF := GF) cfg r id s }}
      (App (Val (GoInstruction (GoLoad (go.GoType.PointerType raftLog.ty))))
        (Val #(r.[raft, go!"raftLog"])))
    {{ RET #s.log; ownRaftPhys cfg r id s }} := by
  simp only [ownRaftPhys_unseal]; exact raft.wp_load_raftLogC _ r id s

theorem raft.wp_load_logger (r : Loc) (id : w64) (s : NState) :
    {{ ownRaftPhys (GF := GF) cfg r id s }}
      (App (Val (GoInstruction (GoLoad Logger.ty))) (Val #(r.[raft, go!"logger"])))
    {{ (lok : GoInterfaceOk), RET #(interface.ok lok);
        ownRaftPhys cfg r id s ∗ isLogger lok }} := by
  simp only [ownRaftPhys_unseal]; exact raft.wp_load_loggerC _ r id s

/-- The term never moves back (2026-10-10): `msgsAfterAppend`'s term bounds
(`AAMsgOk`) are relative to it. -/
theorem raft.wp_store_Term (r : Loc) (id : w64) (s : NState) (v : w64)
    (Hle : uint.Z s.term ≤ uint.Z v)
    (Hpt : s.role = .leader → s.stepfn = stepFuncOf .leader → False) :
    {{ ownRaftPhys (GF := GF) cfg r id s }}
      (App (Val (GoInstruction (GoStore go.uint64))) (Val (PairV #(r.[raft, go!"Term"]) #v)))
    {{ RET #(); ownRaftPhys cfg r id { s with term := v } }} := by
  simp only [ownRaftPhys_unseal]; exact raft.wp_store_TermC _ r id s v Hle Hpt

theorem raft.wp_store_Vote (r : Loc) (id : w64) (s : NState) (v : w64) :
    {{ ownRaftPhys (GF := GF) cfg r id s }}
      (App (Val (GoInstruction (GoStore go.uint64))) (Val (PairV #(r.[raft, go!"Vote"]) #v)))
    {{ RET #(); ownRaftPhys cfg r id { s with vote := v } }} := by
  simp only [ownRaftPhys_unseal]; exact raft.wp_store_VoteC _ r id s v

/-- Two states that are equal: for a state reached by a run of field stores and the
name a spec gives it (`becomeFollower s t l`, say). Proving the `=` with `rfl` is
cheap; leaving it to unification inside `iframe` can run for minutes (in Rocq;
notes/gotchas.md). -/
theorem ownRaftPhys_eq (r : Loc) (id : w64) (s1 s2 : NState) :
    s1 = s2 → ⊢ ownRaftPhys (GF := GF) cfg r id s1 -∗ ownRaftPhys cfg r id s2 := by
  intro H; subst H; iintro H; iexact H

/-- The tracker, as the tracker's own specs take it: the embedded struct's points-to and
`ownTrackerC` at the simple configuration, put back at the same tally
(`ownRaftPhysC_tracker_same`): a read-only use (a map lookup, `JointConfig.IDs`). -/
theorem ownRaftPhys_tracker_same (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhys (GF := GF) cfg r id s -∗
      ∃ tv, r.[raft, go!"trk"] ↦ tv ∗
        ownTrackerC (CfgM.simple cfg (domSet s.progress \ cfg)) tv
          ⟨s.votes, s.progress, s.prvals⟩ ∗
        (∀ tvx, r.[raft, go!"trk"] ↦ tvx -∗
           ownTrackerC (CfgM.simple cfg (domSet s.progress \ cfg)) tvx
             ⟨s.votes, s.progress, s.prvals⟩ -∗
           ownRaftPhys cfg r id s) := by
  simp only [ownRaftPhys_unseal]; exact ownRaftPhysC_tracker_same _ r id s

/-- The log, at the state `s` records, put back at any state. This is the accessor for
a function that changes the log (`appendEntry`'s `append`, `loadState`'s `committed`,
`newRaft`'s `appliedTo`). -/
theorem ownRaftPhys_log_at (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhys (GF := GF) cfg r id s -∗
      ownRaftLog s.log s.logst ∗ ⌜LogGhOk s s.logst⌝ ∗
      (∀ ls', ownRaftLog s.log ls' -∗ ⌜LogGhOk s ls'⌝ -∗
        ⌜s.role = .leader → uint.Z (logLast s.logst) ≤ uint.Z (logLast ls')⌝ -∗
        ⌜s.role = .leader → s.stepfn = stepFuncOf .leader → TermsKept s.term s.logst ls'⌝ -∗
        ownRaftPhys cfg r id { s with logst := ls' }) := by
  simp only [ownRaftPhys_unseal]; exact ownRaftPhysC_log_at _ r id s

/-- The log at the state `s` records, put back at that same state: for a read through
`ownRaftLog` (a `raftLog` method that keeps its state, a field load through
`ownRaftLog_struct`). -/
theorem ownRaftPhys_log_same (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhys (GF := GF) cfg r id s -∗
      ownRaftLog s.log s.logst ∗
      (ownRaftLog s.log s.logst -∗ ownRaftPhys cfg r id s) := by
  simp only [ownRaftPhys_unseal]; exact ownRaftPhysC_log_same _ r id s

/-- `ownRaftPhysCV_intro` at the simple configuration with the tracker left out (2026-10-16,
stage R8b): the struct's `trk` field and the re-sealing wand `switchToConfig`'s spec takes, for a
struct whose tracker is about to be replaced. `newRaft` on an empty conf state installs the empty
tracker's own maps, which `confchange.Restore` hands back unchanged
(`confchange.Restore.spec_empty`): they cannot also make a tracker predicate for the struct first. -/
theorem ownRaftPhys_intro_trk (r : Loc) (id : w64) (s : NState) (rv : raft)
    (msgs msgsAA : List QMsg) (lok : GoInterfaceOk) :
    rv.id' = id →
    rv.Term' = s.term →
    rv.Vote' = s.vote →
    rv.lead' = s.lead →
    rv.state' = stateW64 s.role →
    rv.step' = s.stepfn →
    rv.preVote' = s.prevote ∧ (s.role = .preCandidate → s.prevote = true) →
    rv.disableProposalForwarding' = false →
    (s.gh.sn.sz = true → uint.nat rv.maxMsgSize' ≤ entsCutMax) →
    rv.disableConfChangeValidation' = false →
    rv.checkQuorum' = s.cq →
    rv.isLearner' = s.isLearner →
    rv.leadTransferee' = s.lt ∧ s.lt ≠ id →
    rv.pendingConfIndex' = s.pci →
    rv.stepDownOnRemoval' = s.sdr →
    id ≠ W64 0 →
    0 < sint.Z rv.electionTimeout' →
    rv.logger' = interface.ok lok →
    TraceLoggerOkS s.gh.tr rv.traceLogger' →
    rv.raftLog' = s.log →
    (s.ticking = true → TickFnOk r rv.tick') →
    QOk id s.term msgs msgsAA →
    (∀ m ∈ msgs ++ msgsAA, OutTermOk s.term s.gh.tc m.st.msg) →
    s.gh.outlb ≤ msgs.length + msgsAA.length →
    GhLogOk s.gh s.logst →
    (s.role ≠ .follower → s.role ≠ .leader → id ∈ cfg) →
    LogNsOk s →
    XfOk id s (msgs ++ msgsAA) →
    LqOk s.gh.lq msgs msgsAA →
    HldOk id s ∧ (s.role = .preCandidate → s.lead ≠ id) →
    ⊢ raftOwn (GF := GF) r rv -∗
      isLogger lok -∗
      ownRaftLog rv.raftLog' s.logst -∗
      rv.msgs' ↦* msgs.map QMsg.loc -∗
      ownSliceCap Loc rv.msgs' (DFrac.own 1) -∗
      rv.msgsAfterAppend' ↦* msgsAA.map QMsg.loc -∗
      ownSliceCap Loc rv.msgsAfterAppend' (DFrac.own 1) -∗
      ownRaftMisc s.gh.sn.sz rv.readStates' rv.readOnly' rv.pendingReadIndexMessages' s.rd -∗
      outboxRel s.gh.sn.sz s.outbox msgs msgsAA -∗
      NsCap s.gh.ns s.logst.storage -∗
      qSrcs s.gh.sn (msgs ++ msgsAA) (· ∈ s.logst.ksn) -∗
      r.[raft, go!"trk"] ↦ rv.trk' ∗
        (∀ tv' prs' pvs', r.[raft, go!"trk"] ↦ tv' -∗
           ownTrackerC (CfgM.simple cfg (domSet prs' \ cfg)) tv' ⟨s.votes, prs', pvs'⟩ -∗
           ⌜PrvalsOk { s with progress := prs', prvals := pvs' }⌝ -∗
           prAkW { s with progress := prs', prvals := pvs' } -∗
           ownRaftPhys cfg r id { s with progress := prs', prvals := pvs' }) := by
  intro Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum
    HnoLearner HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok Hout_term
    Hgh_out Hgh_unst Hvoter Hnsl Hxf Hlq Hhld
  iintro Hr #Hlogger Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox #Hnscap #Hscert
  icases raft_split_trk r rv $$ Hr with ⟨Hf, Hback⟩
  iframe Hf
  iintro %tv' %prs' %pvs' Hf Htrk %Hok #Hf2
  ihave Hr := Hback $$ %tv' Hf
  iapply ownRaftPhys_ofC
  try (ihave #Hf2 := prAkW_congr (GF := GF) s { s with progress := prs', prvals := pvs' } rfl rfl rfl rfl rfl rfl rfl rfl $$ Hf2)
  iapply ownRaftPhysCV_intro _ _ r id { s with progress := prs', prvals := pvs' }
      { rv with trk' := tv' } msgs msgsAA lok
    Hid Hterm Hvote Hlead Hstate Hstepfn Hprevote HpropForward Hmms HnoCCV HnoCheckQuorum HnoLearner
    HnoTransfer Hpci Hsdr Hid_nz HelectionTimeout Hlok Htl Hlogp Htick HmsgsAA_ok Hout_term Hgh_out
    Hgh_unst (fun h hl => by rw [CfgM.voters_simple]; exact Hvoter h hl) Hok Hnsl Hxf Hlq Hhld
    $$ Hr Hlogger Htrk Hlog Hmsgs Hmsgs_cap HmsgsAA HmsgsAA_cap Hmisc Houtbox Hnscap Hscert Hf2

end physS

set_option hygiene false in
/-- A logging call through `r.logger`, once the raft fields its arguments read have
been loaded (each with its own lemma, by the caller): the variadic argument slice, the
load of `r.logger`, and the logger spec. Works on `Hphys`. A fixed sequence of steps,
no search: it applies the same lemmas in the same order every time.

The argument slice is kept (anonymously) and its capacity dropped, as in Rocq. The
loaded logger is named `lok` and its `isLogger` (`Hlg`) is cleared after the call. The
method side condition `meth ∈ logMethods` is Rocq's `solve_log_method`, here `decide`.
Depending on the arguments, `wp_slice_literal`'s equation may already be discharged,
hence the `try`s (as in Rocq). -/
macro "wp_raft_log" : tactic => `(tactic| (
  wp_apply Perennial.wp_slice_literal
  try (isplitr; (ipureintro; rfl))
  try iintro %_ ⟨_, -⟩
  try wp_auto
  wp_apply Perennial.EtcdGrove.raft.wp_load_logger $$ Hphys as %lok ⟨Hphys, #Hlg⟩
  wp_apply Perennial.EtcdGrove.Logger.wp_logf lok _ _ _ (by decide) $$ Hlg
  iclear Hlg
  try wp_auto))


set_option hygiene false in
/-- `wp_raft_log` on `ownRaftPhysC` (`raft.wp_load_loggerC`). -/
macro "wp_raft_logC" : tactic => `(tactic| (
  wp_apply Perennial.wp_slice_literal
  try (isplitr; (ipureintro; rfl))
  try iintro %_ ⟨_, -⟩
  try wp_auto
  wp_apply Perennial.EtcdGrove.raft.wp_load_loggerC $$ Hphys as %lok ⟨Hphys, #Hlg⟩
  wp_apply Perennial.EtcdGrove.Logger.wp_logf lok _ _ _ (by decide) $$ Hlg
  iclear Hlg
  try wp_auto))

/-- (2026-11-09, Q8 stage 0) The node is untraced at the state at hand, `s'.gh.tr = none`, from the
spec's premise `s.gh.tr = none` for a state `s'` that keeps `s`'s ghost (a record update of `s`, a
step's frame, ...). -/
syntax "tr_none" : tactic

set_option hygiene false in
macro_rules | `(tactic| tr_none) => `(tactic| first
  | rfl
  | assumption
  | (simp only [*]; done)
  | (subst_vars; assumption)
  | (subst_vars; simp only [*]; done)
  | simp_all
  | (subst_vars; simp_all)
  | (rw [Perennial.EtcdGrove.LocalFrame.ns ‹Perennial.EtcdGrove.LocalFrame _ _›]; tr_none)
  | (rw [Perennial.EtcdGrove.NetFrame.ns ‹Perennial.EtcdGrove.NetFrame _ _›]; tr_none))

/-- (2026-11-09, Q8 stage 0) The trace mode kept, `s'.gh.tr = X` from `s.gh.tr = X` for a state `s'`
that keeps `s`'s ghost (as `tr_none`): the `RawNode` predicate's `s.gh.tr = γ.reTrace`. -/
syntax "tr_keep" : tactic

set_option hygiene false in
macro_rules | `(tactic| tr_keep) => `(tactic| first
  | rfl
  | assumption
  | (simp only [*]; done)
  | (subst_vars; assumption)
  | (subst_vars; simp only [*]; done)
  | simp_all
  | (subst_vars; simp_all)
  | (rw [Perennial.EtcdGrove.LocalFrame.ns ‹Perennial.EtcdGrove.LocalFrame _ _›]; tr_keep)
  | (rw [Perennial.EtcdGrove.NetFrame.ns ‹Perennial.EtcdGrove.NetFrame _ _›]; tr_keep))

set_option hygiene false in
/-- A trace hook's call where `Hphys : ownRaftPhysCV c V r id s` is held whole (2026-11-08,
`notes/trace-validation-hooks.md`): the logger field and its contract read from it
(`ownRaftPhysC_traceLogger`), the hook's spec applied. -/
macro "wp_trace_hookC " h:term:max : tactic => `(tactic| (
  icases Perennial.EtcdGrove.ownRaftPhysC_traceLogger _ _ _ _ (by tr_none) $$ Hphys with ⟨%tl, #Htl, %Htlok, Hphys⟩
  wp_apply ($h) $$ [Htl]
  · isplitr
    · iexact Htl
    ipureintro; exact Htlok
  iclear Htl))

section lastBound
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- The log's last index leaves room for a batch of `2^61` entries (2026-10-14, stage B7 part
2), as `raft__appendEntry.lean`'s `ownRaftLog_facts`: the stable part is below the storage's
bound `2^61`, the unstable part a Go slice. (Here since 2026-10-29, from `InvRawnode.lean`.) -/
theorem ownRaftLog_last_bound (l : Loc) (ls : LogState) :
    ⊢ ownRaftLog (GF := GF) l ls -∗
      ⌜uint.Z ls.prev.index' + ((ls.sents ++ ls.uents).length : Int) < 2^61 + 2^63⌝ ∗
      ownRaftLog l ls := by
  iintro H0
  -- (D22 S-d1b) the stable part's bound (the storage may be lent)
  icases ownRaftLog_stable_bound _ _ $$ H0 with ⟨%Hsb, H0⟩
  iNamed H0
  ihave %Hul := entsPtsZ_len _ _ _ _ $$ Huents
  isplitr
  · ipureintro
    have : (ls.uents.length : Int) < 2^63 := by
      rw [Hul.1]; have := word.signed_range lv.unstable'.entries'.len; word
    rw [List.length_append]; push_cast
    omega
  · iapply ownRaftLog_intro l lv lv.storage' σ _ _ ls rfl Hcm Hap Hidx Hnowrap Hstore Hoffset
      Happlied Hpapplied Hcommitted Hapg Hip Hipb Hpersist Happlying
      Hpaused Hasz Hamx Hstor Hpend Hfl Hsip Hsipn Hlent Hq Hprel Hsat Hfr rfl rfl rfl rfl rfl
      $$ Hl HisStorage HStorage Husnap Hpksn Hkcert Huents Huents_cap Hl_logger Hu_logger

/-- ... read through the struct: room for a dropped proposal's indices (`GMode.Pre`). -/
theorem ownRaftPhysC_last_bound (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
      ⌜plogLastIndexZ (toPState s).base (toPState s).log + 2 ^ 61 < 2 ^ 64⌝ ∗
      ownRaftPhysCV c V r id s := by
  iintro H
  icases ownRaftPhysC_log_same c r id s $$ H with ⟨Hlog, Hback⟩
  icases ownRaftLog_last_bound _ _ $$ Hlog with ⟨%Hb, Hlog⟩
  ihave H := Hback $$ Hlog
  iframe H
  ipureintro
  simp only [plogLastIndexZ, toPState]
  omega

end lastBound

end EtcdGrove
end Perennial
