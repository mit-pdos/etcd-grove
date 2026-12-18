-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/raft__send.lean` (etc/copy-part.py; rerun it, do not edit).
/- Port of election_proof/proof_raft__send.v.

Lean notes: Rocq's `wp_if_join` on the `From` test is `wp_join`.

raft v3.7 (stage R4): the message is a pointer read through its getters (`GetFrom`, `GetType`,
`GetTerm`, `GetTo`, R1's specs over `msgPtsC`). `m.From = new(r.id)` and `m.Term = new(r.Term)`
are fresh frozen cells (`cellRO_alloc`) stored by `msgPtsC_store_From`/`_Term`; the queued pointer
goes to `ownRaftPhysC_msgs`/`_msgsAA` with the message owned. Instead of destructuring the
message record (the old proof), each case rewrites every getter's result by the case's facts
(`getters`), so that `wp_auto` decides the tests; the queued message's contribution
(`msgAbs`) and its `OutTermOk`/`AAMsgOk` are pure.
-/
module

public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__send
public import RaftNoAx.Spec.go_etcd_io.raft.v3.traceSendMessage
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetFrom
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetType
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetTerm
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetTo
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvPbMsg
public import Proof.go_etcd_io.raft.v3.raft__Step.Dispatch

@[expose] public section

-- Build speed: the unused-variables linter cost 0.6s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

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

/-- (2026-10-19, D21 M3) A message the model describes but a snapshot: no snapshot. -/
private theorem absMsg_noSnap {ty : MsgType} (h : ty ≠ .snap) (m : MessageM) (ents : List EntryM)
    (ctx : List w8) : ∀ x ∈ (some (absMsg ty m ents ctx)).toList, x.ty ≠ .snap := by
  intro x hx
  simp only [Option.toList_some, List.mem_singleton] at hx
  subst hx; exact h

/-- Two message types differ. -/
local macro "tyne" : tactic => `(tactic| simp [MsgReadIndex, MsgProp, MsgVote, MsgVoteResp,
  MsgPreVote, MsgPreVoteResp, MsgApp, MsgAppResp, MsgHeartbeat, MsgHeartbeatResp,MsgCheckQuorum, MsgReadIndexResp,
  MsgSnap, MsgTransferLeader])

set_option hygiene false in
/-- A fact about the queued message's type, from the case's type equation `h` (the message in
`Hm` has been simplified by `getters`, so its `Type'` may be a literal). -/
local macro "tyfact " h:term : tactic => `(tactic| (
  have Hty' := Hty
  simp only [$h:term] at Hty'
  simp only [Hty1, $h:term, MsgVote, MsgVoteResp, MsgPreVote, MsgPreVoteResp, MsgApp, MsgAppResp, MsgHeartbeat, MsgHeartbeatResp,MsgCheckQuorum, MsgReadIndex, MsgReadIndexResp, MsgSnap, MsgProp] at Hty' ⊢
  first | exact Hty' | decide | tyne))

/-- (2026-10-19, D21 M2r) Decide a message type's (in)equalities and `sentTypes` membership. -/
local macro "tyd" : tactic => `(tactic| simp [sentTypes, MsgReadIndex, MsgProp, MsgVote, MsgVoteResp,
  MsgPreVote, MsgPreVoteResp, MsgApp, MsgAppResp, MsgHeartbeat, MsgHeartbeatResp, MsgReadIndexResp,
  MsgSnap, MsgTransferLeader, MsgTimeoutNow])

set_option hygiene false in
/-- (2026-12-01, #66 T2 phase 4b: F3) A queued `MsgApp`'s or `MsgSnap`'s `MsgF3Q`, from `SendOk`'s
`MsgApp` clause (`Hf3a`) or `SnapOut`'s (`Hf3s`), at the stamped message (its term `s.term`). -/
local macro "f3_tac" : tactic => `(tactic| (
  constructor
  · intro h
    first
    | (rcases Hf3a Hvt with (hA' | hA')
       · left; intro e he
         first | exact hA' e he | (simp only; exact hA' e he) | (simp only [Hte1]; exact hA' e he)
       · right
         first | exact hA' | (simp only [Hto1]; exact hA') | (simp only; rw [Hto1]; exact hA'))
    | (exfalso; revert h
       first | (simp only [Hty1, HSnap]; tyd; done) | (simp only; tyd; done) | (tyd; done))
  · intro h
    first
    | (exfalso; revert h
       first | (simp only [Hty1, Hvt]; tyd; done) | (simp only; tyd; done) | (tyd; done))
    | (rcases Hf3s with (hS | hS)
       · left; intro sv' hsv
         first | (cases hsv; exact hS) | (obtain rfl := Option.some.inj hsv; simp only; exact hS)
       · right
         first | exact hS | (simp only [Hto1]; exact hS) | (simp only; rw [Hto1]; exact hS))))

set_option hygiene false in
/-- (raft-final, 2026-10-29) The queued message's facts (`XfOk`'s): `SentMsgShape`, `AppFrom` and
no transfer request -- its fields from the case's facts `args`, the node's id nonzero (`Hidnz`), its
term past `0` (`SendOk`'s `Hstz`, or the caller's `Hmterm`). (Case (c), the transfer messages, by
hand.) -/
local macro "sent_tac " "[" args:Lean.Parser.Tactic.simpLemma,* "]" ft:term : tactic => `(tactic| (
  ipureintro
  refine ⟨⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Hty1, $args,*]; simp [sentShapeTypes, sentTypes, MsgReadIndex, MsgProp, MsgVote,
      MsgVoteResp, MsgPreVote, MsgPreVoteResp, MsgApp, MsgAppResp, MsgHeartbeat, MsgHeartbeatResp,
      MsgReadIndexResp, MsgSnap, MsgTransferLeader, MsgTimeoutNow]
  · simp only [Hfr1]; first | exact Hidnz | exact Hsrc0
  · intro h; simp only [Hty1, Hte1, $args,*] at h ⊢
    all_goals first | rfl | trivial | exact absurd h (by tyd)
  -- (antithesis parity B1) no transfer message here
  · intro h
    rcases h with h | h <;> simp only [Hty1, $args,*] at h <;> exact absurd h (by tyd)
  · intro h hz
    simp only [Hty1, Hte1, $args,*] at h hz
    all_goals first | exact Hstz hz | exact absurd (by tyd) h | exact Hmterm hz | trivial
  · intro h1 hp h2 h3 h5 h4; simp only [Hty1, Hfr1, Hto1, $args,*] at h1 hp h2 h3 h4 h5 ⊢
    all_goals exact $ft
  -- (2026-10-22, D38a) a `MsgApp`'s shape, the caller's (`send` stamps only `From`, `Term`)
  · intro h
    first
    | exact Hsh1 h
    | (have h' : m1.Type' = MsgApp := by simp only at h; rw [Hty1]; exact h
       have Hs := Hsh1 h'
       unfold AppShape at Hs ⊢; simp only at Hs ⊢; exact Hs)
    | (simp only at h; exact absurd h (by tyd))
  -- (raft-final) no transfer message here; (raft-entsize [r3c]) a `MsgSnap` has no entries and no
  -- context (`SendOk`'s)
  · first
    | exact fun _ => ⟨Hsents, Hsctx⟩
    | (intro h; simp only [Hty1, $args,*] at h; exact absurd h (by tyd))
  -- (2026-10-22, D38a) no responses (the premise)
  · first | exact Hrs | (simp only; exact Hrs)
  · rintro (h | h | h | h) <;> simp only at h ⊢ <;> try rw [Hfr1]
    all_goals first
      | rfl
      | exact Hsrc (by rw [← Hty1, h]; tyne) (by rw [← Hty1, h]; tyne) (by rw [← Hty1, h]; tyne)
  · intro h; simp only [Hty1, $args,*] at h; exact absurd h (by tyd)
  -- (2026-11-12, implementation step 3) at a traced node of a described type (the premise)
  · intro htr
    obtain ⟨_, htyx, -⟩ := Htsnap (Option.isSome_iff_ne_none.1 htr)
    first
    | decide
    | (intro h; cases h)
    | (intro h; simp [mtypeOf] at h; done)
    | (simp [Hty1, htyx]; done)
    | (simp only [Hty1, $args,*] at htyx ⊢; simp [htyx]; done)
  -- (2026-11-24, #33 S4) of a described type (every type but the transfer messages, case (c))
  · intro _
    first
    | (rw [Hty1, Hty]; exact Option.some_ne_none _)
    | (simp only [Hty1, $args,*]; decide)
    | (simp only [Hty1, $args,*]; simp [mtypeOf]; done)
    | (simp only; decide)
    | (simp only; simp [mtypeOf]; done)
    | (simp only [Hty1]; rw [Hty]; exact Option.some_ne_none _)
  -- (antithesis parity B1, Q3) not a transfer message: `XQOk` vacuous (case (c) by hand)
  · refine XQOk.of_ne (fun h => by simp only [Hty1, $args,*] at h; exact absurd h (by tyd))
      (fun h => by simp only [Hty1, $args,*] at h; exact absurd h (by tyd)) ?_ ?_
    -- (2026-12-01, #66 T2 phase 4b: F3) an append's or snapshot's term (`SendOk`'s, `SnapOut`'s)
    first
    | (apply MsgF3Q.of_ne <;> intro h <;> (try simp only [Hty1, $args,*] at h) <;> revert h <;> tyd <;> done)
    | f3_tac
    -- (W02 `hBF`, stage 4) a snapshot's destination a recorded peer (`SnapOut`'s `Hpes`)
    first
    | (intro h <;> (try simp only [Hty1, $args,*] at h) <;> revert h <;> tyd <;> done)
    | (intro _; first | exact Hpes | (simp only [Hto1]; exact Hpes) | (simp only; rw [Hto1]; exact Hpes))
  -- (2026-11-24, the lifetime law) a `MsgSnap` past the attachment's term floor (`SendOk`'s `Hlt0`)
  · intro h; simp only [Hty1, Hte1, $args,*] at h ⊢
    all_goals first | exact Hlt0 | exact absurd h (by tyd) | trivial))

set_option hygiene false in
/-- Rewrite a getter's result by the case's facts `args`, so that `wp_auto` decides the tests. -/
local macro "getter_simp" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  all_goals try simp +decide only [Hty1, Hte1, Hto1, _root_.decide_false, _root_.decide_true, MsgVote, MsgVoteResp, MsgPreVote, MsgPreVoteResp, MsgApp, MsgAppResp, MsgHeartbeat, MsgHeartbeatResp,MsgCheckQuorum, MsgReadIndex, MsgReadIndexResp, MsgSnap, MsgProp, $args,*])

set_option hygiene false in
/-- `getters`' steps: a getter call (`GetType`, `GetTerm`, `GetTo` on the message `Hm`), or a load
of `r.id` or of `r.Term` (stored into the message as `m.Term = new(r.Term)`), each followed by
`getter_simp`. -/
local macro "get_type" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  icases msgOwnZ_read s.gh.sn.sz _ _ $$ Hm with ⟨Hm, Hmb⟩
  wp_apply wp_GetType.1 $$ [Hm] as Hm
  (· iexact Hm)
  ihave Hm := Hmb $$ Hm
  getter_simp [$args,*]))

set_option hygiene false in
local macro "get_term" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  icases msgOwnZ_read s.gh.sn.sz _ _ $$ Hm with ⟨Hm, Hmb⟩
  wp_apply wp_GetTerm.1 $$ [Hm] as Hm
  (· iexact Hm)
  ihave Hm := Hmb $$ Hm
  getter_simp [$args,*]))

set_option hygiene false in
local macro "get_to" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  icases msgOwnZ_read s.gh.sn.sz _ _ $$ Hm with ⟨Hm, Hmb⟩
  wp_apply wp_GetTo.1 $$ [Hm] as Hm
  (· iexact Hm)
  ihave Hm := Hmb $$ Hm
  getter_simp [$args,*]))

set_option hygiene false in
local macro "load_id" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  wp_apply raft.wp_load_idC $$ Hphys as Hphys
  getter_simp [$args,*]))

set_option hygiene false in
local macro "load_term" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  wp_apply raft.wp_load_TermC $$ Hphys as Hphys
  imod cellRO_alloc $$ «$r0» with #cTe
  icases msgOwnZ_store_Term s.gh.sn.sz _ _ $$ Hm with ⟨%pte, HTe, HbackT⟩
  wp_auto
  ihave Hm := HbackT $$ %_ %s.term HTe cTe
  getter_simp [$args,*]))

/-- `getters`' search: every step in turn (`wp_auto` last), as long as one applies. -/
local macro "getters_any" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  repeat (first
    | get_type [$args,*]
    | get_term [$args,*]
    | get_to [$args,*]
    | load_id [$args,*]
    | load_term [$args,*]
    | wp_auto)))

open Lean Elab Tactic in
/-- Run the body through its getter calls and the loads of `r.id`/`r.Term`, rewriting each result
by the case's facts so that `wp_auto` decides the tests. (2026-10-20) Each step is the one the
next redex asks for (`Dispatch.lean`: the getter it calls, the field it loads, else `wp_auto`):
trying each step in turn (`getters_any`) cost about half a second per step that does not fit.
Where a dispatched step fails, `getters_any` takes over from there; the run stops where
`wp_auto` does nothing. -/
local elab "getters" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let mut fuel := 1000
  while fuel > 0 do
    fuel := fuel - 1
    let step? : Option (TSyntax `tactic) ← do
      match ← StepProof.nextMethod? with
      | some "GetType" => pure (some (← `(tactic| get_type [$args,*])))
      | some "GetTerm" => pure (some (← `(tactic| get_term [$args,*])))
      | some "GetTo" => pure (some (← `(tactic| get_to [$args,*])))
      | some _ => pure none
      | none =>
        match ← StepProof.nextField? with
        | some "id" => pure (some (← `(tactic| load_id [$args,*])))
        | some "Term" => pure (some (← `(tactic| load_term [$args,*])))
        | _ => pure none
    let saved ← saveState
    match step? with
    | some t =>
      try evalTactic t
      catch _ =>
        saved.restore
        evalTactic (← `(tactic| getters_any [$args,*]))
        return
    | none =>
      try evalTactic (← `(tactic| wp_auto))
      catch _ =>
        saved.restore
        return

set_option hygiene false in
/-- The common tail once the routing decision has been made: take the queue out of
`ownRaftPhys`, build the one-element slice literal, append it, store the queue back. What is left
is the queue accessor's wand `Hback`, which wants the queued message (`Hm`) and its contribution to
the abstract outbox (`msgAbs`), and gives raft's state with the message recorded as just queued
(`NGhost.lq`); then the hook (`send_hook`). (Until slice 5 the hook ran here, untraced, before the
wand.) -/
local macro "send_tail " acc:term : tactic => `(tactic| (
  icases ($acc) $$ Hphys with ⟨%sl, %ls, Hf, Hq, Hq_cap, Hback⟩
  try wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %m_sl ⟨m_sl, -⟩
  try wp_auto
  wp_apply wp_slice_append $$ [Hq Hq_cap m_sl] as %q' ⟨Hq, Hq_cap, -⟩
  · iframe
  try wp_auto))

/-- (Q8 stage 1, slice 5) A traced message's event field at the stamped message is, as `MsgEvOf`
reads it, the queued abstraction's (`absMsgFrom`, whose context `MsgEvOf` does not read). -/
private theorem msgEvOf_absMsg_from (t : MsgType) (m' m : MessageM) (src T : w64)
    (ents : List EntryM) (ctx : List w8) (tm : TraceMsg)
    (h1 : m'.From' = src) (h2 : m'.Term' = T) (h3 : m'.To' = m.To') (h4 : m'.Reject' = m.Reject')
    (h5 : m'.Index' = m.Index') (h6 : m'.LogTerm' = m.LogTerm') (h7 : m'.Commit' = m.Commit')
    (h8 : m'.RejectHint' = m.RejectHint') :
    MsgEvOf (absMsg t m' ents) tm → MsgEvOf (absMsgFrom t m src T ents ctx) tm := by
  unfold MsgEvOf absMsg absMsgFrom
  simp only [Msg.mkV]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  exact id

/-- (Q8 stage 1, slice 5) **`send`'s hook, the message queued and recorded** (`NGhost.lq`): the
caller's gate run, raft's state lent to `traceSendMessage` with the message (`msgLend_lq`) under
`trOwn` (traced only), the record forgotten (`ownRaftPhysC_lq_pop`). The events the hook logs at
the queued message are within the gate's (`sendGate_le`). -/
private theorem send_hookW (wp_traceSendMessage : traceSendMessage.spec (GF := GF) (hG := hG))
    (c : CfgM) (r : Loc) (id : w64) (s : NState) (o : List Msg) (ml : Loc) (st : MsgSt)
    (oE : Option (TraceEv → Prop)) (Q : IProp GF) (ty0 : w32) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
        "Hphys" ∷ ownRaftPhysCV c c.voters r id { s with outbox := o, gh := { s.gh with lq := (ml, st) :: s.gh.lq } } ∗
        "Hgate" ∷ HookGateOpt s.gh.tr r oE Q ∗
        "%Hty0" ∷ ⌜st.msg.Type' = ty0⌝ ∗
        "%Hsn" ∷ ⌜s.gh.tr ≠ none → mtypeOf ty0 ≠ some .snap⌝ ∗
        "%HE" ∷ ⌜(oE = none ↔ sendGate id { s with outbox := o, gh := { s.gh with lq := (ml, st) :: s.gh.lq } } c st = none) ∧ ∀ E E', oE = some E → sendGate id { s with outbox := o, gh := { s.gh with lq := (ml, st) :: s.gh.lq } } c st = some E' → ∀ e, E' e → E e⌝ }}
      (App (App (Val #(functions traceSendMessage [])) (Val #r)) (Val #ml))
    {{ RET #(); ownRaftPhysCV c c.voters r id { s with outbox := o } ∗ Q }} := by
  iintro %Φ ⟨#Hpkg, Hphys, Hgate, %Hty0, %Hsn, %HE⟩ HΦ
  iapply (wp_ncfupd _ _ rfl)
  iunfold HookGateOpt at Hgate
  unfold ncfupd
  iintro Hnc
  imod Hgate $$ Hnc with ⟨Hnc, %tl, #Htl, %Hok, HF⟩
  imodintro
  iframe Hnc
  icases trOwn_split s.gh.tr _ $$ Hphys with ⟨Hown, Hownb⟩
  have Hsn' : s.gh.tr ≠ none → mtypeOf st.msg.Type' ≠ some .snap := by rw [Hty0]; exact Hsn
  ihave Hown := trOwn_pure s.gh.tr _ _ Hsn' $$ Hown
  iapply wp_traceSendMessage r ml tl s.gh.tr
      (sendGate id { s with outbox := o, gh := { s.gh with lq := (ml, st) :: s.gh.lq } } c st) Q
      (ownRaftPhysCV c c.voters r id { s with outbox := o, gh := { s.gh with lq := (ml, st) :: s.gh.lq } })
      $$ [Hpkg Hown HF]
  · iframe Hpkg
    isplitr
    · iexact Htl
    isplitr
    · ipureintro; exact Hok
    isplitl [Hown]
    · iapply trOwn_wand
      iframe Hown
      iintro ⟨HP, %Hφ⟩
      iexists c, id, { s with outbox := o, gh := { s.gh with lq := (ml, st) :: s.gh.lq } }
      iexists ownRaftPhysCV c c.voters r id { s with outbox := o, gh := { s.gh with lq := (ml, st) :: s.gh.lq } }
      -- (`lean` merge, stage 2) half of the queued message, which the queue holds at a content
      iexists ⟨dqh, DFrac.discard, false, st⟩
      iframe HP
      isplitr
      · iapply raftLend_self
      isplitr
      · iapply msgLend_lq c r id _ ml st (List.mem_cons_self ..)
      isplitr
      · ipureintro; exact ⟨Hφ, rfl⟩
      iintro HP; iexact HP
    iapply traceFireOpt_mono_E s.gh.tr tl oE _ Q HE.1 HE.2 $$ HF
  inext
  iintro ⟨Hown, HQ⟩
  ihave Hphys := Hownb $$ Hown
  ihave Hphys := ownRaftPhysC_lq_pop c r id _ $$ Hphys
  iapply HΦ
  iframe HQ
  iapply ownRaftPhysC_eq c r id _ _ ?_ $$ Hphys
  rfl

set_option hygiene false in
/-- The queued message's type is `m`'s, whatever the getters' rewriting left of it. -/
local macro "send_ty" : tactic => `(tactic| first
  | rfl
  | (subst Hm1; rfl)
  | (simp only [Hty1]; done)
  | exact Hvt
  | exact Hvt.symm
  | (rw [Hvt]; rfl)
  | (dsimp only; rw [Hty1, Hvt]; rfl)
  | (dsimp only; rw [Hty1, Hvt])
  | (dsimp only; rw [Hvt]; rfl)
  | exact HSnap
  | exact HSnap.symm
  | (rw [HSnap]; rfl)
  | (dsimp only; rw [Hty1, HSnap]; rfl)
  | (dsimp only; rw [Hty1, HSnap])
  | (dsimp only; rw [HSnap]; rfl)
  | exact HAR
  | exact HAR.symm
  | (rw [HAR]; rfl)
  | (dsimp only; rw [Hty1, HAR]; rfl)
  | (dsimp only; rw [Hty1, HAR])
  | (dsimp only; rw [HAR]; rfl)
  | exact HProp
  | exact HProp.symm
  | (rw [HProp]; rfl)
  | (dsimp only; rw [Hty1, HProp]; rfl)
  | (dsimp only; rw [Hty1, HProp])
  | (dsimp only; rw [HProp]; rfl)
  | exact HRI
  | exact HRI.symm
  | (rw [HRI]; rfl)
  | (dsimp only; rw [Hty1, HRI]; rfl)
  | (dsimp only; rw [Hty1, HRI])
  | (dsimp only; rw [HRI]; rfl))

set_option hygiene false in
/-- A stamped message's fields, as `msgEvOf_absMsg_from` wants them. -/
local macro "stamp_tac" : tactic => `(tactic| first
  | rfl
  | (subst Hm1; rfl)
  | (subst Hm1; simp only; done))

set_option hygiene false in
/-- (Q8 stage 1, slice 5) The hook, once `Hback` has closed raft's state with the message recorded
(`send_hookW`), then the return. `hout` proves that a traced message is, as the event reads it,
`out`'s (`sendGate_le`). -/
local macro "send_hook " hout:term:max : tactic => `(tactic| (
  wp_apply send_hookW wp_traceSendMessage _ _ _ s _ _ _ _ Q m.Type' $$ [Hphys Hgate] as ⟨Hphys, HQ⟩
  · isplitl [Hphys]
    · iexact Hphys
    isplitl [Hgate]
    · iexact Hgate
    isplitr
    · ipureintro; send_ty
    isplitr
    · ipureintro
      intro htr
      obtain ⟨_, htyx, hns⟩ := Htsnap htr
      rw [htyx]; exact fun e => hns (Option.some.inj e)
    ipureintro
    refine sendGate_le _ s _ _ _ _ _ _ ?_ $hout
    send_ty
  try wp_auto
  iapply HΦ
  iframe HQ))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1600000 in
theorem raft.send.wp_proof
    (wp_traceSendMessage : traceSendMessage.spec (GF := GF) (hG := hG))
    (wp_GetFrom : raftpb.Message.GetFrom.spec (GF := GF) (hG := hG))
    (wp_GetType : raftpb.Message.GetType.spec (GF := GF) (hG := hG))
    (wp_GetTerm : raftpb.Message.GetTerm.spec (GF := GF) (hG := hG))
    (wp_GetTo : raftpb.Message.GetTo.spec (GF := GF) (hG := hG)) :
    raft.send.spec (GF := GF) (hG := hG) := by
  intro c r id s ml m ents sn ctx rs out Q Hfrom Hok Hsn Hsh Hrs Htsnap
  wp_start as H
  iNamed H
  -- (2026-10-19, D21 M2r) the node's id nonzero, and the modes' facts
  icases ownRaftPhysC_id_nz c r id s $$ Hphys with ⟨%Hidnz, Hphys⟩
  wp_auto
  icases msgOwnZ_read s.gh.sn.sz _ _ $$ Hm with ⟨Hm, Hmb⟩
  wp_apply wp_GetFrom.1 $$ [$Hm] as Hm
  ihave Hm := Hmb $$ Hm
  obtain ⟨src, Hsrc_eq⟩ : ∃ src, src = if m.From' = W64 0 then id else m.From' := ⟨_, rfl⟩
  wp_join iprop(r_ptr ↦ r ∗ m_ptr ↦ ml ∗
      msgOwnZ s.gh.sn.sz ml (DFrac.own 1) ⟨{ m with From' := src }, ents, sn, ctx, rs⟩ ∗
      ownRaftPhysCV c c.voters r id s)
    with [r m Hm Hphys] as ⟨r, m, Hm, Hphys⟩
  · wp_apply raft.wp_load_idC $$ Hphys as Hphys
    imod cellRO_alloc $$ «$r0» with #c0
    icases msgOwnZ_store_From s.gh.sn.sz _ _ $$ Hm with ⟨%pf, Hpf, Hback⟩
    wp_auto
    ihave Hm := Hback $$ %_ %id Hpf c0
    rw [show src = id by rw [Hsrc_eq, ite_eq_left (by simpa using Hif)]]
    iframe
    ipureintro; rfl
  · have Hmeq : { m with From' := src } = m := by
      have Hne : m.From' ≠ W64 0 := by simpa using Hif
      rw [Hsrc_eq, ite_eq_right Hne]
    rw [Hmeq]
    iframe
  generalize Hm1 : ({ m with From' := src } : MessageM) = m1 at *
  have Hty1 : m1.Type' = m.Type' := by rw [← Hm1]
  have Hte1 : m1.Term' = m.Term' := by rw [← Hm1]
  have Hto1 : m1.To' = m.To' := by rw [← Hm1]
  have Hfr1 : m1.From' = src := by rw [← Hm1]
  -- (2026-10-22, D38a) a `MsgApp`'s shape, the caller's: `send` stamps only `From` and `Term`
  have Hsh1 : m1.Type' = MsgApp → AppShape ⟨m1, ents, sn, ctx, rs⟩ := by
    intro h; rw [Hty1] at h; have := Hsh h; subst Hm1; exact this
  have Hsrc : m.Type' ≠ MsgReadIndex → m.Type' ≠ MsgTransferLeader → m.Type' ≠ MsgProp →
      src = id := by
    intro Hne Hne2 Hne3
    rcases Hfrom with Hf | Hf | Hf | Hf | Hf
    · rw [Hsrc_eq, ite_eq_left Hf]
    · rw [Hsrc_eq, Hf]; split <;> simp_all
    · exact absurd Hf Hne
    · exact absurd Hf Hne2
    · exact absurd Hf Hne3
  unfold SendOk at Hok
  rcases Hok with ⟨ty, Hvoty, Hty, Hmterm, Hself, Hself2, Htc, rfl⟩ |
    ⟨ty, Hlty, Hty, Hmterm, Hself, Hstz, Hf3a, rfl⟩ |
    (⟨HSnap, Hsents, Hsctx, Hmterm, Hself, HnsF, Hstz, Hlt0⟩ | ⟨Htt, Htn, Hents0, Hctx0, Hmterm, Hzf, Hself, rfl, Hxw, Hxt, Hxs, Hxsrc⟩) |
    ⟨HAR, Hmterm, Hstz, Hself2, rfl⟩ |
    (⟨HProp, Hmterm, Hself, rfl⟩ | ⟨HRI, Hmterm, Hself, rfl⟩)
  · -- (a) a vote message: `Term` is kept. A request goes onto `r.msgs`, a response onto
    -- `r.msgsAfterAppend`.
    have Hs := Hsrc (by rcases Hvoty with h | h | h | h <;> rw [h] <;> tyne)
      (by rcases Hvoty with h | h | h | h <;> rw [h] <;> tyne)
      (by rcases Hvoty with h | h | h | h <;> rw [h] <;> tyne)
    subst Hs
    have Hot : OutTermOk s.term s.gh.tc m1 := by
      rw [OutTermOk, Hte1, Hty1]
      refine Htc.imp_right fun h => ⟨h, ?_, ?_⟩
      all_goals rcases Hvoty with h | h | h | h <;> rw [h] <;> tyne
    have Hns : ty ≠ .snap := by
      rintro rfl; rcases Hvoty with h | h | h | h <;> rw [h] at Hty <;> exact absurd Hty (by decide)
    have Habs : msgAbs ⟨m1, ents, sn, ctx, rs⟩ (some (absMsg ty m1 ents ctx)) :=
      Or.inr (Or.inl ⟨ty, by rw [Hty1]; exact Hty, Hns, rfl⟩)
    rcases Hvoty with Hvt | Hvt | Hvt | Hvt
    · getters [Hvt, Hmterm, Hself (.inl Hvt)]
      send_tail ownRaftPhysC_msgs
      ihave Hphys := Hback $$ %q' %ml %_ %(some (absMsg ty m1 ents ctx)) Hf Hq Hq_cap Hm %Habs %Hot
        %(fun _ => absMsg_noSnap Hns m1 ents ctx) [] [] []
      · sent_tac [Hvt, Hmterm] (fun h => Hself (.inl Hvt) h.symm)
      · ipureintro
        refine ⟨by simpa [Hto1] using Hself (.inl Hvt), ?_⟩
        simp only [Hty1]
        first | (simp [MsgAppResp]; done) | exact HnAR | (rw [Hvt]; tyne) | (rw [HSnap]; tyne) | (rw [HProp]; tyne) | (rw [HRI]; tyne) | (rcases Hlty with h | h | h | h <;> rw [h] <;> tyne) | (rcases Htt with h | h <;> rw [h] <;> tyne)
      · iapply tsSrc_ne; simp only [Hty1, Hvt]; tyne
      send_hook (fun t evt ht _ => ⟨_, List.mem_singleton_self _, fun tm => by obtain rfl : t = ty := Option.some.inj (ht.symm.trans (by first | exact Hty | (rw [← Hty]; simp only [Hvt, MsgVote, MsgVoteResp, MsgPreVote, MsgPreVoteResp, MsgSnap, MsgAppResp, MsgProp, MsgReadIndex]) | (rw [← Hty]; simp_all))); apply msgEvOf_absMsg_from <;> stamp_tac⟩)
      iapply ownRaftPhysC_eq _ _ _ _ ?_ $$ Hphys
      subst Hm1; rfl
    · getters [Hvt, Hmterm]
      send_tail ownRaftPhysC_msgsAA
      ihave Hphys := Hback $$ %q' %ml %_ %(some (absMsg ty m1 ents ctx)) Hf Hq Hq_cap Hm %Habs [] %Hot
        %(fun _ => absMsg_noSnap Hns m1 ents ctx) [] []
      · ipureintro
        subst Hm1
        refine ⟨by simp only [Hvt]; tyne, rfl, fun Hto => ?_⟩
        obtain ⟨He, Hc, Ht⟩ := Hself2 Hto
        exact ⟨Hmterm, He, Hc, fun h => by simp [Hvt, MsgAppResp, MsgVoteResp] at h, Ht⟩
      · sent_tac [Hvt, Hmterm] (absurd rfl h2)
      · iapply tsSrc_ne; simp only [Hty1, Hvt]; tyne
      send_hook (fun t evt ht _ => ⟨_, List.mem_singleton_self _, fun tm => by obtain rfl : t = ty := Option.some.inj (ht.symm.trans (by first | exact Hty | (rw [← Hty]; simp only [Hvt, MsgVote, MsgVoteResp, MsgPreVote, MsgPreVoteResp, MsgSnap, MsgAppResp, MsgProp, MsgReadIndex]) | (rw [← Hty]; simp_all))); apply msgEvOf_absMsg_from <;> stamp_tac⟩)
      iapply ownRaftPhysC_eq _ _ _ _ ?_ $$ Hphys
      subst Hm1; rfl
    · getters [Hvt, Hmterm, Hself (.inr Hvt)]
      send_tail ownRaftPhysC_msgs
      ihave Hphys := Hback $$ %q' %ml %_ %(some (absMsg ty m1 ents ctx)) Hf Hq Hq_cap Hm %Habs %Hot
        %(fun _ => absMsg_noSnap Hns m1 ents ctx) [] [] []
      · sent_tac [Hvt, Hmterm] (fun h => Hself (.inr Hvt) h.symm)
      · ipureintro
        refine ⟨by simpa [Hto1] using Hself (.inr Hvt), ?_⟩
        simp only [Hty1]
        first | (simp [MsgAppResp]; done) | exact HnAR | (rw [Hvt]; tyne) | (rw [HSnap]; tyne) | (rw [HProp]; tyne) | (rw [HRI]; tyne) | (rcases Hlty with h | h | h | h <;> rw [h] <;> tyne) | (rcases Htt with h | h <;> rw [h] <;> tyne)
      · iapply tsSrc_ne; simp only [Hty1, Hvt]; tyne
      send_hook (fun t evt ht _ => ⟨_, List.mem_singleton_self _, fun tm => by obtain rfl : t = ty := Option.some.inj (ht.symm.trans (by first | exact Hty | (rw [← Hty]; simp only [Hvt, MsgVote, MsgVoteResp, MsgPreVote, MsgPreVoteResp, MsgSnap, MsgAppResp, MsgProp, MsgReadIndex]) | (rw [← Hty]; simp_all))); apply msgEvOf_absMsg_from <;> stamp_tac⟩)
      iapply ownRaftPhysC_eq _ _ _ _ ?_ $$ Hphys
      subst Hm1; rfl
    · getters [Hvt, Hmterm]
      send_tail ownRaftPhysC_msgsAA
      ihave Hphys := Hback $$ %q' %ml %_ %(some (absMsg ty m1 ents ctx)) Hf Hq Hq_cap Hm %Habs [] %Hot
        %(fun _ => absMsg_noSnap Hns m1 ents ctx) [] []
      · ipureintro
        subst Hm1
        refine ⟨by simp only [Hvt]; tyne, rfl, fun Hto => ?_⟩
        obtain ⟨He, Hc, Ht⟩ := Hself2 Hto
        exact ⟨Hmterm, He, Hc, fun h => by simp [Hvt, MsgAppResp, MsgPreVoteResp] at h, Ht⟩
      · sent_tac [Hvt, Hmterm] (absurd rfl h3)
      · iapply tsSrc_ne; simp only [Hty1, Hvt]; tyne
      send_hook (fun t evt ht _ => ⟨_, List.mem_singleton_self _, fun tm => by obtain rfl : t = ty := Option.some.inj (ht.symm.trans (by first | exact Hty | (rw [← Hty]; simp only [Hvt, MsgVote, MsgVoteResp, MsgPreVote, MsgPreVoteResp, MsgSnap, MsgAppResp, MsgProp, MsgReadIndex]) | (rw [← Hty]; simp_all))); apply msgEvOf_absMsg_from <;> stamp_tac⟩)
      iapply ownRaftPhysC_eq _ _ _ _ ?_ $$ Hphys
      subst Hm1; rfl
  · -- (b) `Term` must be unset and is stamped with `r.Term` (= `s.term`); not a
    -- response, so onto `r.msgs` after the self-address check.
    have Hs := Hsrc (by rcases Hlty with h | h | h | h <;> rw [h] <;> tyne)
      (by rcases Hlty with h | h | h | h <;> rw [h] <;> tyne)
      (by rcases Hlty with h | h | h | h <;> rw [h] <;> tyne)
    subst Hs
    have Hns : ty ≠ .snap := by
      rintro rfl; rcases Hlty with h | h | h | h <;> rw [h] at Hty <;> exact absurd Hty (by decide)
    -- (2026-10-20) the body once for the four types, its tests decided by the types it tests
    -- for (as in (c)); the split only for the pure facts at the end
    obtain ⟨HnProp, HnAR, HnV, HnVR, HnRI, HnPV, HnPVR⟩ : m.Type' ≠ MsgProp ∧
        m.Type' ≠ MsgAppResp ∧ m.Type' ≠ MsgVote ∧ m.Type' ≠ MsgVoteResp ∧
        m.Type' ≠ MsgReadIndex ∧ m.Type' ≠ MsgPreVote ∧ m.Type' ≠ MsgPreVoteResp := by
      rcases Hlty with h | h | h | h <;> rw [h] <;>
        exact ⟨by tyne, by tyne, by tyne, by tyne, by tyne, by tyne, by tyne⟩
    simp only [MsgVote, MsgVoteResp, MsgPreVote, MsgPreVoteResp, MsgApp, MsgAppResp, MsgHeartbeat, MsgHeartbeatResp,MsgCheckQuorum, MsgReadIndex, MsgReadIndexResp, MsgSnap, MsgProp] at HnProp HnAR HnV HnVR HnRI HnPV HnPVR
    getters [Hmterm, Hself, HnProp, HnAR, HnV, HnVR, HnRI, HnPV, HnPVR]
    send_tail ownRaftPhysC_msgs
    ihave Hphys := Hback $$ %q' %ml %_ %_ Hf Hq Hq_cap Hm [] [] [] [] [] []
    · ipureintro
      rcases Hlty with Hvt | Hvt | Hvt | Hvt <;>
        exact Or.inr (Or.inl ⟨ty, by tyfact Hvt, Hns, rfl⟩)
    · ipureintro
      exact .inl (by first | exact Int.le_refl _ | (rw [Hte1, Hmterm]; word))
    · ipureintro; exact fun _ => absMsg_noSnap Hns _ _ _
    · rcases Hlty with Hvt | Hvt | Hvt | Hvt <;> sent_tac [Hvt] (fun h => Hself h.symm)
    · ipureintro
      refine ⟨by simpa [Hto1] using Hself, ?_⟩
      simp only [Hty1]
      first | (simp [MsgAppResp]; done) | exact HnAR | (rw [Hvt]; tyne) | (rw [HSnap]; tyne) | (rw [HProp]; tyne) | (rw [HRI]; tyne) | (rcases Hlty with h | h | h | h <;> rw [h] <;> tyne) | (rcases Htt with h | h <;> rw [h] <;> tyne)
    · rcases Hlty with Hvt | Hvt | Hvt | Hvt <;> (iapply tsSrc_ne; simp only [Hty1, Hvt]; tyne)
    send_hook (fun t evt ht _ => ⟨_, List.mem_singleton_self _, fun tm => by obtain rfl : t = ty := Option.some.inj (ht.symm.trans (by first | exact Hty | (rw [← Hty]; simp only [Hvt, MsgVote, MsgVoteResp, MsgPreVote, MsgPreVoteResp, MsgSnap, MsgAppResp, MsgProp, MsgReadIndex]) | (rw [← Hty]; simp_all))); apply msgEvOf_absMsg_from <;> stamp_tac⟩)
    iapply ownRaftPhysC_eq _ _ _ _ ?_ $$ Hphys
    subst Hm1; rfl
  · -- (c') `MsgSnap`: (b)'s path through the body; the abstract message is the
    -- snapshot's, `absSnapFrom`, at the message's snapshot `sv`.
    have Hs := Hsrc (by rw [HSnap]; tyne) (by rw [HSnap]; tyne) (by rw [HSnap]; tyne)
    subst Hs
    obtain ⟨sv, rfl, rfl, Hf3s, Hpes⟩ := Hsn HSnap
    getters [HSnap, Hmterm, Hself]
    send_tail ownRaftPhysC_msgs
    ihave Hphys := Hback $$ %q' %ml %_ %_ Hf Hq Hq_cap Hm [] [] [] [] [] []
    · ipureintro
      exact Or.inr (Or.inr ⟨sv, by simp only [Hty1, HSnap, MsgVote, MsgVoteResp, MsgPreVote, MsgPreVoteResp, MsgApp, MsgAppResp, MsgHeartbeat, MsgHeartbeatResp,MsgCheckQuorum, MsgReadIndex, MsgReadIndexResp, MsgSnap, MsgProp]; rfl, rfl, rfl⟩)
    · ipureintro
      exact .inl (by first | exact Int.le_refl _ | (rw [Hte1, Hmterm]; word))
    · ipureintro; intro h; rw [HnsF] at h; cases h
    -- (2026-10-20, D22 S-c) `SentMsgOk` past term `0` for good with transfer off, outside the
    -- no-snapshot mode too: a leader's snapshot, stamped, to another node
    · sent_tac [HSnap] (fun h => Hself h.symm)
    · ipureintro
      refine ⟨by simpa [Hto1] using Hself, ?_⟩
      simp only [Hty1]
      first | (simp [MsgAppResp]; done) | exact HnAR | (rw [Hvt]; tyne) | (rw [HSnap]; tyne) | (rw [HProp]; tyne) | (rw [HRI]; tyne) | (rcases Hlty with h | h | h | h <;> rw [h] <;> tyne) | (rcases Htt with h | h <;> rw [h] <;> tyne)
    · iunfold tsSrc at Hsrc
      icases Hsrc with (%Hn | ⟨%sv', %Hsv', #Hc⟩)
      · exact (Hn rfl).elim
      · obtain rfl := Option.some.inj Hsv'; unfold tsSrc; iright; iexists sv; isplitr
        · ipureintro; rfl
        iexact Hc
    send_hook (fun t evt ht hev => by obtain rfl : t = .snap := Option.some.inj (ht.symm.trans (by first | rfl | (rw [HSnap]; rfl))); simp [sendEvt] at hev)
    iapply ownRaftPhysC_eq _ _ _ _ ?_ $$ Hphys
    subst Hm1; rfl
  · -- (c) a type the model does not see: stamped, onto `r.msgs`, and it drops out of
    -- the abstract outbox.
    have Hty : mtypeOf m.Type' = none := by rcases Htt with h | h <;> rw [h] <;> rfl
    obtain ⟨HnProp, HnA, HnAR, HnV, HnVR, HnS, HnH, HnHR, HnRI, HnRIR, HnPV, HnPVR⟩ :=
      mtypeOf_None_ne _ Hty
    simp only [MsgVote, MsgVoteResp, MsgPreVote, MsgPreVoteResp, MsgApp, MsgAppResp, MsgHeartbeat, MsgHeartbeatResp,MsgCheckQuorum, MsgReadIndex, MsgReadIndexResp, MsgSnap, MsgProp] at HnProp HnAR HnV HnVR HnRI HnPV HnPVR
    getters [Hmterm, Hself, HnProp, HnAR, HnV, HnVR, HnRI, HnPV, HnPVR]
    send_tail ownRaftPhysC_msgs
    ihave Hphys := Hback $$ %q' %ml %_ %none Hf Hq Hq_cap Hm [] [] [] [] [] []
    · ipureintro
      exact Or.inl ⟨by simp only [Hty1]; exact Hty, rfl⟩
    · ipureintro
      exact .inl (by first | exact Int.le_refl _ | (rw [Hte1, Hmterm]; word))
    · ipureintro; intro _ x hx; cases hx
    · ipureintro
      have Hsrc0 : src ≠ W64 0 := by
        rw [Hsrc_eq]; split
        · exact Hidnz
        · assumption
      simp only
      refine ⟨⟨?_, by rw [Hfr1]; exact Hsrc0, ⟨fun h => ?_, fun _ => by subst Hm1; exact Hzf⟩,
        fun h hz => ?_, ?_, fun h => ?_,
        fun _ => ⟨Hents0, Hctx0⟩, Hrs⟩, fun h => ?_, fun h => ?_, fun htr => ?_,
        fun hx => absurd (Hxs.symm.trans hx) Bool.noConfusion, ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩, fun h => ?_, fun h => ?_,
          -- (F3) neither an append nor a snapshot
          MsgF3Q.of_ne
            (fun h => by rcases Htt with h' | h' <;> (try simp only [Hty1] at h) <;> rw [h'] at h <;> exact absurd h (by tyd))
            (fun h => by rcases Htt with h' | h' <;> (try simp only [Hty1] at h) <;> rw [h'] at h <;> exact absurd h (by tyd)),
          -- (W02 `hBF`, stage 4) not a snapshot
          fun h => by rcases Htt with h' | h' <;> (try simp only [Hty1] at h) <;> rw [h'] at h <;> exact absurd h (by tyd)⟩,
        fun h => ?_⟩
      · rcases Htt with h | h <;> rw [h] <;> simp [sentShapeTypes]
      · rcases Htt with h' | h' <;> rw [h'] at h <;> exact absurd h (by tyd)
      · rcases Htt with h' | h'
        · exact Htn h' hz
        · exact h (.inr (.inr h'))
      · intro _ _ _ _ hTL _
        rcases Htt with h' | h'
        · rw [Hfr1, Hsrc (by rw [h']; tyd) (by rw [h']; tyd) (by rw [h']; tyd)]
          exact fun e => Hself e.symm
        · exact absurd h' hTL
      · rcases Htt with h' | h' <;> rw [h'] at h <;> exact absurd h (by tyd)
      · rcases h with h | h | h | h <;> rcases Htt with h' | h' <;> rw [h'] at h <;> exact absurd h (by tyd)
      · exact Hxw h
      · -- (2026-11-12, implementation step 3) untraced: the premise refutes a traced node
        obtain ⟨_, htyx, -⟩ := Htsnap (Option.isSome_iff_ne_none.1 htr)
        rw [htyx] at Hty; cases Hty
      -- (antithesis parity B1, Q3) `XQOk`: a `MsgTimeoutNow` from the node (`From` unset), at its
      -- term (`Htn`); not self-addressed (`Hself`); at the node's term (stamped)
      · simp only [Hty1] at h
        rw [Hfr1, Hsrc (by rw [h]; tyd) (by rw [h]; tyd) (by rw [h]; tyd)]
      · simp only [Hty1] at h ⊢
        exact Htn h
      · simp only [Hto1]; exact Hself
      · simp only; exact Int.le_refl _
      -- (option (b)) recorded in `NGhost.xt` (`Hxt`), at the node's term (stamped)
      · simp only [Hty1] at h
        simp only [Hto1]
        exact Hxt h
      -- (antithesis parity B1, transfer source) the sender: the node's id for an unset `From`
      -- (`src`), else the request's, recorded in `NGhost.xsrc` (`Hxsrc`)
      · simp only [Hty1] at h
        rw [Hfr1, Hsrc_eq]
        split
        · exact .inl rfl
        · exact .inr (Hxsrc h)
      · rcases Htt with h' | h' <;> (try simp only [Hty1] at h) <;> rw [h'] at h <;> exact absurd h (by tyd)
    · ipureintro
      refine ⟨by simpa [Hto1] using Hself, ?_⟩
      simp only [Hty1]
      first | (simp [MsgAppResp]; done) | exact HnAR | (rw [Hvt]; tyne) | (rw [HSnap]; tyne) | (rw [HProp]; tyne) | (rw [HRI]; tyne) | (rcases Hlty with h | h | h | h <;> rw [h] <;> tyne) | (rcases Htt with h | h <;> rw [h] <;> tyne)
    · iapply tsSrc_ne; simp only [Hty1]; exact HnS
    send_hook (fun t evt ht _ => by rw [Hty] at ht; cases ht)
    iapply ownRaftPhysC_eq _ _ _ _ ?_ $$ Hphys
    rfl
  · -- (d) `MsgAppResp`: stamped, and a response, so onto `r.msgsAfterAppend`; it may
    -- be self-addressed (`appendEntry` does exactly that).
    have Hs := Hsrc (by rw [HAR]; tyne) (by rw [HAR]; tyne) (by rw [HAR]; tyne)
    subst Hs
    getters [HAR, Hmterm]
    send_tail ownRaftPhysC_msgsAA
    ihave Hphys := Hback $$ %q' %ml %_ %_ Hf Hq Hq_cap Hm [] [] [] [] [] []
    · ipureintro
      exact Or.inr (Or.inl ⟨.appResp, by simp only [Hty1, HAR, MsgVote, MsgVoteResp, MsgPreVote, MsgPreVoteResp, MsgApp, MsgAppResp, MsgHeartbeat, MsgHeartbeatResp,MsgCheckQuorum, MsgReadIndex, MsgReadIndexResp, MsgSnap, MsgProp]; rfl, by decide, rfl⟩)
    · ipureintro
      subst Hm1
      refine ⟨by simp [HAR, MsgVote, MsgVoteResp, MsgPreVote, MsgPreVoteResp, MsgApp, MsgAppResp, MsgHeartbeat, MsgHeartbeatResp,MsgCheckQuorum, MsgReadIndex, MsgReadIndexResp, MsgSnap, MsgProp], rfl, fun Hto => ?_⟩
      obtain ⟨He, Hc, Hrj⟩ := Hself2 (by simpa using Hto)
      exact ⟨Hstz, He, Hc, fun _ => Hrj, by simp [HAR, MsgVote, MsgVoteResp, MsgPreVote, MsgPreVoteResp, MsgApp, MsgAppResp, MsgHeartbeat, MsgHeartbeatResp,MsgCheckQuorum, MsgReadIndex, MsgReadIndexResp, MsgSnap, MsgProp]⟩
    · ipureintro
      exact .inl (by first | exact Int.le_refl _ | (rw [Hte1, Hmterm]; word))
    · ipureintro; exact fun _ => absMsg_noSnap (by decide) _ _ _
    · have Hrj1 : m1.Reject' = m.Reject' := by rw [← Hm1]
      sent_tac [HAR, Hmterm] (fun h => by
        have := (Hself2 h.symm).2.2; rw [Hrj1, this] at h4; exact absurd (h4 (by tyd)) (by simp))
    · iapply tsSrc_ne; simp only [Hty1, HAR]; tyne
    send_hook (fun t evt ht _ => ⟨_, List.mem_singleton_self _, fun tm => by obtain rfl : t = .appResp := Option.some.inj (ht.symm.trans (by first | rfl | (rw [HAR]; rfl))); apply msgEvOf_absMsg_from <;> stamp_tac⟩)
    iapply ownRaftPhysC_eq _ _ _ _ ?_ $$ Hphys
    subst Hm1; rfl
  · -- (e) a forwarded proposal: `Term` stays zero; not a response; (2026-11-28, #44) from `src`,
    -- as a read-index request
    getters [HProp, Hmterm, Hself]
    send_tail ownRaftPhysC_msgs
    ihave Hphys := Hback $$ %q' %ml %_ %(some (absMsg .propose m1 ents ctx)) Hf Hq Hq_cap Hm [] [] [] [] [] []
    · ipureintro
      exact Or.inr (Or.inl ⟨.propose, by rw [Hty1, HProp]; rfl, by decide, rfl⟩)
    · ipureintro
      exact .inl (by first | exact Int.le_refl _ | (rw [Hte1, Hmterm]; word))
    · ipureintro; exact fun _ => absMsg_noSnap (by decide) _ _ _
    · have Hsrc0 : src ≠ W64 0 := by
        rw [Hsrc_eq]; split
        · exact Hidnz
        · assumption
      sent_tac [HProp, Hmterm] (absurd rfl hp)
    · ipureintro
      refine ⟨by simpa [Hto1] using Hself, ?_⟩
      simp only [Hty1]
      first | (simp [MsgAppResp]; done) | exact HnAR | (rw [Hvt]; tyne) | (rw [HSnap]; tyne) | (rw [HProp]; tyne) | (rw [HRI]; tyne) | (rcases Hlty with h | h | h | h <;> rw [h] <;> tyne) | (rcases Htt with h | h <;> rw [h] <;> tyne)
    · iapply tsSrc_ne; simp only [Hty1, HProp]; tyne
    send_hook (fun t evt ht hev => by obtain rfl : t = .propose := Option.some.inj (ht.symm.trans (by first | rfl | (rw [HProp]; rfl))); simp [sendEvt] at hev)
    iapply ownRaftPhysC_eq _ _ _ _ ?_ $$ Hphys
    subst Hm1 Hsrc_eq; simp only [sendMsgs, absMsg, Hmterm]; rfl
  · -- (e') a forwarded `MsgReadIndex` (2026-10-12): as a proposal, from `src`
    getters [HRI, Hmterm, Hself]
    send_tail ownRaftPhysC_msgs
    ihave Hphys := Hback $$ %q' %ml %_ %(some (absMsg .readIndex m1 ents ctx)) Hf Hq Hq_cap Hm [] [] [] [] [] []
    · ipureintro
      exact Or.inr (Or.inl ⟨.readIndex, by rw [Hty1, HRI]; rfl, by decide, rfl⟩)
    · ipureintro
      exact .inl (by first | exact Int.le_refl _ | (rw [Hte1, Hmterm]; word))
    · ipureintro; exact fun _ => absMsg_noSnap (by decide) _ _ _
    · have Hsrc0 : src ≠ W64 0 := by
        rw [Hsrc_eq]; split
        · exact Hidnz
        · assumption
      sent_tac [HRI, Hmterm] (absurd rfl h1)
    · ipureintro
      refine ⟨by simpa [Hto1] using Hself, ?_⟩
      simp only [Hty1]
      first | (simp [MsgAppResp]; done) | exact HnAR | (rw [Hvt]; tyne) | (rw [HSnap]; tyne) | (rw [HProp]; tyne) | (rw [HRI]; tyne) | (rcases Hlty with h | h | h | h <;> rw [h] <;> tyne) | (rcases Htt with h | h <;> rw [h] <;> tyne)
    · iapply tsSrc_ne; simp only [Hty1, HRI]; tyne
    send_hook (fun t evt ht hev => by obtain rfl : t = .readIndex := Option.some.inj (ht.symm.trans (by first | rfl | (rw [HRI]; rfl))); simp [sendEvt] at hev)
    iapply ownRaftPhysC_eq _ _ _ _ ?_ $$ Hphys
    subst Hm1 Hsrc_eq; simp only [sendMsgs, absMsg, Hmterm]; rfl

end proof

end EtcdGrove
end Perennial
