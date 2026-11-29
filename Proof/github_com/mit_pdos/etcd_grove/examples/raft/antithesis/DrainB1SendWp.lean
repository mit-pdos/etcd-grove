/-
Lean-first (no Rocq counterpart). #33 parity B1, driver group E: `DrainB1Phases.lean`'s
`drainSendB1.stmt` proved: `node.drain`'s send loop (`node.drain.sendE`, S4's `DrainSendWp` over the
parity vocabulary), over the `Ready`'s messages, each frozen first (`frozenMsg`, raft's `msgOwnZ`
read-only). For each: `early` is `false` (no `isRequest` skip); the cause reported (`reportCause`,
`causeOwn_report`: the handled message's `recv`, or nothing); the `send` report built (`sendEv`) and
emitted (`emit`, `report_upd`): a protocol message's `evSend` (`sendHstep`, raft's facts grown by
the message's, `sendExt_b1`) or a transfer message's `evSendX` (`sendXHstep`); the message handed
to `sendMsg` with its `sendFacts` (a proposal not forwarded, or in flight: `netFacts_of_pend`,
`xnetFacts_of_ready`). The pending messages' facts are the run's invariant's at the first view
(`drainMid_peek`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB1Phases
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB1Ext
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.RangeRo
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB1Report
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessRun
public import Proof.ReceiptTactics

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts]

theorem mtypeOf_propose_s {t : w32} (H : mtypeOf t = some .propose) : t = MsgProp := by
  have key : ∀ k : Int, uint.Z t = k → t = W32 k := fun k hk => by rw [← hk]; simp
  unfold mtypeOf at H
  split at H <;> cases H
  rename_i hk; rw [key _ hk]; rfl

/-- A transfer reading's type and term. -/
theorem xmsgOf_type {st : MsgSt} {x : XMsg} (h : xmsgOf st = some x) :
    (st.msg.Type' = MsgTimeoutNow ∨ st.msg.Type' = MsgTransferLeader) ∧ x.term = st.msg.Term' := by
  unfold xmsgOf at h
  by_cases h1 : st.msg.Type' = MsgTimeoutNow
  · rw [if_pos h1] at h; cases h; exact ⟨.inl h1, rfl⟩
  · rw [if_neg h1] at h
    by_cases h2 : st.msg.Type' = MsgTransferLeader
    · rw [if_pos h2] at h; cases h; exact ⟨.inr h2, rfl⟩
    · rw [if_neg h2] at h; cases h

theorem xmsgOf_ne_snap {st : MsgSt} {x : XMsg} (h : xmsgOf st = some x) : st.msg.Type' ≠ MsgSnap := by
  intro hs
  have e := congrArg mtypeOf hs
  rw [show mtypeOf MsgSnap = some .snap from rfl] at e
  rcases (xmsgOf_type h).1 with h1 | h1 <;> rw [h1] at e
  · rw [show mtypeOf MsgTimeoutNow = none from rfl] at e; cases e
  · rw [show mtypeOf MsgTransferLeader = none from rfl] at e; cases e

/-- The pending lists after the `i`th message: a protocol message's reading heads the first. -/
theorem filterMap_drop_some {β : Type _} {f : QMsg → Option β} {ms : List QMsg} {i : Nat}
    (hi : i < ms.length) {b : β} (h : f ms[i] = some b) :
    (ms.drop i).filterMap f = b :: (ms.drop (i + 1)).filterMap f := by
  rw [List.drop_eq_getElem_cons hi, List.filterMap_cons, h]

theorem filterMap_drop_none {β : Type _} {f : QMsg → Option β} {ms : List QMsg} {i : Nat}
    (hi : i < ms.length) (h : f ms[i] = none) :
    (ms.drop i).filterMap f = (ms.drop (i + 1)).filterMap f := by
  rw [List.drop_eq_getElem_cons hi, List.filterMap_cons, h]

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]

/-! ## The frozen messages -/

/-- **A `Ready`'s message frozen** (persistent): read-only at a content without unknown fields in
its snapshot's conf state, which is the message's. -/
def frozenMsg (l : Loc) (st : MsgSt) : IProp GF :=
  iprop(∃ c : MsgC, msgPtsCC l DFrac.discard DFrac.discard false c ∗ ⌜c.model = st ∧ c.csUfNil⌝)

instance frozenMsg_persistent (l : Loc) (st : MsgSt) : Persistent (frozenMsg (GF := GF) l st) := by
  unfold frozenMsg; infer_instance

theorem frozenMsg_ptsC (l : Loc) (st : MsgSt) :
    frozenMsg (GF := GF) l st ⊢ msgPtsC l DFrac.discard DFrac.discard false st := by
  unfold frozenMsg
  iintro ⟨%c, #Hc, %H⟩
  rw [← H.1]
  iapply msgPtsCC_msgPtsC _ _ _ _ c H.2
  iexact Hc

theorem msgOwnZ_frozen (l : Loc) (dq : DFrac) (st : MsgSt) :
    msgOwnZ (GF := GF) false l dq st ⊢ |==> frozenMsg l st := by
  unfold msgOwnZ frozenMsg
  iintro ⟨%c, Hc, %H⟩
  imod msgPtsCC_persist _ _ _ $$ Hc with Hc
  imodintro
  iexists c
  iframe Hc
  ipureintro; exact ⟨H.1, H.2.1.1⟩

/-! ## The loop head's rest, opened for the reports -/

/-- The cause cell after the cause's report: `nil`, nothing pending. -/
theorem causeOwn_told (γ : AntNames) (j : Fin γ.R.N) (v : AntSim.NodeView)
    (h : v.byE = go!"recv" → v.told = true) : ⊢ causeOwn (GF := GF) γ j v null := by
  unfold causeOwn
  rw [if_neg (fun hp => by rw [h hp.1] at hp; cases hp.2)]
  iunfold pendingCause
  ileft
  ipureintro; exact ⟨rfl, rfl⟩

end proof

/-! ## The send loop -/

attribute [-instance] pure_wp_slice_for_range

section send
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]

end send

end AntHarness
end EtcdGrove
end Perennial
