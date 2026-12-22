-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/TracedStepGates.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Lean-first (no Rocq counterpart). Q8 stage 1, slice 11 (2026-11-10): what `raft.Step`'s proof and its
untraced instance need of its gates (`LemmasStepGates.lean`; `notes/decisions.md`, "Q8 stage 1 (slice
11)"):
- `traceReceiveMessage.gated`: the receive hook's spec at `Step`'s entry, from `traceReceiveMessage.spec`,
  with the caller's gate (`HookGateOpt`, as `raft.send`'s) and the message as `Step` holds it (`msgIn`);
  raft's state and the message lent to the hook when traced (`raftLend_sep`, `msgLend_sep_some`);
- the gates of an untraced node (`stepGates_none` and the bundles'), every resource one `X`, from the
  struct's nil logger: `raft.Step.untraced` and `raft.appliedTo` (through `raft.Step.wp_proofMsgProp`) use them.
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.LemmasStepGates
public import KvRaft.Proof.go_etcd_io.raft.v3.TracedUntraced

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- The preamble keeps the ghost fields. -/
theorem preState_gh (s : NState) (m : MessageM) (pvs : GMap w64 Progress) :
    (preState s m pvs).gh = s.gh := by
  unfold preState; split <;> rfl

/-- ... and the log. -/
theorem preState_logst (s : NState) (m : MessageM) (pvs : GMap w64 Progress) :
    (preState s m pvs).logst = s.logst := by
  unfold preState; split <;> rfl

/-- ... and the outbox (2026-11-10, slice 14). -/
theorem preState_outbox (s : NState) (m : MessageM) (pvs : GMap w64 Progress) :
    (preState s m pvs).outbox = s.outbox := by
  unfold preState; split <;> rfl

theorem preState_bf {s : NState} {m : MessageM} (h : PreBF m s) (pvs : GMap w64 Progress) :
    preState s m pvs = { becomeFollower s m.Term' (preLead m) with prvals := pvs } := by
  simp only [preState, h, ↓reduceIte]

theorem preState_nobf {s : NState} {m : MessageM} (h : ¬ PreBF m s) (pvs : GMap w64 Progress) :
    preState s m pvs = s := by
  simp only [preState, h, ↓reduceIte]

/-- The preamble's result at a state whose ghost fields differ only in `xw` and `xs` (2026-11-24, #33
S4): the same, with those fields. -/
theorem preState_xw_xs (s : NState) (m : MessageM) (pvs : GMap w64 Progress) (X Y : GSet (w64 × w64))
    (b : Bool) (Z : GSet w64) :
    preState ({ s with gh := { s.gh with xw := X, xt := Y, xs := b, xsrc := Z } } : NState) m pvs =
      { preState s m pvs with gh := { (preState s m pvs).gh with xw := X, xt := Y, xs := b, xsrc := Z } } := by
  rw [preState_gh]
  by_cases h : PreBF m s
  · have h' : PreBF m ({ s with gh := { s.gh with xw := X, xt := Y, xs := b, xsrc := Z } } : NState) := h
    rw [preState_bf h, preState_bf h']
    rfl
  · have h' : ¬ PreBF m ({ s with gh := { s.gh with xw := X, xt := Y, xs := b, xsrc := Z } } : NState) := h
    rw [preState_nobf h, preState_nobf h']

/-- The preamble leaves the role, or makes a follower. -/
theorem preState_role_cases (s : NState) (m : MessageM) (pvs : GMap w64 Progress) :
    (preState s m pvs).role = .follower ∨ (preState s m pvs).role = s.role := by
  unfold preState; split
  · exact .inl rfl
  · exact .inr rfl

/-- No step-down: a message of no higher term ... -/
theorem PreBF.of_le {m : MessageM} {s : NState} (h : uint.Z m.Term' ≤ uint.Z s.term) : ¬ PreBF m s :=
  fun h' => by have := h'.1; omega

/-- ... a local one ... -/
theorem PreBF.of_zero {m : MessageM} {s : NState} (h : m.Term' = W64 0) : ¬ PreBF m s :=
  fun h' => by
    have h1 := h'.1
    have h2 : uint.Z m.Term' = 0 := by rw [h]; rfl
    have := uint_Z_nonneg s.term
    omega

/-- ... a pre-vote request ... -/
theorem PreBF.of_prevote {m : MessageM} {s : NState} (h : m.Type' = MsgPreVote) : ¬ PreBF m s :=
  fun h' => h'.2.1 h

/-- ... a granted pre-vote response. -/
theorem PreBF.of_prevoteresp {m : MessageM} {s : NState} (h : m.Type' = MsgPreVoteResp)
    (hr : m.Reject' = false) : ¬ PreBF m s :=
  fun h' => h'.2.2 ⟨h, hr⟩

/-- A step-down: a message of a higher term but those. -/
theorem PreBF.of_gt {m : MessageM} {s : NState} (h : uint.Z s.term < uint.Z m.Term')
    (h1 : m.Type' ≠ MsgPreVote) (h2 : m.Type' = MsgPreVoteResp → m.Reject' = true) : PreBF m s :=
  ⟨h, h1, fun ⟨a, b⟩ => by rw [h2 a] at b; cases b⟩

/-- The step-down's leader: a leader's message's sender ... -/
theorem preLead_from {m : MessageM} (h : m.Type' = MsgApp ∨ m.Type' = MsgHeartbeat ∨ m.Type' = MsgSnap) :
    preLead m = m.From' := by
  simp only [preLead, h, ↓reduceIte]

/-- ... else none. -/
theorem preLead_none {m : MessageM} (h1 : m.Type' ≠ MsgApp) (h2 : m.Type' ≠ MsgHeartbeat)
    (h3 : m.Type' ≠ MsgSnap) : preLead m = W64 0 := by
  have h : ¬ (m.Type' = MsgApp ∨ m.Type' = MsgHeartbeat ∨ m.Type' = MsgSnap) := by
    rintro (h | h | h) <;> contradiction
  simp only [preLead, h, ↓reduceIte]

theorem preState_bf' {s : NState} {m : MessageM} {lead : w64} (h : PreBF m s) (hl : preLead m = lead)
    (pvs : GMap w64 Progress) :
    preState s m pvs = { becomeFollower s m.Term' lead with prvals := pvs } := by
  rw [preState_bf h, hl]

end pure

section gated
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **The receive hook at `Step`'s entry**, gated: the caller's gate at the receipt's event
(`recvGate`), the message as `Step` holds it. (`lean` merge, stage 2) At any fraction of the message
(`msgPtsC ml dq dqe cap ms`; until then `msgIn`, the whole struct): `Step` holds the message at a
content (`msgInC`, out_size C3) and reads it through half of it (`msgInC_halfD`/`_halfO`), which is
what it lends the hook; the hook only reads the message. -/
abbrev traceReceiveMessage.gatedTriple : Prop :=
  ∀ (c : CfgM) (r : Loc) (id : w64) (s : NState) (ml : Loc) (dq dqe : DFrac) (cap : Bool)
    (ms : MsgSt) (Q : IProp GF),
  (s.gh.tr ≠ none → mtypeOf ms.msg.Type' ≠ some .snap) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ ownRaftPhysCV c c.voters r id s ∗
      msgPtsC ml dq dqe cap ms ∗ HookGateOpt s.gh.tr r (recvGate id s c ms) Q }}
    (App (App (Val #(functions traceReceiveMessage [])) (Val #r)) (Val #ml))
  {{ RET #(); ownRaftPhysCV c c.voters r id s ∗ msgPtsC ml dq dqe cap ms ∗ Q }}

/-- `traceReceiveMessage.gatedTriple` from `traceReceiveMessage.spec` (as
`traceReceiveMessage.tracedSpec_of_spec`). -/
theorem traceReceiveMessage.gated (h : traceReceiveMessage.spec (GF := GF) (hG := hG)) :
    traceReceiveMessage.gatedTriple (GF := GF) (hG := hG) := by
  intro c r id s ml dq dqe cap ms Q Hns
  iintro %Φ ⟨#Hpkg, Hphys, Hm, Hg⟩ HΦ
  iapply (wp_ncfupd _ _ rfl)
  iunfold HookGateOpt at Hg
  unfold ncfupd
  iintro Hnc
  imod Hg $$ Hnc with ⟨Hnc, %tl, #Htl, %Hok, Hfire⟩
  imodintro
  iframe Hnc
  revert Hns Hok
  cases htr : s.gh.tr with
  | none =>
    intro _ Hok
    iapply h r ml tl none (recvGate id s c ms) Q iprop(emp) $$ [$Hpkg $Htl $Hfire]
    · isplitr
      · ipureintro; exact Hok
      iapply trOwn_none_intro
    inext
    iintro ⟨-, HQ⟩
    iapply HΦ
    iframe Hphys Hm HQ
  | some γd =>
    intro Hns Hok
    iapply h r ml tl (some γd) (recvGate id s c ms) Q
      iprop(ownRaftPhysCV c c.voters r id s ∗ msgPtsC ml dq dqe cap ms) $$ [$Hpkg $Htl Hphys Hm $Hfire]
    · isplitr
      · ipureintro; exact Hok
      iapply (trOwn_some γd _).2
      iexists c, id, s, iprop(ownRaftPhysCV c c.voters r id s ∗ msgPtsC ml dq dqe cap ms),
        ⟨dq, dqe, cap, ms⟩
      iframe Hphys Hm
      isplitr
      · iapply raftLend_sep
      isplitr
      · iapply msgLend_sep_some iprop(ownRaftPhysCV c c.voters r id s) ml
          ⟨dq, dqe, cap, ms⟩
      isplitr
      · ipureintro; exact ⟨Hns (by simp), rfl⟩
      iintro H; iexact H
    inext
    iintro ⟨Hown, HQ⟩
    iapply HΦ
    iframe HQ
    iapply (trOwn_some γd _).1
    iexact Hown

/-! ### What `Step` gives back -/

theorem stepOut_G0 (R : StepG GF) {o : List Msg} : R.G0 o ⊢ stepOut R o := by
  iintro H; unfold stepOut; ileft; iexact H

theorem stepOut_G1 (R : StepG GF) {o : List Msg} : R.G1 o ⊢ stepOut R o := by
  iintro H; unfold stepOut; iright; ileft; iexact H

theorem stepOut_GE (R : StepG GF) {o : List Msg} : R.GE o ⊢ stepOut R o := by
  iintro H; unfold stepOut; iright; iright; ileft; iexact H

theorem stepOut_Gp2 (R : StepG GF) {o : List Msg} : R.Gp2 o ⊢ stepOut R o := by
  iintro H; unfold stepOut; iright; iright; iright; ileft; iexact H

theorem stepOut_Gc (R : StepG GF) (b : Bool) (N : w64) {o : List Msg} : R.Gc b N o ⊢ stepOut R o := by
  iintro H; unfold stepOut; iright; iright; iright; iright; iexists b, N; iexact H

/-- A step function's result (`stepFollower`'s, `stepCandidate`'s: `G'` or `G`, tagged), at the outbox
`o` it ended with. -/
theorem stepOut_or (R : StepG GF) {o : List Msg} (φ ψ : Prop) :
    iprop((⌜φ⌝ ∗ R.GE o) ∨ (⌜ψ⌝ ∗ R.G1 o)) ⊢ stepOut R o := by
  iintro (⟨-, H⟩ | ⟨-, H⟩)
  · iapply stepOut_GE; iexact H
  · iapply stepOut_G1; iexact H

/-- `stepLeader`'s result. -/
theorem stepOut_leader (R : StepG GF) {o : List Msg} (φ1 φ2 φ4 : Prop) (φ3 : Bool → w64 → Prop) :
    iprop((⌜φ1⌝ ∗ R.GE o) ∨ (⌜φ2⌝ ∗ R.Gp2 o) ∨ (∃ (b : Bool) (N : w64), ⌜φ3 b N⌝ ∗ R.Gc b N o) ∨
      (⌜φ4⌝ ∗ R.G1 o)) ⊢ stepOut R o := by
  iintro (⟨-, H⟩ | ⟨-, H⟩ | ⟨%b, %N, -, H⟩ | ⟨-, H⟩)
  · iapply stepOut_GE; iexact H
  · iapply stepOut_Gp2; iexact H
  · iapply stepOut_Gc R b N; iexact H
  · iapply stepOut_G1; iexact H

/-- (2026-11-11, slice 24b) `stepCandidate`'s tagged result, guarded (`stepOutG`): `G1` only when no
gate ran, which off the tag `ψ` rules out a deciding vote response. -/
theorem stepOutG_or (c : CfgM) (m : MessageM) (s : NState) (R : StepG GF) {o : List Msg} (φ ψ : Prop)
    (hl : ¬ LeadRan m s) :
    iprop((⌜φ⌝ ∗ R.GE o) ∨ (⌜ψ⌝ ∗ R.G1 o)) ⊢ ⌜ψ → ¬ CandHooked c m s⌝ -∗ stepOutG c m s R o := by
  iintro (⟨-, H⟩ | ⟨%hψ, H⟩) %h
  · unfold stepOutG; iright; iright; ileft; iexact H
  · unfold stepOutG; iright; ileft; iframe H; ipureintro; exact ⟨h hψ, hl⟩

/-- (2026-11-11, slice 30c, plan Q30 (a)) `stepLeader`'s result, guarded (`stepOutG`): `G1` only off
`LeadRan` (`stepLeader.spec`'s guard on its `G` arm, `h4`), off a deciding vote response (`hc`). -/
theorem stepOutG_leader (c : CfgM) (m : MessageM) (s : NState) (R : StepG GF) {o : List Msg}
    (φ1 φ2 φ4 : Prop) (φ3 : Bool → w64 → Prop) (hc : ¬ CandHooked c m s) (h4 : φ4 → ¬ LeadRan m s) :
    iprop((⌜φ1⌝ ∗ R.GE o) ∨ (⌜φ2⌝ ∗ R.Gp2 o) ∨ (∃ (b : Bool) (N : w64), ⌜φ3 b N⌝ ∗ R.Gc b N o) ∨
      (⌜φ4⌝ ∗ R.G1 o)) ⊢ stepOutG c m s R o := by
  unfold stepOutG
  iintro (⟨-, H⟩ | ⟨-, H⟩ | ⟨%b, %N, -, H⟩ | ⟨%h, H⟩)
  · iright; iright; ileft; iexact H
  · iright; iright; iright; ileft; iexact H
  · iright; iright; iright; iright; iexists b, N; iexact H
  · iright; ileft; iframe H; ipureintro; exact ⟨hc, h4 h⟩

/-- `hup`'s result (its `G0` is `R.G1 s.outbox`, at the state unchanged). -/
theorem stepOut_hup (R : StepG GF) {s s' : NState} :
    iprop((⌜s' = s⌝ ∗ R.G1 s.outbox) ∨ R.GE s'.outbox) ⊢ stepOut R s'.outbox := by
  iintro (⟨%h, H⟩ | H)
  · subst h; iapply stepOut_G1; iexact H
  · iapply stepOut_GE; iexact H

/-- The preamble's gate when it steps down. -/
theorem preGate_bf (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM)
    (G0 G1 : List Msg → IProp GF) (lead : w64) (hb : PreBF m s) (hl : preLead m = lead) :
    ⊢ preGate c r id s m G0 G1 -∗ G0 s.outbox -∗
      HookGate s.gh.tr r (NodeEvOf (W64 2) id (becomeFollower s m.Term' lead) c) (G1 s.outbox) := by
  iintro H HG
  unfold preGate
  ihave H := H $$ %(Or.inr (Int.le_of_lt hb.1)) HG
  simp only [hb, ↓reduceIte]; rw [hl]
  iexact H

/-- ... and when it does not (a message not stale). -/
theorem preGate_nobf (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM)
    (G0 G1 : List Msg → IProp GF)
    (hc : m.Term' = W64 0 ∨ uint.Z s.term ≤ uint.Z m.Term') (hn : ¬ PreBF m s) :
    ⊢ preGate c r id s m G0 G1 -∗ G0 s.outbox -∗ |={⊤}=> G1 s.outbox := by
  iintro H HG
  unfold preGate
  ihave H := H $$ %hc HG
  simp only [hn, ↓reduceIte]
  iexact H

/-- The step function's gates at the state after the preamble: a follower's ... -/
theorem stepFnGates_follower {nc : Bool} (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM)
    (ents : List EntryM) (ctx : List w8) (R : StepG GF) (pvs : GMap w64 Progress) (s1 : NState)
    (hs : preState s m pvs = s1) (hr : s1.role = .follower) :
    stepFnGates c r id s m ents ctx R nc ⊢ followerGates c r id s1 m ents ctx R.G1 R.GE := by
  iintro H
  unfold stepFnGates
  ispecialize H $$ %pvs
  icases H with ⟨H, -⟩
  rw [hs]
  iapply H; ipureintro; exact hr

/-- ... a (pre-)candidate's ... -/
theorem stepFnGates_candidate {nc : Bool} (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM)
    (ents : List EntryM) (ctx : List w8) (R : StepG GF) (pvs : GMap w64 Progress) (s1 : NState)
    (hs : preState s m pvs = s1) (hr : s1.role = .candidate ∨ s1.role = .preCandidate) :
    stepFnGates c r id s m ents ctx R nc ⊢
      candidateGates c r id s1 m ents ctx R.G1 R.GE R.Gf R.Gb1 R.Gb2 R.Tw nc := by
  iintro H
  unfold stepFnGates
  ispecialize H $$ %pvs
  icases H with ⟨-, H, -⟩
  rw [hs]
  iapply H; ipureintro; exact hr

/-- ... a leader's. -/
theorem stepFnGates_leader {nc : Bool} (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM)
    (ents : List EntryM) (ctx : List w8) (R : StepG GF) (pvs : GMap w64 Progress) (s1 : NState)
    (hs : preState s m pvs = s1) (hr : s1.role = .leader) :
    stepFnGates c r id s m ents ctx R nc ⊢ leaderGates c r id s1 m ents (R.Tp ents) R.G1 R.GE R.Gp1 R.Gp2 R.Gc nc := by
  iintro H
  unfold stepFnGates
  ispecialize H $$ %pvs
  icases H with ⟨-, -, H⟩
  rw [hs]
  iapply H; ipureintro; exact hr

/-- (2026-11-11, slice 23a) **A leader's gates at another loan** (`"Hgprep"`'s `Tp`): what `Step` hands
`stepLeader` (whose `"Hgprep"` takes `appendEntry`'s receipt, `⧖ (k0 + |ents|)`), given the loan from it
on a proposal. -/
theorem leaderGates_tp {nc : Bool} (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM) (ents : List EntryM)
    (Tp Tp' : IProp GF) (G G' : List Msg → IProp GF) (Gp1 : IProp GF) (Gp2 : List Msg → IProp GF)
    (Gc : Bool → w64 → List Msg → IProp GF) :
    iprop((⌜m.Type' = MsgProp⌝ -∗ Tp' -∗ Tp) ∗ leaderGates c r id s m ents Tp G G' Gp1 Gp2 Gc nc) ⊢
      leaderGates c r id s m ents Tp' G G' Gp1 Gp2 Gc nc := by
  iintro ⟨HW, H⟩
  unfold leaderGates
  iNamed H
  iframe Hgbeat Hgriresp Hgrihb Hgtnow Hgxapp Hnosnap Hgcq Hgpack Hgpapp Hgsapp Hghresp Hgcommit
    Hgrlresp Hgrlhb Hgaapp Hgatnow
  iintro %h %cs #Hcc Ht HG
  iapply Hgprep $$ %h %cs Hcc [HW Ht] HG
  iapply HW $$ %h Ht

/-- (2026-11-11, slice 25b) **`stepCandidate`'s gates at another loan** for the win's `Replicate` gate
(`candidateGates`' `"Hgrep"`), given the conversion on the win. -/
theorem candidateGates_tw {nc : Bool} (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM) (ents : List EntryM)
    (cl : List w8) (G G' : List Msg → IProp GF) (Gf G1 G2 Tw Tw' : IProp GF) :
    iprop((⌜m.Type' = MsgVoteResp ∧ s.role = .candidate ∧
          JQuorum c (granted (recordVote s.votes m.From' (!m.Reject')))⌝ -∗ Tw' -∗ Tw) ∗
        candidateGates c r id s m ents cl G G' Gf G1 G2 Tw nc) ⊢
      candidateGates c r id s m ents cl G G' Gf G1 G2 Tw' nc := by
  iintro ⟨HW, H⟩
  unfold candidateGates
  iNamed H
  iframe Hgbf Hgapp Hghb Hgbl Hgack Hgcast Hnosnap Hgcamp Hgvote Hglost
  iintro %h Ht HG
  iapply Hgrep $$ %h [HW Ht] HG
  iapply HW $$ %h Ht

/-- ... off a win (the guard refuted), at `stepCandidate`'s receipt `⧖ (k0 + 1)`. -/
theorem candidateGates_tw_ne {nc : Bool} (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM) (ents : List EntryM)
    (cl : List w8) (G G' : List Msg → IProp GF) (Gf G1 G2 Tw : IProp GF) (k0 : Nat)
    (h : ¬ (m.Type' = MsgVoteResp ∧ s.role = .candidate ∧
          JQuorum c (granted (recordVote s.votes m.From' (!m.Reject'))))) :
    candidateGates c r id s m ents cl G G' Gf G1 G2 Tw nc ⊢
      candidateGates c r id s m ents cl G G' Gf G1 G2 iprop(⧖ (k0 + 1)) nc := by
  iintro H
  iapply candidateGates_tw c r id s m ents cl G G' Gf G1 G2 Tw
  iframe H
  iintro %h'; exact absurd h' h

/-- ... on a message that is no proposal, at `stepLeader`'s loan (the receipt `⧖ (k0 + |ents|)`). -/
theorem leaderGates_tp_rc {nc : Bool} (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM) (ents : List EntryM)
    (k0 : Nat) (Tp : IProp GF) (G G' : List Msg → IProp GF) (Gp1 : IProp GF) (Gp2 : List Msg → IProp GF)
    (Gc : Bool → w64 → List Msg → IProp GF) (h : m.Type' ≠ MsgProp) :
    leaderGates c r id s m ents Tp G G' Gp1 Gp2 Gc nc ⊢
      leaderGates c r id s m ents iprop(⧖ (k0 + ents.length)) G G' Gp1 Gp2 Gc nc := by
  iintro H
  iapply leaderGates_tp c r id s m ents Tp
  iframe H
  iintro %h'; exact absurd h' h

/-- ... on a message that is no proposal, at any loan. -/
theorem leaderGates_tp_ne {nc : Bool} (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM) (ents : List EntryM)
    (Tp Tp' : IProp GF) (G G' : List Msg → IProp GF) (Gp1 : IProp GF) (Gp2 : List Msg → IProp GF)
    (Gc : Bool → w64 → List Msg → IProp GF) (h : m.Type' ≠ MsgProp) :
    leaderGates c r id s m ents Tp G G' Gp1 Gp2 Gc nc ⊢ leaderGates c r id s m ents Tp' G G' Gp1 Gp2 Gc nc := by
  iintro H
  iapply leaderGates_tp c r id s m ents Tp Tp'
  iframe H
  iintro %h'; exact absurd h' h

/-- `hup`'s gates at the campaign `Step` starts. -/
theorem hupGates_type (c : CfgM) (r : Loc) (id : w64) (s : NState) (t : CampaignType) (G0 : IProp GF)
    (G : List Msg → IProp GF) (h : hupType s = t) : hupGates c r id s (hupType s) G0 G ⊢ hupGates c r id s t G0 G := by
  rw [h]

omit [GooseSemantics] [GooseInterp] [StorageModel GF] in
theorem hupType_pre {s : NState} (h : s.prevote = true) : hupType s = go!"CampaignPreElection" := by
  simp [hupType, h, campaignPreElection]

omit [GooseSemantics] [GooseInterp] [StorageModel GF] in
theorem hupType_el {s : NState} (h : s.prevote = false) : hupType s = go!"CampaignElection" := by
  simp [hupType, h, campaignElection]

/-- A pre-vote response is not traced. -/
theorem sendOutGate_preVoteResp (id : w64) (s : NState) (c : CfgM) (out : List Msg) :
    sendOutGate id s c MsgPreVoteResp out = none := by
  simp [sendOutGate, mtypeOf_MsgPreVoteResp, sendEvt]

/-- A vote request's answer through `Step`'s gate (`"Hgvresp"`), at the state `s1` after the
preamble, from `R.G1` at the outbox before it to `R.GE` with the answer queued: a `MsgVote`'s ... -/
theorem vrespGate_vote (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM) (R : StepG GF)
    (pvs : GMap w64 Progress) (s1 : NState) (hs : preState s m pvs = s1) (hty : m.Type' = MsgVote)
    (rej : Bool) (T : w64) (hT : T = if rej then s1.term else m.Term') :
    ⊢ (∀ (pvs : GMap w64 Progress) (rej : Bool),
        R.G1 s.outbox -∗ HookGateOpt s.gh.tr r
          (sendOutGate id (preState s m pvs) c (vrespTyOf m) [vrespMsgOf id (preState s m pvs) m rej])
          (R.GE (s.outbox ++ [vrespMsgOf id (preState s m pvs) m rej]))) -∗
      R.G1 s.outbox -∗ HookGateOpt s1.gh.tr r (sendOutGate id s1 c MsgVoteResp [Msg.plain .voteResp id m.From' T rej])
        (R.GE (sendMsgs s1 [Msg.plain .voteResp id m.From' T rej]).outbox) := by
  iintro H HG
  ihave H := H $$ %pvs %rej HG
  have hgh : s1.gh = s.gh := by rw [← hs, preState_gh]
  have hob : s1.outbox = s.outbox := by rw [← hs, preState_outbox]
  simp only [sendMsgs]
  rw [hob]
  rw [hs, hgh, hT]
  simp only [vrespTyOf, vrespMsgOf, hty, ↓reduceIte]
  iexact H

/-- ... a `MsgPreVote`'s (at no event; `rej` the answer's rejection, `T` its term). -/
theorem vrespGate_prevote (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM) (R : StepG GF)
    (pvs : GMap w64 Progress) (s1 : NState) (hs : preState s m pvs = s1) (hty : m.Type' = MsgPreVote)
    (out : List Msg) (rej : Bool) (T : w64) (hT : T = if rej then s1.term else m.Term') :
    ⊢ (∀ (pvs : GMap w64 Progress) (rej : Bool),
        R.G1 s.outbox -∗ HookGateOpt s.gh.tr r
          (sendOutGate id (preState s m pvs) c (vrespTyOf m) [vrespMsgOf id (preState s m pvs) m rej])
          (R.GE (s.outbox ++ [vrespMsgOf id (preState s m pvs) m rej]))) -∗
      R.G1 s.outbox -∗ HookGateOpt s1.gh.tr r (sendOutGate id s1 c MsgPreVoteResp out)
        (R.GE (sendMsgs s1 [Msg.plain .preVoteResp id m.From' T rej]).outbox) := by
  iintro H HG
  ihave H := H $$ %pvs %rej HG
  have hgh : s1.gh = s.gh := by rw [← hs, preState_gh]
  have hob : s1.outbox = s.outbox := by rw [← hs, preState_outbox]
  have hne : m.Type' ≠ MsgVote := by rw [hty]; exact of_decide_eq_true rfl
  simp only [sendMsgs]
  rw [hob]
  rw [hs, hgh, hT]
  simp only [vrespTyOf, vrespMsgOf, hne, ↓reduceIte, sendOutGate_preVoteResp]
  iexact H

/-- A stale pre-vote request's rejection through `Step`'s gate (`"Hglow"`, at no event). -/
theorem lowGate_prevote (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM) (R : StepG GF)
    (hty : m.Type' = MsgPreVote) (out : List Msg) :
    ⊢ (∀ (ty : w32) (mm : Msg),
        ⌜LowSend id s m ty mm⌝ -∗ R.G0 s.outbox -∗ HookGateOpt s.gh.tr r (sendOutGate id s c ty [mm])
          (R.GE (s.outbox ++ [mm]))) -∗
      R.G0 s.outbox -∗ HookGateOpt s.gh.tr r (sendOutGate id s c MsgPreVoteResp out)
        (R.GE (sendMsgs s [Msg.plain .preVoteResp id m.From' s.term true]).outbox) := by
  iintro H HG
  ihave H := H $$ %MsgPreVoteResp %(Msg.plain .preVoteResp id m.From' s.term true)
    %(.inr ⟨rfl, hty, rfl⟩) HG
  rw [sendOutGate_preVoteResp] at *
  rw [sendOutGate_preVoteResp]
  simp only [sendMsgs]
  iexact H

/-- An `if` of resources, at its condition. -/
theorem ite_pos_entails {p : Prop} [Decidable p] (h : p) (A B : IProp GF) :
    (if p then A else B) ⊢ A := by
  split
  · exact .rfl
  · contradiction

theorem ite_neg_entails {p : Prop} [Decidable p] (h : ¬ p) (A B : IProp GF) :
    (if p then A else B) ⊢ B := by
  split
  · contradiction
  · exact .rfl

/-! ### Raft's ghost state through the gates (`raft.Step`'s proof) -/

section ghostgate
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
  [go_etcd_io.raft.v3.Assumptions]

/-- The ghost state into the caller's first resource (the receive hook's gate's argument). -/
theorem gate_open (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState) (R : StepG GF) :
    ⊢ ownRaftGhost γ id (toPState s) md.isDyn -∗ ghostRest γ md c id s -∗ R.G -∗
      (ghostIn γ md c id s R).G := by
  iintro Hg Hr HG
  unfold ghostIn ownStepGhost
  dsimp only
  iframe

/-- ... and back, with the caller's `Gout` and the outbox's numbers, from the guarded result
(`stepOutG`, slice 24b). -/
theorem gate_close_g [go.Semantics] (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (m : MessageM)
    (ents : List EntryM) (ctx : List w8) (s : NState)
    (R : StepG GF) (Gout : NState → IProp GF) (s' : NState) (B : Int) (recv : List Msg)
    (h : s.gh.tr.isSome → StepCD c id B m s recv s')
    (he : StepEnd c id m ents ctx s s')
    -- (2026-11-11, slice 23a) a close of another type than `MsgProp`: the ghost state back at `s`
    -- ((slice 25b) nor a candidate's won vote)
    (hnp : ∀ s1, ¬ CloseMid id m ents s s1 s')
    -- (2026-11-11, slice 30c) a storage acknowledgement's end state (`AckEnd`)
    (ha : s.gh.tr.isSome ∨ AckScope c → AckEnd m s s') :
    ⊢ stepClose γ md c id m ents ctx s R Gout -∗
      stepOutG c m s (ghostIn γ md c id s R) s'.outbox -∗
      |={⊤}=> ownRaftGhost γ id (toPState s) md.isDyn ∗ ghostRest γ md c id s ∗ Gout s' ∗
        ⌜OutTrStep s s'⌝ := by
  iintro Hc Ho
  have hw : stepOutG c m s (ghostIn γ md c id s R) s'.outbox ⊢ stepOutG c m s R s'.outbox := .rfl
  ihave Ho := hw $$ Ho
  unfold stepClose
  imod Hc $$ %s' %B %recv %h %he %ha Ho with ⟨(⟨-, Hg⟩ | ⟨%s1, %Hmid, -⟩), HG, %Hot⟩
  · unfold ownStepGhost
    icases Hg with ⟨Hg, Hr⟩
    imodintro
    iframe Hg Hr HG
    ipureintro; exact Hot
  · exact absurd Hmid (hnp s1)

/-- ... from `stepOut`, off a candidate's vote response (2026-11-11, slice 24b: `stepOutG_of_ne`). -/
theorem gate_close [go.Semantics] (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (m : MessageM)
    (ents : List EntryM) (ctx : List w8) (s : NState)
    (R : StepG GF) (Gout : NState → IProp GF) (s' : NState) (B : Int) (recv : List Msg)
    (h : s.gh.tr.isSome → StepCD c id B m s recv s')
    (he : StepEnd c id m ents ctx s s')
    (hnp : m.Type' ≠ MsgProp) (hnv : m.Type' ≠ MsgVoteResp)
    -- (2026-11-11, slice 28c) nor a leader's accepted append response
    (hna : m.Type' ≠ MsgAppResp)
    -- (2026-11-11, slice 30c) a storage acknowledgement's end state (`AckEnd`)
    (ha : s.gh.tr.isSome ∨ AckScope c → AckEnd m s s') :
    ⊢ stepClose γ md c id m ents ctx s R Gout -∗
      stepOut (ghostIn γ md c id s R) s'.outbox -∗
      |={⊤}=> ownRaftGhost γ id (toPState s) md.isDyn ∗ ghostRest γ md c id s ∗ Gout s' ∗
        ⌜OutTrStep s s'⌝ := by
  iintro Hc Ho
  ihave Ho := stepOutG_of_ne c m s _ hnv hna $$ Ho
  iapply gate_close_g γ md c id m ents ctx s R Gout s' B recv h he (fun _ => CloseMid.not_of hnp hnv hna) ha $$ Hc Ho

/-- (2026-11-11, slice 23a) **The ghost state back at `s` or past it** (`CloseMid`), on a proposal. -/
theorem gate_close_mid [go.Semantics] (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (m : MessageM)
    (ents : List EntryM) (ctx : List w8) (s : NState)
    (R : StepG GF) (Gout : NState → IProp GF) (s' : NState) (B : Int) (recv : List Msg)
    (h : s.gh.tr.isSome → StepCD c id B m s recv s')
    (he : StepEnd c id m ents ctx s s')
    (ha : s.gh.tr.isSome ∨ AckScope c → AckEnd m s s') :
    ⊢ stepClose γ md c id m ents ctx s R Gout -∗
      stepOutG c m s (ghostIn γ md c id s R) s'.outbox -∗
      |={⊤}=> ((⌜CloseAt id m ents s s'⌝ ∗ ownStepGhost γ md c id s) ∨
          ∃ s1, ⌜CloseMid id m ents s s1 s'⌝ ∗ ownStepGhost γ md c id s1) ∗
        Gout s' ∗ ⌜OutTrStep s s'⌝ := by
  iintro Hc Ho
  have hw : stepOutG c m s (ghostIn γ md c id s R) s'.outbox ⊢ stepOutG c m s R s'.outbox := .rfl
  ihave Ho := hw $$ Ho
  unfold stepClose
  iapply Hc $$ %s' %B %recv %h %he %ha Ho

end ghostgate

/-! ### A transfer request's gates at the state with the forward recorded (`NGhost.xw`) -/

theorem preState_role_follower {s : NState} {m : MessageM} (h : s.role = .follower)
    (pvs : GMap w64 Progress) : (preState s m pvs).role = .follower := by
  unfold preState; split
  · rfl
  · exact h

set_option hygiene false in
/-- A transfer request is none of the other types the gates are premised on. -/
local macro "tl_ne" : tactic => `(tactic| (
  intro h
  rw [hty] at h
  revert h
  simp only [MsgTransferLeader, MsgVote, MsgPreVote, MsgHup, MsgApp, MsgHeartbeat, MsgTimeoutNow,
    MsgProp, MsgReadIndex]
  intro h
  exact absurd h (of_decide_eq_true rfl)))

/-- A follower's gates for a leader-transfer request, at the state with other `xw`/`xs` (only the
forward's gate is not refuted by the type, and it reads neither). -/
theorem followerGates_xw_xs (c : CfgM) (r : Loc) (id : w64) (t : NState) (m : MessageM)
    (ents : List EntryM) (cl : List w8) (G G' : List Msg → IProp GF) (X Y : GSet (w64 × w64)) (b : Bool) (Z : GSet w64)
    (hty : m.Type' = MsgTransferLeader) :
    followerGates c r id t m ents cl G G' ⊢
      followerGates c r id { t with gh := { t.gh with xw := X, xt := Y, xs := b, xsrc := Z } } m ents cl G G' := by
  iintro Hf
  unfold followerGates
  icases Hf with ⟨-, -, Hgfwd, -, -⟩
  isplitr
  · iintro %h; exfalso; revert h; tl_ne
  isplitr
  · iintro %h; exfalso; revert h; tl_ne
  isplitl [Hgfwd]
  · iexact Hgfwd
  isplitr
  · iintro %h; exfalso; revert h; tl_ne
  · imodintro; iintro %h; exfalso; revert h; tl_ne

/-- A leader's gates for a leader-transfer request, at the state with other `xw`/`xs` (the
transfer's two gates and `NoSnapG` read neither; the others are refuted by the type). -/
theorem leaderGates_xw_xs {nc : Bool} (c : CfgM) (r : Loc) (id : w64) (t : NState) (m : MessageM)
    (ents : List EntryM) (Tp : IProp GF) (G G' : List Msg → IProp GF) (Gp1 : IProp GF)
    (Gp2 : List Msg → IProp GF) (Gc : Bool → w64 → List Msg → IProp GF) (X Y : GSet (w64 × w64))
    (b : Bool) (Z : GSet w64) (hty : m.Type' = MsgTransferLeader) :
    leaderGates c r id t m ents Tp G G' Gp1 Gp2 Gc nc ⊢
      leaderGates c r id { t with gh := { t.gh with xw := X, xt := Y, xs := b, xsrc := Z } } m ents Tp G G' Gp1 Gp2 Gc nc := by
  have e1 : toPState ({ t with gh := { t.gh with xw := X, xt := Y, xs := b, xsrc := Z } } : NState) = toPState t := rfl
  have e2 : ∀ mm, sendOutGate id ({ ({ t with gh := { t.gh with xw := X, xt := Y, xs := b, xsrc := Z } } : NState) with
      lt := m.From' } : NState) c MsgApp [mm] = sendOutGate id { t with lt := m.From' } c MsgApp [mm] :=
    fun _ => rfl
  iintro Hl
  unfold leaderGates
  icases Hl with ⟨-, -, -, Hgtnow, Hgxapp, #Hnosnap, -, -, -, -, -, -, -, -, -, -, -⟩
  isplitr
  · imodintro; iintro %h; exfalso; revert h; tl_ne
  isplitr
  · iintro %h; exfalso; revert h; tl_ne
  isplitr
  · imodintro; iintro %h; exfalso; revert h; tl_ne
  isplitl [Hgtnow]
  · iexact Hgtnow
  isplitl [Hgxapp]
  · first | (simp only [e1, e2]; iexact Hgxapp) | iexact Hgxapp
  isplitr
  · iexact Hnosnap
  isplitr
  · iintro %h; exfalso; revert h; tl_ne
  isplitr
  · iintro %h; exfalso; revert h; tl_ne
  isplitr
  · iintro %h; exfalso; revert h; tl_ne
  isplitr
  · imodintro; iintro %h; exfalso; revert h; tl_ne
  isplitr
  · iintro %h; exfalso; rcases h with h | ⟨h, -⟩ <;> revert h <;> tl_ne
  isplitr
  · imodintro; iintro %h; exfalso; revert h; tl_ne
  isplitr
  · iintro %h; exfalso; rcases h with ⟨h, -⟩; revert h; tl_ne
  isplitr
  · imodintro; iintro %h; exfalso; rcases h with ⟨h, -⟩; revert h; tl_ne
  isplitr
  · imodintro; iintro %h; exfalso; rcases h with ⟨h, -⟩; revert h; tl_ne
  isplitr
  · imodintro; iintro %h; exfalso; rcases h with ⟨h, -⟩; revert h; tl_ne
  · imodintro; iintro %h; exfalso; rcases h with ⟨h, -⟩; revert h; tl_ne

/-- **`Step`'s gates for a leader-transfer request at a follower or a leader, at the state with the
forward recorded and the request recorded as stepped** (`raft.Step`'s transfer arm records the node's
leader in `NGhost.xw` and sets `NGhost.xs` before the step): the gates such a request runs read
neither; the others are refuted by the type or the role. (2026-11-24, #33 S4: `xs`, and at a leader;
the preamble may make a leader a follower, so each branch takes the role from its hypothesis.) -/
theorem stepGates_xw {nc : Bool} (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM) (ents : List EntryM)
    (sn : Option SnapshotM) (ctx : List w8) (rs : List Loc) (R : StepG GF) (X Y : GSet (w64 × w64))
    (b : Bool) (Z : GSet w64) (hty : m.Type' = MsgTransferLeader) (hrole : s.role = .follower ∨ s.role = .leader) :
    stepGates c r id s m ents sn ctx rs R nc ⊢
      stepGates c r id { s with gh := { s.gh with xw := X, xt := Y, xs := b, xsrc := Z } } m ents sn ctx rs R nc := by
  have e1 : recvGate id ({ s with gh := { s.gh with xw := X, xt := Y, xs := b, xsrc := Z } } : NState) c ⟨m, ents, sn, ctx, rs⟩ =
      recvGate id s c ⟨m, ents, sn, ctx, rs⟩ := rfl
  have e2 : preGate (GF := GF) c r id ({ s with gh := { s.gh with xw := X, xt := Y, xs := b, xsrc := Z } } : NState) m R.G0 R.G1 =
      preGate c r id s m R.G0 R.G1 := rfl
  have e3 : ∀ ty mm, LowSend id ({ s with gh := { s.gh with xw := X, xt := Y, xs := b, xsrc := Z } } : NState) m ty mm =
      LowSend id s m ty mm := fun _ _ => rfl
  have e4 : ∀ ty mm, sendOutGate id ({ s with gh := { s.gh with xw := X, xt := Y, xs := b, xsrc := Z } } : NState) c ty [mm] =
      sendOutGate id s c ty [mm] := fun _ _ => rfl
  iintro H
  unfold stepGates
  icases H with ⟨Hgrecv, Hgpre, Hglow, -, -, Hgstep, %Hgok⟩
  isplitl [Hgrecv]
  · rw [e1]; iexact Hgrecv
  isplitl [Hgpre]
  · rw [e2]; iexact Hgpre
  isplitl [Hglow]
  · simp only [e3, e4]; iexact Hglow
  isplitr
  · iintro %h; exfalso; rcases h with h | h <;> revert h <;> tl_ne
  isplitr
  · iintro %h; exfalso; revert h; tl_ne
  isplitl [Hgstep]
  rotate_left
  · ipureintro; exact Hgok
  unfold stepFnGates
  iintro %pvs
  ispecialize Hgstep $$ %pvs
  rw [preState_xw_xs s m pvs X Y b Z]
  have hrl : (preState s m pvs).role = .follower ∨ (preState s m pvs).role = .leader := by
    rcases preState_role_cases s m pvs with h | h
    · exact .inl h
    · rw [h]; exact hrole
  isplit
  · icases Hgstep with ⟨Hf, -⟩
    iintro %hf
    ihave Hf := Hf $$ %hf
    iapply followerGates_xw_xs c r id _ m ents ctx _ _ X Y b Z hty $$ Hf
  isplit
  · iintro %h; exfalso
    have h2 : (preState s m pvs).role = .candidate ∨ (preState s m pvs).role = .preCandidate := h
    rcases hrl with e | e <;> rw [e] at h2 <;> rcases h2 with h2 | h2 <;> cases h2
  · icases Hgstep with ⟨-, -, Hl⟩
    iintro %hl
    ihave Hl := Hl $$ %hl
    iapply leaderGates_xw_xs c r id _ m ents _ _ _ _ _ _ X Y b Z hty $$ Hl

/-! ### An append response's gates at the state with the transferee's acknowledgement recorded
(`NGhost.xt`; antithesis parity B1, option (b)) -/

/-- The preamble's result at a state whose ghost `xt` differs: the same, with that `xt`. -/
theorem preState_xt (s : NState) (m : MessageM) (pvs : GMap w64 Progress) (Y : GSet (w64 × w64)) :
    preState ({ s with gh := { s.gh with xt := Y } } : NState) m pvs =
      { preState s m pvs with gh := { (preState s m pvs).gh with xt := Y } } := by
  rw [preState_gh]
  by_cases h : PreBF m s
  · have h' : PreBF m ({ s with gh := { s.gh with xt := Y } } : NState) := h
    rw [preState_bf h, preState_bf h']
    rfl
  · have h' : ¬ PreBF m ({ s with gh := { s.gh with xt := Y } } : NState) := h
    rw [preState_nobf h, preState_nobf h']

/-- `maybeCommit`'s outcome at a state whose ghost `xt` differs: the same, with that `xt`. -/
theorem commitAt_xt (s : NState) (b : Bool) (N : w64) (Y : GSet (w64 × w64)) :
    commitAt ({ s with gh := { s.gh with xt := Y } } : NState) b N =
      { commitAt s b N with gh := { (commitAt s b N).gh with xt := Y } } := by
  cases b <;> rfl

/-- A leader's gates read no `xt` (`maybeCommit`'s outcome commuted, `commitAt_xt`). -/
theorem leaderGates_xt {nc : Bool} (c : CfgM) (r : Loc) (id : w64) (t : NState) (m : MessageM)
    (ents : List EntryM) (Tp : IProp GF) (G G' : List Msg → IProp GF) (Gp1 : IProp GF)
    (Gp2 : List Msg → IProp GF) (Gc : Bool → w64 → List Msg → IProp GF) (Y : GSet (w64 × w64)) :
    leaderGates c r id ({ t with gh := { t.gh with xt := Y } } : NState) m ents Tp G G' Gp1 Gp2 Gc nc =
      leaderGates c r id t m ents Tp G G' Gp1 Gp2 Gc nc := by
  unfold leaderGates
  simp only [commitAt_xt]
  rfl

/-- `leaderGates_xt` as an entailment, at any spelling `t'` of the state with the record. -/
theorem leaderGates_xt' {nc : Bool} (c : CfgM) (r : Loc) (id : w64) (t t' : NState) (m : MessageM)
    (ents : List EntryM) (Tp : IProp GF) (G G' : List Msg → IProp GF) (Gp1 : IProp GF)
    (Gp2 : List Msg → IProp GF) (Gc : Bool → w64 → List Msg → IProp GF) (Y : GSet (w64 × w64))
    (h : t' = ({ t with gh := { t.gh with xt := Y } } : NState)) :
    leaderGates c r id t m ents Tp G G' Gp1 Gp2 Gc nc ⊢ leaderGates c r id t' m ents Tp G G' Gp1 Gp2 Gc nc := by
  subst h
  rw [leaderGates_xt c r id t m ents Tp G G' Gp1 Gp2 Gc Y]

/-- **`Step`'s gates for an append response at the state with a timeout record** (`raft.Step`
records a transferee's acknowledgement in `NGhost.xt` before the step, at a leader of the response's
term): no leader gate reads `xt`; the vote and campaign gates are refuted by the type, the follower's
and the candidate's by the role (no step-down at the node's term). -/
theorem stepGates_xt {nc : Bool} (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM)
    (ents : List EntryM) (sn : Option SnapshotM) (ctx : List w8) (rs : List Loc) (R : StepG GF)
    (Y : GSet (w64 × w64)) (hty : m.Type' = MsgAppResp) (hl : s.role = .leader)
    (ht : m.Term' = s.term) :
    stepGates c r id s m ents sn ctx rs R nc ⊢
      stepGates c r id { s with gh := { s.gh with xt := Y } } m ents sn ctx rs R nc := by
  have e1 : recvGate id ({ s with gh := { s.gh with xt := Y } } : NState) c ⟨m, ents, sn, ctx, rs⟩ =
      recvGate id s c ⟨m, ents, sn, ctx, rs⟩ := rfl
  have e2 : preGate (GF := GF) c r id ({ s with gh := { s.gh with xt := Y } } : NState) m R.G0 R.G1 =
      preGate c r id s m R.G0 R.G1 := rfl
  have e3 : ∀ ty mm, LowSend id ({ s with gh := { s.gh with xt := Y } } : NState) m ty mm =
      LowSend id s m ty mm := fun _ _ => rfl
  have e4 : ∀ ty mm, sendOutGate id ({ s with gh := { s.gh with xt := Y } } : NState) c ty [mm] =
      sendOutGate id s c ty [mm] := fun _ _ => rfl
  have hnb : ¬ PreBF m s := PreBF.of_le (by rw [ht]; exact Int.le_refl _)
  iintro H
  unfold stepGates
  icases H with ⟨Hgrecv, Hgpre, Hglow, -, -, Hgstep, %Hgok⟩
  isplitl [Hgrecv]
  · rw [e1]; iexact Hgrecv
  isplitl [Hgpre]
  · rw [e2]; iexact Hgpre
  isplitl [Hglow]
  · simp only [e3, e4]; iexact Hglow
  isplitr
  · iintro %h; exfalso
    rcases h with h | h <;> rw [hty] at h <;> revert h <;>
      simp only [MsgAppResp, MsgVote, MsgPreVote] <;> intro h <;> exact absurd h (of_decide_eq_true rfl)
  isplitr
  · iintro %h; exfalso; rw [hty] at h; revert h
    simp only [MsgAppResp, MsgHup]; intro h; exact absurd h (of_decide_eq_true rfl)
  isplitl [Hgstep]
  rotate_left
  · ipureintro; exact Hgok
  unfold stepFnGates
  iintro %pvs
  ispecialize Hgstep $$ %pvs
  rw [preState_xt s m pvs Y, preState_nobf hnb]
  isplit
  · iintro %h; exfalso
    have h2 : s.role = .follower := h
    rw [hl] at h2; cases h2
  isplit
  · iintro %h; exfalso
    have h2 : s.role = .candidate ∨ s.role = .preCandidate := h
    rw [hl] at h2; rcases h2 with h2 | h2 <;> cases h2
  · icases Hgstep with ⟨-, -, Hl⟩
    iintro %_
    ihave Hl := Hl $$ %hl
    iapply leaderGates_xt' c r id s _ m ents _ _ _ _ _ _ Y rfl $$ Hl

/-! ### An append response's gates at the state with its sender's acknowledgement recorded
(`NGhost.ak`; 2026-11-30, #66 tier 2, T2 stage 2) -/

/-- The preamble's result at a state whose ghost `ak` differs: the same, with that `ak`. -/
theorem preState_ak (s : NState) (m : MessageM) (pvs : GMap w64 Progress) (A : GSet (w64 × w64)) :
    preState ({ s with gh := { s.gh with ak := A } } : NState) m pvs =
      { preState s m pvs with gh := { (preState s m pvs).gh with ak := A } } := by
  rw [preState_gh]
  by_cases h : PreBF m s
  · have h' : PreBF m ({ s with gh := { s.gh with ak := A } } : NState) := h
    rw [preState_bf h, preState_bf h']
    rfl
  · have h' : ¬ PreBF m ({ s with gh := { s.gh with ak := A } } : NState) := h
    rw [preState_nobf h, preState_nobf h']

/-- `maybeCommit`'s outcome at a state whose ghost `ak` differs: the same, with that `ak`. -/
theorem commitAt_ak (s : NState) (b : Bool) (N : w64) (A : GSet (w64 × w64)) :
    commitAt ({ s with gh := { s.gh with ak := A } } : NState) b N =
      { commitAt s b N with gh := { (commitAt s b N).gh with ak := A } } := by
  cases b <;> rfl

/-- A leader's gates read no `ak` (`maybeCommit`'s outcome commuted, `commitAt_ak`). -/
theorem leaderGates_ak {nc : Bool} (c : CfgM) (r : Loc) (id : w64) (t : NState) (m : MessageM)
    (ents : List EntryM) (Tp : IProp GF) (G G' : List Msg → IProp GF) (Gp1 : IProp GF)
    (Gp2 : List Msg → IProp GF) (Gc : Bool → w64 → List Msg → IProp GF) (A : GSet (w64 × w64)) :
    leaderGates c r id ({ t with gh := { t.gh with ak := A } } : NState) m ents Tp G G' Gp1 Gp2 Gc nc =
      leaderGates c r id t m ents Tp G G' Gp1 Gp2 Gc nc := by
  unfold leaderGates
  simp only [commitAt_ak]
  rfl

/-- `leaderGates_ak` as an entailment, at any spelling `t'` of the state with the record. -/
theorem leaderGates_ak' {nc : Bool} (c : CfgM) (r : Loc) (id : w64) (t t' : NState) (m : MessageM)
    (ents : List EntryM) (Tp : IProp GF) (G G' : List Msg → IProp GF) (Gp1 : IProp GF)
    (Gp2 : List Msg → IProp GF) (Gc : Bool → w64 → List Msg → IProp GF) (A : GSet (w64 × w64))
    (h : t' = ({ t with gh := { t.gh with ak := A } } : NState)) :
    leaderGates c r id t m ents Tp G G' Gp1 Gp2 Gc nc ⊢ leaderGates c r id t' m ents Tp G G' Gp1 Gp2 Gc nc := by
  subst h
  rw [leaderGates_ak c r id t m ents Tp G G' Gp1 Gp2 Gc A]

/-- **`Step`'s gates for an append response at the state with a append-response record** (`raft.Step`
records a sender's acknowledgement in `NGhost.ak` before the step, at a leader of the response's
term): no leader gate reads `ak`; the vote and campaign gates are refuted by the type, the follower's
and the candidate's by the role (no step-down at the node's term). -/
theorem stepGates_ak {nc : Bool} (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM)
    (ents : List EntryM) (sn : Option SnapshotM) (ctx : List w8) (rs : List Loc) (R : StepG GF)
    (A : GSet (w64 × w64)) (hty : m.Type' = MsgAppResp) (hl : s.role = .leader)
    (ht : m.Term' = s.term) :
    stepGates c r id s m ents sn ctx rs R nc ⊢
      stepGates c r id { s with gh := { s.gh with ak := A } } m ents sn ctx rs R nc := by
  have e1 : recvGate id ({ s with gh := { s.gh with ak := A } } : NState) c ⟨m, ents, sn, ctx, rs⟩ =
      recvGate id s c ⟨m, ents, sn, ctx, rs⟩ := rfl
  have e2 : preGate (GF := GF) c r id ({ s with gh := { s.gh with ak := A } } : NState) m R.G0 R.G1 =
      preGate c r id s m R.G0 R.G1 := rfl
  have e3 : ∀ ty mm, LowSend id ({ s with gh := { s.gh with ak := A } } : NState) m ty mm =
      LowSend id s m ty mm := fun _ _ => rfl
  have e4 : ∀ ty mm, sendOutGate id ({ s with gh := { s.gh with ak := A } } : NState) c ty [mm] =
      sendOutGate id s c ty [mm] := fun _ _ => rfl
  have hnb : ¬ PreBF m s := PreBF.of_le (by rw [ht]; exact Int.le_refl _)
  iintro H
  unfold stepGates
  icases H with ⟨Hgrecv, Hgpre, Hglow, -, -, Hgstep, %Hgok⟩
  isplitl [Hgrecv]
  · rw [e1]; iexact Hgrecv
  isplitl [Hgpre]
  · rw [e2]; iexact Hgpre
  isplitl [Hglow]
  · simp only [e3, e4]; iexact Hglow
  isplitr
  · iintro %h; exfalso
    rcases h with h | h <;> rw [hty] at h <;> revert h <;>
      simp only [MsgAppResp, MsgVote, MsgPreVote] <;> intro h <;> exact absurd h (of_decide_eq_true rfl)
  isplitr
  · iintro %h; exfalso; rw [hty] at h; revert h
    simp only [MsgAppResp, MsgHup]; intro h; exact absurd h (of_decide_eq_true rfl)
  isplitl [Hgstep]
  rotate_left
  · ipureintro; exact Hgok
  unfold stepFnGates
  iintro %pvs
  ispecialize Hgstep $$ %pvs
  rw [preState_ak s m pvs A, preState_nobf hnb]
  isplit
  · iintro %h; exfalso
    have h2 : s.role = .follower := h
    rw [hl] at h2; cases h2
  isplit
  · iintro %h; exfalso
    have h2 : s.role = .candidate ∨ s.role = .preCandidate := h
    rw [hl] at h2; rcases h2 with h2 | h2 <;> cases h2
  · icases Hgstep with ⟨-, -, Hl⟩
    iintro %_
    ihave Hl := Hl $$ %hl
    iapply leaderGates_ak' c r id s _ m ents _ _ _ _ _ _ A rfl $$ Hl

/-! ### The gates of an untraced node -/

/-- `stepOut` at one resource (constant families). -/
theorem stepOut_const (G X : IProp GF) (o : List Msg) (Tp : List EntryM → IProp GF := fun _ => iprop(emp)) :
    stepOut ⟨G, fun _ => X, fun _ => X, fun _ => X, X, X, X, X, fun _ => X, fun _ _ _ => X, Tp, iprop(emp)⟩ o ⊢ X := by
  unfold stepOut
  dsimp only
  iintro (H | H | H | H | ⟨%b, %N, H⟩) <;> iexact H

theorem hupGates_none (c : CfgM) (r : Loc) (id : w64) (s : NState) (t : CampaignType)
    (tl : GoInterface) (X : IProp GF) (htr : s.gh.tr = none) (Htlok : TraceLoggerOk tl) :
    (r.[raft, go!"traceLogger"] ↦□ tl : IProp GF) ⊢ hupGates c r id s t X (fun _ => X) := by
  iintro #Htl
  unfold hupGates
  dsimp only
  rw [htr]
  isplitl
  · iintro %_ HX
    split
    · imodintro; iexact HX
    · iapply hookGate_none r _ tl X Htlok
      iframe Htl HX
  · imodintro
    iintro %pvs %y %o %_ HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX

theorem followerGates_none (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM)
    (ents : List EntryM) (cl : List w8) (tl : GoInterface) (X : IProp GF) (htr : s.gh.tr = none)
    (Htlok : TraceLoggerOk tl) :
    (r.[raft, go!"traceLogger"] ↦□ tl : IProp GF) ⊢
      followerGates c r id s m ents cl (fun _ => X) (fun _ => X) := by
  iintro #Htl
  unfold followerGates
  dsimp only
  rw [htr]
  isplitr
  · iintro %_ %s1 %mm %_ HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · iintro %_ HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · iintro %_ %out %_ HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · iintro %_ HX
    iapply hookGate_none r _ tl X Htlok
    iframe Htl HX
  · imodintro
    iintro %_ %pvs %y %o %_ HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX

theorem candidateGates_none (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM)
    (ents : List EntryM) (cl : List w8) (tl : GoInterface) (X : IProp GF) (Tw : IProp GF)
    (htr : s.gh.tr = none) (Htlok : TraceLoggerOk tl) :
    (r.[raft, go!"traceLogger"] ↦□ tl : IProp GF) ⊢
      candidateGates c r id s m ents cl (fun _ => X) (fun _ => X) X X X Tw := by
  iintro #Htl
  unfold candidateGates
  dsimp only
  rw [htr]
  isplitr
  · iintro %_ HX
    iapply hookGate_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · iintro %_ %pvs %s1 %mm %_ HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · iintro %_ %pvs HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · iintro %_ HX
    iapply hookGate_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · iintro %_ - HX
    iapply hookGateN_none r _ 1 tl X Htlok
    iframe Htl HX
  isplitr
  · iintro HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · imodintro
    iintro %_ %pvs %to %mm %o %_ %_ HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · iapply trNoSnap_none
  isplitr
  · iintro %_ HX
    iapply hookGate_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · imodintro
    iintro %_ %pvs %y %o %_ HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  · iintro %_ HX
    iapply hookGate_none r _ tl X Htlok
    iframe Htl HX

theorem leaderGates_none (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM)
    (ents : List EntryM) (tl : GoInterface) (X : IProp GF) (htr : s.gh.tr = none)
    (Htlok : TraceLoggerOk tl) (Tp : IProp GF) :
    (r.[raft, go!"traceLogger"] ↦□ tl : IProp GF) ⊢
      leaderGates c r id s m ents Tp (fun _ => X) (fun _ => X) X (fun _ => X) (fun _ _ _ => X) := by
  iintro #Htl
  unfold leaderGates
  dsimp only
  rw [htr]
  isplitr
  · imodintro
    iintro %_ %to %cm %o %_ %_ HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · iintro %_ %_ %mm %o %_ HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · imodintro
    iintro %_ %_ %to %cm %o %_ %_ HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · iintro %_ %o HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · iintro %_ %mm %o %_ HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · iapply trNoSnap_none
  isplitr
  · iintro %_ HX
    iapply hookGate_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · iintro %_ %cs _ _ HX
    iapply hookGateN_none r _ _ tl X Htlok
    iframe Htl HX
  isplitr
  · iintro %_ %cs _ HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · imodintro
    iintro %_ %cs %to %mm %o _ %_ %_ HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · iintro %_ %mm %o %_ HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · imodintro
    iintro %_ %mm %o %_ HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · iintro %_ %_ %pvs %b %N %_ %_ - HX
    iapply hookGate_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · imodintro
    iintro %_ %N %mm %o %_ %_ HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · imodintro
    iintro %_ %_ %N %k %to %cm %o %_ %_ %_ HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · imodintro
    iintro %_ %b %N %to %mm %o %_ %_ HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  · imodintro
    iintro %_ %b %N %o HX
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX

/-- **`Step`'s gates at an untraced node**: every resource after the receive hook one `X`, which the
caller's first one `G` gives. -/
theorem stepGates_none (c : CfgM) (r : Loc) (id : w64) (s : NState) (m : MessageM)
    (ents : List EntryM) (sn : Option SnapshotM) (ctx : List w8) (rs : List Loc)
    (tl : GoInterface) (G X : IProp GF) (hGX : G ⊢ X) (htr : s.gh.tr = none)
    (Htlok : TraceLoggerOk tl) (Tp : List EntryM → IProp GF := fun _ => iprop(emp))
    (Tw : IProp GF := iprop(emp)) :
    (r.[raft, go!"traceLogger"] ↦□ tl : IProp GF) ⊢
      stepGates c r id s m ents sn ctx rs
        ⟨G, fun _ => X, fun _ => X, fun _ => X, X, X, X, X, fun _ => X, fun _ _ _ => X, Tp, Tw⟩ := by
  iintro #Htl
  have hgh : ∀ pvs, (preState s m pvs).gh.tr = none := fun pvs => by rw [preState_gh]; exact htr
  unfold stepGates
  dsimp only
  isplitr
  · iintro HG
    ihave HX := hGX $$ HG
    rw [htr]
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · unfold preGate
    iintro %_ HX
    split
    · rw [htr]
      iapply hookGate_none r _ tl X Htlok
      iframe Htl HX
    · imodintro; iexact HX
  isplitr
  · iintro %_ %ty %mm %_ HX
    rw [htr]
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · iintro %_ %pvs %rej HX
    rw [htr]
    iapply hookGateOpt_none r _ tl X Htlok
    iframe Htl HX
  isplitr
  · iintro %_
    iapply hupGates_none c r id s (hupType s) tl X htr Htlok
    iexact Htl
  isplitr
  rotate_left
  · ipureintro
    exact ⟨PermInv.const _, IdxFree.const _ _, IdxFree.const _ _, IdxFree.const _ _,
      fun _ _ => IdxFree.const _ _⟩
  unfold stepFnGates
  iintro %pvs
  isplit
  · iintro %_
    iapply followerGates_none c r id (preState s m pvs) m ents ctx tl X (hgh pvs) Htlok
    iexact Htl
  isplit
  · iintro %_
    iapply candidateGates_none c r id (preState s m pvs) m ents ctx tl X _ (hgh pvs) Htlok
    iexact Htl
  · iintro %_
    iapply leaderGates_none c r id (preState s m pvs) m ents tl X (hgh pvs) Htlok _
    iexact Htl

end gated

end EtcdGrove
end Perennial
