-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/raft__Step/MsgAppResp.lean` (etc/copy-part.py; rerun it, do not edit).
/- Port of election_proof/proof_raft__Step_helpers/proof_raft__Step_MsgAppResp.v.

`Step`'s `MsgAppResp` branch. The three term cases are `raft.Step.wp_proofRespGt`,
`raft.Step.wp_proofRespLt` (shared with `MsgHeartbeatResp`) and `raft.Step.wp_proofMsgAppRespEq`, each in
its own file so they check in parallel; this lemma only picks one. Proof structure, not
specification: no `Module Type`, no `Parameter`; only `Proof/raft__Step.lean` may import
this module.

Lean notes:
* The branch lemma takes the callee specs (Rocq's functor argument
  `P : STEP_POSTULATES`) as its first argument `_P : raft.Step.Postulates`, and Rocq's
  section variable `c` as its second.
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.raft__Step.Resp_gt
public import KvRaft.Proof.go_etcd_io.raft.v3.raft__Step.Resp_lt
public import KvRaft.Proof.go_etcd_io.raft.v3.raft__Step.MsgAppResp_eq

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section branches
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

namespace StepProof

set_option maxHeartbeats 1000000 in
/-- `MsgAppResp`: dropped if stale, a step-down if from a higher term, otherwise
`r.step(m)` -- at a leader, the replication path. `Reject → From ≠ id` is
`stepLeader`'s: a rejecting response from the node itself would make `sendAppend`
address itself. -/
theorem wp_Step_MsgAppResp {nc : Bool} (_P : raft.Step.Postulates (GF := GF) (hG := hG))
    (_Q : raft.Step.ReplPbPostulates (GF := GF) (hG := hG))
    (c : CfgM) (r : Loc) (id : w64) (s : NState) (ml : Loc) (m : MessageM)
    (sn : Option SnapshotM) (ctx : List w8) (rs : List Loc)
    (ents : List EntryM) (R : StepG GF)
    (Hlrd : s.role = .leader → RdOk c.voters s.rd ∧ s.term ≠ W64 0)
    (Hack : s.role = .leader → m.Term' = s.term →
      (m.Reject' = false → uint.Z m.Index' ≤ uint.Z (logLast s.logst)) ∧
      -- (2026-10-19, D21 M3) a rejection in the no-snapshot mode (`stepLeader.spec`'s premise)
      (m.Reject' = true → s.gh.ns = true →
        2 ≤ uint.Z m.Index' ∧ 1 ≤ uint.Z m.RejectHint' ∧ uint.Z m.RejectHint' ≤ uint.Z m.Index' ∧
        (∀ t0, plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) (W64 1) = some t0 →
          uint.Z t0 ≤ 1)))
    -- (2026-11-12, trace-check implementation step 3) no transferee at a traced node
    -- (`raft.Step.spec`'s premise, `stepLeader.spec`'s)
    (Hltr : m.Type' = MsgAppResp → s.gh.tr ≠ none → s.lt = W64 0)
    -- (antithesis parity B1, option (b)) a transferee acknowledging the last index recorded in
    -- `NGhost.xt` (`raft.Step` records it before the step; `stepLeader`'s premise)
    (Hxta : s.role = .leader → m.Term' = s.term → m.Reject' = false → m.From' = s.lt →
      m.Index' = logLast s.logst → (s.gh.xt !! (m.From', s.term)).isSome)
    -- (2026-11-30, #66 tier 2, T2 stage 2) a rejection or a non-zero acceptance recorded in
    -- `NGhost.ak` (`raft.Step` records it before the step; `stepLeader`'s premise)
    (Hak : s.role = .leader → m.Term' = s.term → m.From' ≠ id → (m.Reject' = true ∨ m.Index' ≠ W64 0) →
      (s.gh.ak !! (m.From', s.term)).isSome)
    -- (2026-12-13, W02 `hBF` stage 3) the sender recorded (`raft.Step.spec`'s `PeRec`; `stepLeader`'s premise)
    (Hpe : PeRec id m s) :
    m.Type' = MsgAppResp →
    m.To' = id →
    m.Term' ≠ W64 0 →
    m.From' ≠ W64 0 →
    (m.Reject' = true → m.From' ≠ id) →
    NStateWf s →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
        "Hphys" ∷ ownRaftPhysCV c c.voters r id s ∗
        "Hm" ∷ msgIn ml DFrac.discard ⟨m, ents, sn, ctx, rs⟩ ∗
        -- (2026-11-10, Q8 stage 1 slice 11) the caller's resource and `Step`'s gates
        "HG" ∷ R.G ∗ "Hgates" ∷ stepGates c r id s m ents sn ctx rs R nc }}
      (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
    {{ (err : GoInterface) (s' : NState), RET #err;
        "Hphys" ∷ ownRaftPhysCV c c.voters r id s' ∗
        -- (Q8 stage 1 slice 13) the end state on the path (`StepEndG`, `LemmasStepGates.lean`)
        "%Hend" ∷ ⌜StepEndG c id m ents ctx s s'⌝ ∗
        "%Hwf'" ∷ ⌜NStateWf s'⌝ ∗
        "%Hrefines" ∷ ⌜∃ recv, (∀ m' ∈ recv, m' = absMsg .appResp m ents) ∧
            StepCD c id B m s recv s'⌝ ∗
        "%Herr" ∷ ⌜err = interface.nil⌝ ∗
        "%Hresp" ∷ ⌜RespStep m s s'⌝ ∗
        "%Hframe" ∷ ⌜NetFrame s s'⌝ ∗
        "%Hterm" ∷ ⌜TermStep m s s'⌝ ∗
        -- (2026-11-11, slice 30c, plan Q30 (a)) guarded: on an accepted response of a leader's term
        -- that reaches `maybeCommit` the step ends past its gate
        "HG" ∷ stepOutG c m s R s'.outbox }} := by
  intro Hty Hto Hterm Hfnz Hrej Hwf
  wp_start_folded as ⟨Hphys, Hm, HG, Hgates⟩
  by_cases Hgt : uint.Z s.term < uint.Z m.Term'
  · wp_apply (raft.Step.wp_proofRespGt _P _Q c r id s ml m sn ctx rs ents R .appResp (.inl ⟨Hty, rfl⟩) Hto Hterm Hgt Hwf)
      $$ [$Hpkg $Hphys $Hm $HG $Hgates] as %err %s' ⟨Hphys, %Hend, %Hwf', %Href, %Herr, %Hfr, %Htm, HG⟩
    try phys_out
    ihave HG := stepOutG_of_not c m s R (CandHooked.of_ne (by rw [Hty]; w32_ne))
      (fun h => absurd h.2.2.1 (fun he => by rw [he] at Hgt; omega)) $$ HG
    iapply HΦ $$ %err %s'
    iframe Hphys HG
    ipureintro
    exact ⟨Hend, Hwf', Href, Herr, RespStep.of_fresh (by rw [Hty]; w32_ne) (Int.le_of_lt Hgt), Hfr,
      Htm⟩
  · by_cases Hlt : uint.Z m.Term' < uint.Z s.term
    · wp_apply (raft.Step.wp_proofRespLt _P _Q c r id s ml m sn ctx rs ents R .appResp (.inl Hty) Hterm Hlt Hwf)
        $$ [$Hpkg $Hphys $Hm $HG $Hgates] as %err %s' ⟨Hphys, %Hend, %Hwf', %Href, %Herr, %Hresp, %Hfr, %Htm, HG⟩
      try phys_out
      ihave HG := stepOutG_of_not c m s R (CandHooked.of_ne (by rw [Hty]; w32_ne))
        (fun h => absurd h.2.2.1 (fun he => by rw [he] at Hlt; omega)) $$ HG
      iapply HΦ $$ %err %s'
      iframe Hphys HG
      ipureintro
      exact ⟨Hend, Hwf', Href, Herr, Hresp, Hfr, Htm⟩
    · have Hteq : m.Term' = s.term := by word
      wp_apply (raft.Step.wp_proofMsgAppRespEq _P _Q c r id s ml m sn ctx rs ents R Hlrd Hack Hltr Hxta Hak Hpe Hty Hto Hterm Hteq Hfnz Hrej
        Hwf)
        $$ [$Hpkg $Hphys $Hm $HG $Hgates] as %err %s' ⟨Hphys, %Hend, %Hwf', %Href, %Herr, %Hfr, %Htm, HG⟩
      try phys_out
      iapply HΦ $$ %err %s'
      iframe Hphys HG
      ipureintro
      exact ⟨Hend, Hwf', Href, Herr, RespStep.of_fresh (by rw [Hty]; w32_ne)
        (Int.le_of_eq (congrArg (fun x : w64 => uint.Z x) Hteq.symm)), Hfr, Htm⟩

end StepProof

end branches

end EtcdGrove
end Perennial
