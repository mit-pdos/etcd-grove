-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/raft__Step/MsgHeartbeatResp.lean` (etc/copy-part.py; rerun it, do not edit).
/- Port of election_proof/proof_raft__Step_helpers/proof_raft__Step_MsgHeartbeatResp.v.

`Step`'s `MsgHeartbeatResp` branch. The three term cases are `raft.Step.wp_proofRespGt`,
`raft.Step.wp_proofRespLt` (shared with `MsgAppResp`) and `raft.Step.wp_proofMsgHeartbeatRespEq`, each in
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
public import KvRaft.Proof.go_etcd_io.raft.v3.raft__Step.MsgHeartbeatResp_eq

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
/-- `MsgHeartbeatResp`: dropped if stale, a step-down if from a higher term, otherwise
`r.step(m)` -- at a leader, possibly a `sendAppend`. The empty `Context` (no read-index
requests in scope) keeps `stepLeader` out of the read-only code; `From ≠ id` rules out
`send`'s self-addressed `Panicf`. -/
theorem wp_Step_MsgHeartbeatResp {nc : Bool} (_P : raft.Step.Postulates (GF := GF) (hG := hG))
    (_Q : raft.Step.ReplPbPostulates (GF := GF) (hG := hG))
    (c : CfgM) (r : Loc) (id : w64) (s : NState) (ml : Loc) (m : MessageM)
    (sn : Option SnapshotM) (ctx : List w8) (rs : List Loc)
    (ents : List EntryM) (R : StepG GF)
    (Hlrd : s.role = .leader → m.Term' = s.term →
      (RdOk c.voters s.rd ∧ s.term ≠ W64 0) ∧ (ctx = [] ∨ 8 ≤ ctx.length) ∧
      (ctx ≠ [] → uint.Z (leToU64 (ctx.take 8))
                    ≤ uint.Z s.rd.ro.confirmed + (s.rd.ro.pending.length : Int)) ∧
      -- (2026-10-25, T-M M2c) the configuration has a voter (`ghostRest_voters_ne`)
      c.voters ≠ ∅)
    -- (2026-12-13, W02 `hBF` stage 3) the sender recorded (`PeRec`; `stepLeader`'s premise)
    (Hpe : PeRec id m s) :
    m.Type' = MsgHeartbeatResp →
    m.To' = id →
    m.Term' ≠ W64 0 →
    m.From' ≠ W64 0 →
    m.From' ≠ id →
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
        "%Hrefines" ∷ ⌜∃ cx recv, (cx = [] ∨ cx = ctx) ∧
            (∀ m' ∈ recv, m' = absMsg .heartbeatResp m ents cx) ∧
            StepCD c id B m s recv s'⌝ ∗
        "%Herr" ∷ ⌜err = interface.nil⌝ ∗
        "%Hframe" ∷ ⌜NetFrame s s'⌝ ∗
        "%Hterm" ∷ ⌜TermStep m s s'⌝ ∗
        "HG" ∷ stepOut R s'.outbox }} := by
  intro Hty Hto Hterm Hfnz Hfid Hwf
  wp_start_folded as ⟨Hphys, Hm, HG, Hgates⟩
  by_cases Hgt : uint.Z s.term < uint.Z m.Term'
  · wp_apply (raft.Step.wp_proofRespGt _P _Q c r id s ml m sn ctx rs ents R .heartbeatResp (.inr ⟨Hty, rfl⟩) Hto Hterm
        Hgt Hwf) $$ [$Hpkg $Hphys $Hm $HG $Hgates] as %err %s' ⟨Hphys, %Hend, %Hwf', %Href, %Herr, %Hfr, %Htm, HG⟩
    try phys_out
    iapply HΦ $$ %err %s'
    iframe Hphys HG
    ipureintro
    obtain ⟨recv, Hrecv, Hstep⟩ := Href
    exact ⟨Hend, Hwf', ⟨[], recv, .inl rfl, Hrecv, Hstep⟩, Herr, Hfr, Htm⟩
  · by_cases Hlt : uint.Z m.Term' < uint.Z s.term
    · wp_apply (raft.Step.wp_proofRespLt _P _Q c r id s ml m sn ctx rs ents R .heartbeatResp (.inr Hty) Hterm Hlt Hwf)
        $$ [$Hpkg $Hphys $Hm $HG $Hgates] as %err %s' ⟨Hphys, %Hend, %Hwf', %Href, %Herr, -, %Hfr, %Htm, HG⟩
      try phys_out
      iapply HΦ $$ %err %s'
      iframe Hphys HG
      ipureintro
      obtain ⟨recv, Hrecv, Hstep⟩ := Href
      exact ⟨Hend, Hwf', ⟨[], recv, .inl rfl, Hrecv, Hstep⟩, Herr, Hfr, Htm⟩
    · have Hteq : m.Term' = s.term := by word
      wp_apply (raft.Step.wp_proofMsgHeartbeatRespEq _P _Q c r id s ml m sn ctx rs ents R Hlrd Hpe Hty Hto Hterm Hteq Hfnz
        Hfid Hwf) $$ [$Hpkg $Hphys $Hm $HG $Hgates] as %err %s' ⟨Hphys, %Hend, %Hwf', %Href, %Herr, %Hfr, %Htm, HG⟩
      try phys_out
      iapply HΦ $$ %err %s'
      iframe Hphys HG
      ipureintro
      obtain ⟨recv, Hrecv, Hstep⟩ := Href
      exact ⟨Hend, Hwf', ⟨ctx, recv, .inr rfl, Hrecv, Hstep⟩, Herr, Hfr, Htm⟩

end StepProof

end branches

end EtcdGrove
end Perennial
