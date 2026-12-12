-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/raft__bcastHeartbeatWithCtx.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of election_proof/proof_raft__bcastHeartbeatWithCtx.v.

Lean notes: the Rocq helper `wp_bcast_hb` is inlined in the theorem (it was the whole
proof). The Rocq `Local Lemma heartbeat_ok_intro` is a private theorem.

raft v3.7 (stage R4): compiles as ported (imports only).
-/
module

public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__bcastHeartbeatWithCtx
public import RaftNoAx.Spec.go_etcd_io.raft.v3.tracker.ProgressTracker__Visit
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__sendHeartbeat
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedUntraced

@[expose] public section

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
/-- The heartbeat `sendHeartbeat` sends is `HeartbeatOk` at the protocol reading of a
leader's state, given its two bounds against that state's `committed` and `Match`. -/
private theorem heartbeatOk_intro (id : w64) (s : NState) (to c : w64) (cl : List w8)
    (Hl : s.role = .leader) (Hto : to ≠ id)
    (Hc : uint.Z c ≤ uint.Z s.logst.committed)
    (Hm : uint.Z c ≤ uint.Z ((prvalsMatch s.prvals !! to).getD (W64 0))) :
    HeartbeatOk id (toPState s)
      (Msg.mkV .heartbeat id to s.term false (W64 0) (W64 0) c (W64 0) [] [] cl) := by
  unfold HeartbeatOk matchOf toPState
  simp only [Hl, ↓reduceIte]
  exact ⟨trivial, trivial, trivial, Hto, Hc, Hm⟩

/-- (Q8 stage 1, slice 5) A hook gate at equal arguments (the heartbeat's gate at a state that
reads as `s`). -/
private theorem hookGateOpt_congr (tr tr' : Option GName) (r : Loc) (oE oE' : Option (TraceEv → Prop))
    (Q : IProp GF) (h1 : tr = tr') (h2 : oE = oE') :
    HookGateOpt tr r oE Q ⊢ HookGateOpt tr' r oE' Q := by
  subst h1 h2; exact .rfl

/-- The same proof as `bcastAppend`'s (`proof_raft__bcastAppend.v`): the caller
invariant of `Visit` is the raft struct with a tracker-shaped hole (the wand of
`ownRaftPhysC_tracker_prvals`), quantified over the `Progress` values; `ms`
accumulates. The difference is the fact accumulated: each heartbeat is `HeartbeatOk` at
`toPState s`. The closure's `sendHeartbeat` is called at
`{ sendMsgs s ms with prvals := pvsx }`, whose `committed` is `s`'s and whose `Match`
values are `s`'s (the invariant's `Hmm`), so its bounds are bounds at `s`. -/
theorem raft.bcastHeartbeatWithCtx.wp_proof
    (wp_ProgressTracker_Visit : tracker.ProgressTracker.Visit.spec (GF := GF) (hG := hG))
    (wp_raft_sendHeartbeat : raft.sendHeartbeat.spec (GF := GF) (hG := hG)) :
    raft.bcastHeartbeatWithCtx.spec (GF := GF) (hG := hG) := by
  intro c r id s ctx cl G Hlead Htz Hcl
  wp_start as Hphys
  iNamed Hphys
  wp_auto
  -- (stage R8a) the leader's progress bound, carried through the `Visit`
  icases ownRaftPhysC_prvals_ok c r id s $$ Hphys with ⟨%Hok0, -, Hphys⟩
  icases ownRaftPhysC_tracker_prvals $$ Hphys with ⟨%tv, Htrkf, Htrk, #Hf2, %Hact0, Hrest⟩
  wp_apply wp_ProgressTracker_Visit c _ tv ⟨s.votes, s.progress, s.prvals⟩ _
      (fun _ pvsx => iprop(∃ (ms : List Msg),
        "rp" ∷ r_ptr ↦ r ∗
        "cp" ∷ ctx_ptr ↦ ctx ∗
        -- (Q8 stage 1, slice 5) the caller's resource, through each heartbeat's gate
        "HG" ∷ G (s.outbox ++ ms) ∗
        "%Hms" ∷ ⌜∀ m ∈ ms, HeartbeatOk id (toPState s) m ∧ m.ctx = cl ∧ m.index = W64 0 ∧ m.logterm = W64 0 ∧
          m.entries = [] ∧ m.dst ∈ domSet s.progress⌝ ∗
        "%Hmm" ∷ ⌜prvalsMatch pvsx = prvalsMatch s.prvals⌝ ∗
        "%Hok" ∷ ⌜PrvalsOk { sendMsgs s ms with prvals := pvsx }⌝ ∗
        -- (2026-12-01, T2 (A)) F2
        "#Hf2" ∷ prAkW { sendMsgs s ms with prvals := pvsx } ∗
        "%Hact" ∷ ⌜PrActOk id { sendMsgs s ms with prvals := pvsx }⌝ ∗
        "Hrest" ∷ (∀ tvx pvsx', r.[raft, go!"trk"] ↦ tvx -∗
            ownTrackerC c tvx ⟨s.votes, s.progress, pvsx'⟩ -∗
            ⌜PrvalsOk { sendMsgs s ms with prvals := pvsx' }⌝ -∗
            prAkW { sendMsgs s ms with prvals := pvsx' } -∗
            ⌜PrActOk id { sendMsgs s ms with prvals := pvsx' }⌝ -∗
            ownRaftPhysCV c c.voters r id { sendMsgs s ms with prvals := pvsx' })))
    $$ [$Htrkf $Htrk r ctx Hrest HG]
  · isplitl [r ctx Hrest HG]
    · iexists []
      simp only [named, List.append_nil]
      iframe r ctx HG
      isplitr
      · ipureintro; simp
      isplitr
      · ipureintro; trivial
      isplitr
      · ipureintro; exact Hok0.of_fields rfl rfl rfl
      isplitr
      · iapply prAkW_congr _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ $$ Hf2
        all_goals rfl
      isplitr
      · ipureintro; exact Hact0.of_fields rfl rfl rfl rfl
      iintro %tvx %pvsx Hf Ht %Hok' #Hf2x %Hactx
      ihave #Hf2x : prAkW (GF := GF) { s with prvals := pvsx } $$ []
      · iapply prAkW_congr _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ $$ Hf2x
        all_goals rfl
      ihave Hphys := Hrest $$ %tvx %pvsx Hf Ht %(Hok'.of_fields rfl rfl rfl) Hf2x %(Hactx.of_fields rfl rfl rfl rfl)
      iapply ownRaftPhysC_eq c r id _ _ (by cases s; simp [sendMsgs]) $$ Hphys
    -- the closure
    imodintro
    unfold visitClosureC
    iintro %i %pr %tv0 %pvs0 %p %D
    wp_start as ⟨%Hicfg, %Hpri, %Hpvi, %HmaxI, Htrkf, Hpr, Hback, HI⟩
    iNamed HI
    ihave Htrk := Hback $$ %p Hpr %rfl
    ihave #Hf2i : prAkW (GF := GF) { sendMsgs s ms with prvals := <[i := p]> pvs0 } $$ []
    · rw [GMap.insert_id _ _ _ Hpvi]; iexact Hf2
    ihave Hphys := Hrest $$ Htrkf Htrk %(by rw [GMap.insert_id _ _ _ Hpvi]; exact Hok) Hf2i %(by rw [GMap.insert_id _ _ _ Hpvi]; exact Hact)
    wp_auto
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    have Hmi : prvalsMatch (<[i := p]> pvs0) = prvalsMatch s.prvals := by
      rw [prvalsMatch_insert_same pvs0 i p p Hpvi rfl, Hmm]
    by_cases Hii : i = id
    · -- the leader itself: nothing is sent
      rw [decide_eq_true Hii]
      wp_auto
      icases ownRaftPhysC_tracker_prvals $$ Hphys with ⟨%tv1, Htrkf, Htrk, -, -, Hrest⟩
      ihave Htrk := ownTrackerC_cast c tv1 _ ⟨s.votes, s.progress, <[i := p]> pvs0⟩ ?_ $$ Htrk
      · rfl
      iapply HΦ
      iexists tv1, _
      iframe Htrkf Htrk
      iexists ms
      simp only [named]
      iframe rp cp HG
      isplitr
      · ipureintro; exact Hms
      isplitr
      · ipureintro; exact Hmi
      isplitr
      · ipureintro; rw [GMap.insert_id _ _ _ Hpvi]; exact Hok
      isplitr
      · iexact Hf2i
      isplitr
      · ipureintro; rw [GMap.insert_id _ _ _ Hpvi]; exact Hact
      iintro %tvx %pvsx Hf Ht %Hok' #Hf2x %Hactx
      ihave Hphys := Hrest $$ %tvx %pvsx Hf [Ht] %Hok' Hf2x %Hactx
      · iapply ownTrackerC_cast c tvx ⟨s.votes, s.progress, pvsx⟩ _ ?_ $$ Ht
        rfl
      iapply ownRaftPhysC_eq c r id _ _ (by cases s; rfl) $$ Hphys
    · -- a peer: one heartbeat
      rw [decide_eq_false Hii]
      wp_auto
      wp_apply wp_raft_sendHeartbeat _ _ _ _ i ctx cl
          (fun cm => G ((s.outbox ++ ms) ++ [Msg.mkV .heartbeat id i s.term false (W64 0) (W64 0) cm (W64 0) [] [] cl]))
          Hii (by exact Hicfg) (by exact Htz) Hcl $$ [$Hphys HG]
        as %cm %pvs' ⟨Hphys, %Hc1, %Hc2, %Hmm', HG⟩
      · iframe Hctx
        -- (Q8 stage 1, slice 5) the caller's gate for this heartbeat, at `s`
        iintro %cm %Hb
        have Hb2 := Hb
        simp only at Hb2
        rw [Hmi] at Hb2
        iapply hookGateOpt_congr s.gh.tr _ r
          (sendOutGate id s c MsgHeartbeat
            [Msg.mkV .heartbeat id i s.term false (W64 0) (W64 0) cm (W64 0) [] [] cl]) _ _ ?hg1 ?hg2
        case hg1 => rfl
        case hg2 => rfl
        iapply Hgate $$ %i %cm %(s.outbox ++ ms) %(And.intro Hii Hicfg) %Hb2 HG
      try wp_auto
      icases ownRaftPhysC_prvals_ok c r id _ $$ Hphys with ⟨%Hok', -, Hphys⟩
      icases ownRaftPhysC_tracker_prvals $$ Hphys with ⟨%tv1, Htrkf, Htrk, #Hf2', %Hact', Hrest⟩
      ihave Htrk := ownTrackerC_cast c tv1 _ ⟨s.votes, s.progress, pvs'⟩ ?_ $$ Htrk
      · rfl
      iapply HΦ
      iexists tv1, _
      iframe Htrkf Htrk
      iexists ms ++ [Msg.mkV .heartbeat id i s.term false (W64 0) (W64 0) cm (W64 0) [] [] cl]
      simp only [named, ← List.append_assoc]
      iframe rp cp HG
      isplitr
      · ipureintro
        intro m Hm
        rcases List.mem_append.1 Hm with Hm | Hm
        · exact Hms m Hm
        · rw [List.mem_singleton] at Hm
          subst Hm
          refine ⟨heartbeatOk_intro id s i cm cl Hlead Hii Hc1 ?_, rfl, rfl, rfl, rfl, Hicfg⟩
          simp only at Hc2
          rw [Hmi] at Hc2
          exact Hc2
      isplitr
      · ipureintro; simp only at Hmm'; rw [Hmm', Hmi]
      isplitr
      · ipureintro; exact Hok'.of_fields rfl rfl rfl
      isplitr
      · iapply prAkW_congr _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ $$ Hf2'
        all_goals rfl
      isplitr
      · ipureintro; exact Hact'.of_fields rfl rfl rfl rfl
      iintro %tvx %pvsx Hf Ht %Hok'' #Hf2x %Hactx
      ihave Hrest' := Hrest $$ %tvx %pvsx Hf [Ht] %(Hok''.of_fields rfl rfl rfl)
      · iapply ownTrackerC_cast c tvx ⟨s.votes, s.progress, pvsx⟩ _ ?_ $$ Ht
        rfl
      ihave Hphys := Hrest' $$ [Hf2x] %(Hactx.of_fields rfl rfl rfl rfl)
      · iapply prAkW_congr _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ $$ Hf2x
        all_goals rfl
      iapply ownRaftPhysC_eq c r id _ _ (by cases s; simp [sendMsgs, List.append_assoc]) $$ Hphys
  iintro ⟨%tvfin, %pvsfin, Htrkf, Htrk, HI⟩
  iNamed HI
  ihave Hphys := Hrest $$ %tvfin %pvsfin Htrkf [Htrk] %Hok Hf2 %Hact
  · iapply ownTrackerC_cast c tvfin _ _ ?_ $$ Htrk
    rfl
  wp_auto
  iapply HΦ $$ %ms %pvsfin
  iframe Hphys
  simp only [sendMsgs]
  iframe HG
  ipureintro
  exact ⟨Hms, Hmm⟩

end proof

end EtcdGrove
end Perennial
