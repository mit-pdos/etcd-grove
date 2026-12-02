/-
Where a handler's re-proposals come from (notes/epaxos-optimized-quorum-plan.md §12.4, what the
proposal tokens need): a handler's re-proposals are the concatenation of batches, one per
instance (distinct), each held by a bookkeeping of the replica before the step, and each instance,
after the step, holds no proposals any more and is committed as a Nop (`RPro`). Only
`committedHere` re-proposes; its callers have just committed the instance.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.PropKeep

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- `y` is held committed as a Nop. -/
def isComNop (σ : RState C) (y : InstId) : Prop :=
  ∃ r, σ.inst y = some r ∧ stCOMMITTED ≤ r.status ∧ isNop (r.cmds.getD []) = true

/-- `y`'s bookkeeping (if any) holds no proposals. -/
def dropped (σ : RState C) (y : InstId) : Prop :=
  ∀ r lb, σ.inst y = some r → r.lb = some lb → lb.clientProposals = none

/-- The re-proposals `os` of a step from `τ` to `σ`: batches of distinct instances, each held in
`τ`, dropped and committed as a Nop in `σ`. -/
def RPro (τ σ : RState C) (os : List (Out C)) : Prop :=
  ∃ L : List (InstId × List (Proposal C)), os.filterMap Out.repOf = (L.map (·.2)).flatten ∧
    (L.map (·.1)).Nodup ∧ ∀ y ps, (y, ps) ∈ L → cpAt τ y ps ∧ dropped σ y ∧ isComNop σ y

theorem repOf_sendAll (to : List Nat) (m : Msg C) : (sendAll to m).filterMap Out.repOf = [] := by
  induction to with
  | nil => rfl
  | cons q t ih => simp only [sendAll, List.map_cons, List.filterMap_cons, Out.repOf] at ih ⊢; exact ih

theorem repOf_map_send (l : List Nat) (f : Nat → Nat) (m : Msg C) :
    (l.map (fun q => Out.send (f q) m)).filterMap Out.repOf = [] := by
  induction l with
  | nil => rfl
  | cons q t ih => simp only [List.map_cons, List.filterMap_cons, Out.repOf] at ih ⊢; exact ih

theorem repOf_map_repropose (ps : List (Proposal C)) :
    (ps.map Out.repropose).filterMap Out.repOf = ps := by
  induction ps with
  | nil => rfl
  | cons p t ih => simp only [List.map_cons, List.filterMap_cons, Out.repOf] at ih ⊢; rw [ih]

theorem isCom_set {σ : RState C} {x : InstId} {r : InstRec C} (hs : stCOMMITTED ≤ r.status) :
    isCom (σ.setInst x r) x := ⟨r, by simp, hs⟩

theorem repOf_map_sendg {α : Type} (l : List α) (f : α → Nat) (g : α → Msg C) :
    (l.map (fun e => Out.send (f e) (g e))).filterMap Out.repOf = [] := by
  induction l with
  | nil => rfl
  | cons q t ih => simp only [List.map_cons, List.filterMap_cons, Out.repOf] at ih ⊢; exact ih

theorem repOf_map_send' (l : List Nat) (m : Msg C) :
    (l.map (fun q => Out.send q m)).filterMap Out.repOf = [] := repOf_sendAll l m

theorem isCom_uc {σ : RState C} {x : InstId} (h : isCom σ x) (c : List C) (y : InstId) (s : Int) :
    isCom (updateConflicts σ c y s) x := h

theorem isCom_bc {σ : RState C} {x : InstId} (h : isCom σ x) (q : Nat) (n : Int) :
    isCom (σ.bumpCrt q n) x := by
  obtain ⟨r, hr, hs⟩ := h; exact ⟨r, by simpa using hr, hs⟩

/-- Outputs with no re-proposal. -/
macro "norep" : tactic => `(tactic| (
  (try simp only [List.filterMap_append, bcastCommitOf, bcastAcceptOf, bcastPrepare, repOf_sendAll,
    List.append_nil, List.nil_append])
  first | rfl | (split <;> rfl) | (simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Out.repOf]; done)))

namespace RPro

variable {τ σ σ1 σ2 : RState C}

theorem noRep {os : List (Out C)} (h : os.filterMap Out.repOf = []) : RPro τ σ os :=
  ⟨[], by simp [h], by simp, by simp⟩

theorem of {τ' : RState C} (hk : CPK τ τ') {os : List (Out C)} (h : RPro τ' σ os) : RPro τ σ os := by
  obtain ⟨L, h1, h2, h3⟩ := h
  refine ⟨L, h1, h2, fun y ps hy => ?_⟩
  obtain ⟨⟨r, lb, a1, a2, a3⟩, b, c⟩ := h3 y ps hy
  exact ⟨hk y r lb ps a1 a2 a3, b, c⟩

theorem post {os : List (Out C)} (h : RPro τ σ os) {l : List (Out C)}
    (hl : l.filterMap Out.repOf = []) : RPro τ σ (os ++ l) := by
  obtain ⟨L, h1, h2, h3⟩ := h
  exact ⟨L, by rw [List.filterMap_append, h1, hl, List.append_nil], h2, h3⟩

theorem pre {os : List (Out C)} (h : RPro τ σ os) {l : List (Out C)}
    (hl : l.filterMap Out.repOf = []) : RPro τ σ (l ++ os) := by
  obtain ⟨L, h1, h2, h3⟩ := h
  exact ⟨L, by rw [List.filterMap_append, h1, hl, List.nil_append], h2, h3⟩

theorem entry_later (hk : CPK σ1 σ2) (hc : CK σ1 σ2) {y : InstId} (hd : dropped σ1 y)
    (hn : isComNop σ1 y) : dropped σ2 y ∧ isComNop σ2 y := by
  obtain ⟨r, hr, hs, hnop⟩ := hn
  refine ⟨fun r2 lb2 hr2 hlb2 => ?_, ?_⟩
  · cases hc2 : lb2.clientProposals with
    | none => rfl
    | some ps2 =>
      obtain ⟨r1, lb1, h1', h2', h3'⟩ := hk y r2 lb2 ps2 hr2 hlb2 hc2
      rw [hd r1 lb1 h1' h2'] at h3'; cases h3'
  · obtain ⟨r2, hr2, hs2, hc2, -, -⟩ := hc y r hr hs
    exact ⟨r2, hr2, hs2, by rw [hc2]; exact hnop⟩

theorem later {os : List (Out C)} (h : RPro τ σ1 os) (hk : CPK σ1 σ2) (hc : CK σ1 σ2) :
    RPro τ σ2 os := by
  obtain ⟨L, h1, h2, h3⟩ := h
  refine ⟨L, h1, h2, fun y ps hy => ?_⟩
  obtain ⟨a, b, c⟩ := h3 y ps hy
  exact ⟨a, entry_later hk hc b c⟩

theorem seq {o1 o2 : List (Out C)} (h1 : RPro τ σ1 o1) (h2 : RPro σ1 σ2 o2) (hk1 : CPK τ σ1)
    (hk2 : CPK σ1 σ2) (hc : CK σ1 σ2) : RPro τ σ2 (o1 ++ o2) := by
  obtain ⟨L1, a1, a2, a3⟩ := h1
  obtain ⟨L2, b1, b2, b3⟩ := h2
  refine ⟨L1 ++ L2, by rw [List.filterMap_append, a1, b1]; simp, ?_, fun y ps hy => ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨a2, b2, fun y hy y' hy' e => ?_⟩
    subst e
    obtain ⟨⟨y1, ps1⟩, hm1, rfl⟩ := List.mem_map.mp hy
    obtain ⟨⟨y2, ps2⟩, hm2, e2⟩ := List.mem_map.mp hy'
    simp only at e2; subst e2
    obtain ⟨⟨r, lb, c1, c2, c3⟩, -, -⟩ := b3 _ ps2 hm2
    rw [(a3 _ ps1 hm1).2.1 r lb c1 c2] at c3; cases c3
  · rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨a, b, c⟩ := a3 y ps hy
      exact ⟨a, entry_later hk2 hc b c⟩
    · obtain ⟨⟨r, lb, c1, c2, c3⟩, d, e⟩ := b3 y ps hy
      exact ⟨hk1 y r lb ps c1 c2 c3, d, e⟩

end RPro

theorem CPK.modLb_const {τ σ : RState C} (h : CPK τ σ) {x : InstId} {r : InstRec C} {lb : LbRec C}
    (hx : σ.inst x = some r) (hl : r.lb = some lb) (L : LbRec C)
    (hL : L.clientProposals = lb.clientProposals) : CPK τ (model.modLb σ x (fun _ => L)) := by
  simp only [model.modLb, hx, hl]
  exact h.setInst_same hx _ (fun lb' h' => Or.inr ⟨lb, hl, by
    simp only [Option.some.injEq] at h'; subst h'; exact hL⟩)

/-! ## The building blocks -/

theorem committedHere_rpro (τ : RState C) (x : InstId) (hc : isCom τ x) :
    RPro τ (committedHere τ x).1 (committedHere τ x).2 := by
  unfold committedHere
  split
  · rename_i r hr
    split
    · rename_i hcond
      split
      · rename_i lb hlb
        split
        · rename_i ps hps
          refine ⟨[(x, ps)], ?_, by simp, fun y ps' hy => ?_⟩
          · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
              List.append_nil]
            exact repOf_map_repropose ps
          · simp only [List.mem_singleton, Prod.mk.injEq] at hy
            obtain ⟨rfl, rfl⟩ := hy
            obtain ⟨r0, hr0, hs0⟩ := hc
            rw [hr] at hr0; cases hr0
            refine ⟨⟨r, lb, hr, hlb, hps⟩, fun r' lb' hr' hlb' => ?_,
              ⟨{ r with lb := some { lb with clientProposals := none } }, by simp, hs0, hcond.2⟩⟩
            simp only [setInst_inst, upd_same, Option.some.injEq] at hr'
            subst hr'
            dsimp only at hlb'
            simp only [Option.some.injEq] at hlb'
            subst hlb'; rfl
        · exact RPro.noRep rfl
      · exact RPro.noRep rfl
    · exact RPro.noRep rfl
  · exact RPro.noRep rfl

theorem recoveryAccept_rpro (τ : RState C) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) (fv : Bool) :
    RPro τ (recoveryAccept τ alive x cmds seq deps fv).1 (recoveryAccept τ alive x cmds seq deps fv).2 := by
  refine RPro.noRep ?_
  unfold recoveryAccept
  split
  · split
    · dsimp only; norep
    · rfl
  · rfl

theorem recoveryCommit_rpro (τ : RState C) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) :
    RPro τ (recoveryCommit τ alive x cmds seq deps).1 (recoveryCommit τ alive x cmds seq deps).2 := by
  unfold recoveryCommit
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      dsimp only
      have hk : CPK τ _ := (((CPK.refl τ).setInst_same hr
        { r with lb := some { lb with preparing := false, validating := false, waiting := false,
                                      cmds := some cmds, seq := seq, deps := deps,
                                      status := stCOMMITTED, ballot := lb.lastTriedBallot },
                 cmds := some cmds, seq := seq, deps := deps, bal := lb.lastTriedBallot,
                 vbal := lb.lastTriedBallot, status := stCOMMITTED } (fun lb' h' => Or.inr ⟨lb, hlb, by
        cp_tac h'⟩)).bumpCrt x.q x.i).updateConflicts cmds x seq
      refine (((committedHere_rpro _ x ?hc).of hk).pre (l := [Out.ev _]) rfl).post (repOf_sendAll _ _)
      exact isCom_uc (isCom_bc (isCom_set (Nat.le_refl _)) _ _) _ _ _
    · exact RPro.noRep rfl
  · exact RPro.noRep rfl

theorem endWait_rpro (τ : RState C) (alive : Nat → Bool) (x : InstId) {p : RState C × List (Out C)}
    (he : endWait τ alive x = some p) : RPro τ p.1 p.2 := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_rpro _ _ _ _ _ _ | exact recoveryAccept_rpro _ _ _ _ _ _ _)

theorem checkWaitingPass_rpro (τ : RState C) (alive : Nat → Bool) :
    RPro τ (checkWaitingPass τ alive).1 (checkWaitingPass τ alive).2.1 := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool =>
      CPK τ acc.1 ∧ CK τ acc.1 ∧ RPro τ acc.1 acc.2.1)
    (fun (acc : RState C × List (Out C) × List InstId × Bool) (iid : InstId) =>
      match acc with
      | (σ, outs, still, pr) =>
        match (σ.inst iid).bind (·.lb) with
        | none => (σ, outs, still, true)
        | some lb =>
          if !lb.waiting then (σ, outs, still, true) else
          match recoveryLB σ iid lb.lastTriedBallot with
          | (σ, none) => (σ, outs, still, true)
          | (σ, some _) => match endWait σ alive iid with
            | some (σ, o) => (modLb σ iid (fun lb => { lb with waiting := false }), outs ++ o,
                              still, true)
            | none => (σ, outs, still ++ [iid], pr))
    τ.waitingRecoveries (τ, [], [], false) ⟨CPK.refl τ, CK.refl τ, RPro.noRep rfl⟩ ?_
  · exact key.2.2.later ((CPK.refl _).waitingRecoveries _) ((CK.refl _).waitingRecoveries _)
  · intro acc iid _ hacc
    rcases acc with ⟨σ1, outs, still, pr⟩
    obtain ⟨hk, hck, hrp⟩ := hacc
    dsimp only at hk hck hrp ⊢
    split
    · exact ⟨hk, hck, hrp⟩
    · split
      · exact ⟨hk, hck, hrp⟩
      · rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb⟩
        · dsimp only
          exact ⟨hk.trans (recoveryLB_cpk_of hr), hck.trans (recoveryLB_ck_of hr),
            hrp.later (recoveryLB_cpk_of hr) (recoveryLB_ck_of hr)⟩
        · dsimp only
          have hu := recoveryLB_ncom hr
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact ⟨hk, hck, hrp⟩
          · try dsimp only
            have k3 := endWait_cpk σ2 alive iid he
            have c3 := endWait_ck hu alive he
            have r3 := endWait_rpro σ2 alive iid he
            simp only at k3 c3 r3
            have k4 := (CPK.refl σ3).modLb_flags iid (fun lb => { lb with waiting := false })
              (fun _ => rfl)
            have c4 := (CK.refl σ3).modLb iid (fun lb => { lb with waiting := false })
            exact ⟨(hk.trans k3).trans k4, (hck.trans c3).trans c4,
              (RPro.seq hrp r3 hk k3 c3).later k4 c4⟩

theorem checkWaitingN_rpro (alive : Nat → Bool) (k : Nat) (τ : RState C) :
    RPro τ (checkWaitingN alive k τ).1 (checkWaitingN alive k τ).2 := by
  induction k generalizing τ with
  | zero => exact RPro.noRep rfl
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact RPro.seq (checkWaitingPass_rpro τ alive) (ih _) (checkWaitingPass_cpk τ alive)
        (checkWaitingN_cpk alive k _) (checkWaitingN_ck alive k _)
    · exact checkWaitingPass_rpro τ alive

theorem checkWaiting_rpro (τ : RState C) (alive : Nat → Bool) :
    RPro τ (checkWaiting τ alive).1 (checkWaiting τ alive).2 :=
  checkWaitingN_rpro alive _ τ

/-! ## The handlers -/

theorem hCommit_rpro (τ : RState C) (alive : Nat → Bool) (m : Accept C) :
    RPro τ (hCommit τ alive m).1 (hCommit τ alive m).2 := by
  unfold hCommit
  dsimp only
  have h0 := (((CPK.refl τ).bumpCrt m.x.q m.x.i).bumpRecv m.ballot).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x
  split
  · exact RPro.noRep rfl
  · split
    · exact RPro.noRep rfl
    · rw [List.append_assoc]
      refine RPro.pre (RPro.seq ((committedHere_rpro _ m.x ?hc).of ?hk) (checkWaiting_rpro _ alive)
        ?hk1 (checkWaiting_cpk _ alive) (checkWaiting_ck _ alive)) rfl
      case hk => exact (h0.setInst_lb h2 _ (by rfl)).updateConflicts _ _ _
      case hk1 =>
        exact ((h0.setInst_lb h2 _ (by rfl)).updateConflicts _ _ _).trans (committedHere_cpk _ _)
      case hc => exact isCom_uc (isCom_set (Nat.le_refl _)) _ _ _

theorem hAcceptReply_rpro (τ : RState C) (alive : Nat → Bool) (m : AcceptReply) :
    RPro τ (hAcceptReply τ alive m).1 (hAcceptReply τ alive m).2 := by
  unfold hAcceptReply
  split
  · exact RPro.noRep rfl
  · rename_i r hr
    split
    · exact RPro.noRep rfl
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := (CPK.refl τ).bumpRecv m.ballot
      dsimp only
      split
      · exact RPro.noRep rfl
      split
      · exact RPro.noRep rfl
      split
      · exact RPro.noRep rfl
      split
      · refine RPro.seq (RPro.post (RPro.pre (RPro.of ?hk (committedHere_rpro _ m.x ?hc))
          rfl) (repOf_sendAll _ _)) (checkWaiting_rpro _ alive) ?hk1 (checkWaiting_cpk _ alive)
          (checkWaiting_ck _ alive)
        case hk => exact h0.setInst_same hr' _ (fun lb' h' => Or.inr ⟨lb, hlb, by cp_tac h'⟩)
        case hk1 =>
          exact (h0.setInst_same hr' _ (fun lb' h' => Or.inr ⟨lb, hlb, by cp_tac h'⟩)).trans
            (committedHere_cpk _ _)
        case hc => exact isCom_set (Nat.le_refl _)
      · exact RPro.noRep rfl

theorem hPreAcceptReply_rpro (τ : RState C) (alive : Nat → Bool) (m : PreAcceptReply) :
    RPro τ (hPreAcceptReply τ alive m).1 (hPreAcceptReply τ alive m).2 := by
  unfold hPreAcceptReply
  split
  · exact RPro.noRep rfl
  · rename_i r hr
    split
    · exact RPro.noRep rfl
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := (CPK.refl τ).bumpRecv m.ballot
      dsimp only
      split
      · exact RPro.noRep rfl
      split
      · exact RPro.noRep rfl
      split
      · exact RPro.noRep rfl
      split
      · exact RPro.noRep rfl
      split
      · exact RPro.noRep rfl
      split
      · refine RPro.post (RPro.seq (RPro.pre (RPro.of ?hk (committedHere_rpro _ m.x ?hc))
          rfl) (checkWaiting_rpro _ alive) ?hk1 (checkWaiting_cpk _ alive) (checkWaiting_ck _ alive))
          (repOf_sendAll _ _)
        case hk => exact h0.setInst_same hr' _ (fun lb' h' => Or.inr ⟨lb, hlb, by cp_tac h'⟩)
        case hk1 =>
          exact (h0.setInst_same hr' _ (fun lb' h' => Or.inr ⟨lb, hlb, by cp_tac h'⟩)).trans
            (committedHere_cpk _ _)
        case hc => exact isCom_set (Nat.le_refl _)
      split
      · exact RPro.noRep (by norep)
      · exact RPro.noRep rfl

theorem hValidateOK_rpro (τ : RState C) (alive : Nat → Bool) (m : ValidateOK) :
    RPro τ (hValidateOK τ alive m).1 (hValidateOK τ alive m).2 := by
  unfold hValidateOK
  dsimp only
  have h0 := (CPK.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact RPro.noRep rfl
  · obtain ⟨he, r, hrr, hlb, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
      (fun r' lb' h1 h2 => by rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2; rfl)
    split
    · exact RPro.noRep rfl
    split
    · exact RPro.noRep rfl
    split
    · exact RPro.noRep rfl
    have hm2 := hm.modLb_flags m.x (fun lb => { lb with validating := false }) (fun _ => rfl)
    split
    · exact RPro.of hm2 (recoveryAccept_rpro _ _ _ _ _ _ _)
    split
    · exact RPro.of hm2 (recoveryAccept_rpro _ _ _ _ _ _ _)
    have hm3 := hm2.modLb_flags m.x (fun lb => { lb with waiting := true }) (fun _ => rfl)
    rw [List.append_assoc]
    refine RPro.pre (RPro.pre (RPro.of ((hm3.waitingK m.x _).waitingRecoveries _) (checkWaiting_rpro _ alive))
      (repOf_map_send' (C := C) _ _)) rfl

set_option maxHeartbeats 1000000 in
theorem recoverFromQuorum_rpro (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    RPro τ (recoverFromQuorum τ alive x).1 (recoverFromQuorum τ alive x).2 := by
  unfold recoverFromQuorum
  split
  · exact RPro.noRep rfl
  · rename_i lb hlb
    dsimp only
    split
    · exact recoveryCommit_rpro _ _ _ _ _ _
    split
    · exact recoveryAccept_rpro _ _ _ _ _ _ _
    split
    · exact recoveryAccept_rpro _ _ _ _ _ _ _
    split
    · exact recoveryAccept_rpro _ _ _ _ _ _ _
    split
    · exact recoveryAccept_rpro _ _ _ _ _ _ _
    rw [List.append_assoc]
    refine RPro.pre (RPro.pre (RPro.of ?hk (hValidateOK_rpro _ alive _)) ?_) ?_
    case hk =>
      obtain ⟨r0, hr0, hl0⟩ : ∃ r0, τ.inst x = some r0 ∧ r0.lb = some lb := by
        cases h : τ.inst x with
        | none => simp only [h, Option.bind_none] at hlb; cases hlb
        | some r0 => simp only [h, Option.bind_some] at hlb; exact ⟨r0, rfl, hlb⟩
      exact (CPK.modLb_const (CPK.refl τ) hr0 hl0 _ (by rfl)).trans (validateHere_cpk _ _ _ _ _ _)
    · exact repOf_map_sendg (C := C) _ _ _
    · unfold validateHere; norep

theorem hPrepareReply_rpro (τ : RState C) (alive : Nat → Bool) (m : PrepareReply C) :
    RPro τ (hPrepareReply τ alive m).1 (hPrepareReply τ alive m).2 := by
  unfold hPrepareReply
  dsimp only
  have h0 := (CPK.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact RPro.noRep rfl
  · obtain ⟨he, r, hrr, hlb, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
      (fun r' lb' h1 h2 => by rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2; rfl)
    split
    · exact RPro.noRep rfl
    split
    · exact RPro.noRep rfl
    split
    · exact RPro.of hm (checkWaiting_rpro _ alive)
    split
    · exact RPro.noRep rfl
    have hm2 := hm.modLb_flags m.x
      (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length }) (fun _ => rfl)
    exact RPro.seq (RPro.of hm2 (recoverFromQuorum_rpro _ alive _)) (checkWaiting_rpro _ alive)
      (hm2.trans (recoverFromQuorum_cpk _ alive _)) (checkWaiting_cpk _ alive)
      (checkWaiting_ck _ alive)

theorem hWaiting_rpro (τ : RState C) (alive : Nat → Bool) (m : Waiting) :
    RPro τ (hWaiting τ alive m).1 (hWaiting τ alive m).2 := by
  unfold hWaiting
  dsimp only
  split
  · exact RPro.noRep rfl
  · have h1 := (CPK.refl τ).getOrDefault m.x
    have h2 := Mono.getOrDefault_snd_eq τ m.x
    have h3 : CPK τ (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      split
      · exact h1.setInst_lb h2 _ (by rfl)
      · exact h1
    exact RPro.of h3 (checkWaiting_rpro _ alive)

theorem hMsg_rpro (τ : RState C) (alive : Nat → Bool) (m : Msg C) :
    RPro τ (hMsg τ alive m).1 (hMsg τ alive m).2 := by
  cases m with
  | prepare m =>
    refine RPro.noRep ?_; unfold hMsg hPrepare; dsimp only; split <;> rfl
  | prepareReply m => exact hPrepareReply_rpro τ alive m
  | preAccept m =>
    refine RPro.noRep ?_; unfold hMsg hPreAccept; dsimp only; split <;> rfl
  | preAcceptReply m => exact hPreAcceptReply_rpro τ alive m
  | accept m =>
    refine RPro.noRep ?_; unfold hMsg hAccept; dsimp only; split
    · rfl
    · split <;> rfl
  | acceptReply m => exact hAcceptReply_rpro τ alive m
  | commit m => exact hCommit_rpro τ alive m
  | validate m =>
    refine RPro.noRep ?_; unfold hMsg hValidate validateHere; dsimp only; split <;> rfl
  | validateOK m => exact hValidateOK_rpro τ alive m
  | waiting m => exact hWaiting_rpro τ alive m

theorem hRecover_rpro (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    (hRecover τ alive x).2.filterMap Out.repOf = [] := by
  unfold hRecover
  dsimp only
  repeat' split
  all_goals first | rfl | (simp only [List.filterMap_append, bcastPrepare, repOf_sendAll, List.append_nil]; rfl)

theorem hPropose_rpro (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C)) :
    (hPropose τ alive props).2.filterMap Out.repOf = [] := by
  unfold hPropose
  split
  · rfl
  · unfold startPhase1; dsimp only; norep

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
