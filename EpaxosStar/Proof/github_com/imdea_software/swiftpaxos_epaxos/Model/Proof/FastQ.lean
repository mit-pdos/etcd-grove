/-
**A-fastQ** (notes/epaxos-optimized-quorum-plan.md §11.2, "Ballots and one value per ballot"): a fast
commit of `v` for `x` was made after `x.q` pre-accepted `x` at its initial ballot reporting `v` with
initial attributes `(v.seq, v.deps)`, and `n - e - 1` distinct other replicas pre-accepted `x` at
the initial ballot reporting `v`.

Only `hPreAcceptReply`'s fast path logs a `fastCommit` (`NF`, no fastCommit among the outputs, for
every other block, as `Ack.lean`'s `NA`; `hPreAcceptReply_fast` for the fast path). There, the
PA-phase bookkeeping of the pre-state (`LbPA.lbPA_reachable`) gives the counted repliers, `allEqual`
their reports equal to the coordinator's initial `(s0, d0)`, and the delivered reply is a new replier
(`PAInv`'s stream facts); `pa_triple` equates `r.initSeq/initDeps` with `(s0, d0)`, `initUnique` the
repliers' payloads with the coordinator's.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.LbPA
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Ack

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- A fast-commit event output. -/
def Out.isFast : Out C → Bool
  | .ev (.fastCommit ..) => true
  | _ => false

/-- No fastCommit among the outputs. -/
def NF (os : List (Out C)) : Prop := ∀ o ∈ os, o.isFast = false

theorem NF.append {o1 o2 : List (Out C)} (h1 : NF o1) (h2 : NF o2) : NF (o1 ++ o2) :=
  fun o ho => (List.mem_append.mp ho).elim (h1 o) (h2 o)

theorem NF.nil : NF (C := C) [] := fun _ h => by cases h

theorem nf_sendAll (to : List Nat) (m : Msg C) : NF (sendAll to m) := by
  intro o ho; obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho; rfl

theorem NF.not_mem {os : List (Out C)} (h : NF os) (x : InstId) (v : Val C) :
    Out.ev (.fastCommit x v) ∉ os := fun ho => by
  have := h _ ho; simp [Out.isFast] at this

/-! ## The blocks without a fastCommit -/

theorem committedHere_nf (τ : RState C) (x : InstId) : NF (committedHere τ x).2 := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact NF.nil
    | skip
  intro o ho
  simp only [List.mem_map] at ho
  obtain ⟨p, _, rfl⟩ := ho; rfl

theorem recoveryAccept_nf (τ : RState C) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) :
    NF (recoveryAccept τ alive x cmds seq deps fv).2 := by
  unfold recoveryAccept
  split
  · split
    · dsimp only
      refine NF.append (NF.append (fun o ho => ?_) (fun o ho => ?_)) (nf_sendAll _ _)
      · simp only [List.mem_singleton] at ho; subst ho; rfl
      · split at ho
        · simp only [List.mem_singleton] at ho; subst ho; rfl
        · cases ho
    · exact NF.nil
  · exact NF.nil

theorem recoveryCommit_nf (τ : RState C) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) :
    NF (recoveryCommit τ alive x cmds seq deps).2 := by
  unfold recoveryCommit
  split
  · split
    · dsimp only
      refine NF.append (NF.append (fun o ho => ?_) (committedHere_nf _ _)) (nf_sendAll _ _)
      simp only [List.mem_singleton] at ho; subst ho; rfl
    · exact NF.nil
  · exact NF.nil

theorem endWait_nf (τ : RState C) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : NF p.2 := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_nf τ alive x _ _ _ | exact recoveryAccept_nf τ alive x _ _ _ _)

theorem checkWaitingPass_nf (τ : RState C) (alive : Nat → Bool) :
    NF (checkWaitingPass τ alive).2.1 := by
  unfold checkWaitingPass
  dsimp only
  exact foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => NF acc.2.1)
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
    τ.waitingRecoveries (τ, [], [], false) NF.nil (by
      intro acc iid _ hacc
      rcases acc with ⟨σ1, outs, still, pr⟩
      dsimp only at hacc ⊢
      split
      · exact hacc
      · split
        · exact hacc
        · rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb⟩
          · exact hacc
          · dsimp only
            rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
            · exact hacc
            · exact hacc.append (endWait_nf σ2 alive iid he))

theorem checkWaitingN_nf (alive : Nat → Bool) (k : Nat) (τ : RState C) :
    NF (checkWaitingN alive k τ).2 := by
  induction k generalizing τ with
  | zero => exact NF.nil
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact (checkWaitingPass_nf τ alive).append (ih _)
    · exact checkWaitingPass_nf τ alive

theorem checkWaiting_nf (τ : RState C) (alive : Nat → Bool) : NF (checkWaiting τ alive).2 :=
  checkWaitingN_nf alive _ τ

theorem hPrepare_nf (τ : RState C) (m : Prepare) : NF (hPrepare τ m).2 := by
  unfold hPrepare
  dsimp only
  split
  · exact NF.nil
  · intro o ho; simp only [List.mem_singleton] at ho; subst ho; rfl

theorem hWaiting_nf (τ : RState C) (alive : Nat → Bool) (m : Waiting) :
    NF (hWaiting τ alive m).2 := by
  unfold hWaiting
  dsimp only
  split
  · exact NF.nil
  · exact checkWaiting_nf _ alive

theorem hCommit_nf (τ : RState C) (alive : Nat → Bool) (m : Accept C) :
    NF (hCommit τ alive m).2 := by
  unfold hCommit
  dsimp only
  split
  · exact NF.nil
  · split
    · exact NF.nil
    · refine NF.append (NF.append (fun o ho => ?_) (committedHere_nf _ _)) (checkWaiting_nf _ _)
      simp only [List.mem_singleton] at ho; subst ho; rfl

theorem hAccept_nf (τ : RState C) (m : Accept C) : NF (hAccept τ m).2 := by
  rcases hAccept_cases τ m with h | ⟨r, -, -, h⟩ | h
  · rw [h]; exact NF.nil
  · rw [h]; intro o ho; simp only [List.mem_singleton] at ho; subst ho; rfl
  · rw [h]; intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> rfl

theorem hAcceptReply_nf (τ : RState C) (alive : Nat → Bool) (m : AcceptReply) :
    NF (hAcceptReply τ alive m).2 := by
  unfold hAcceptReply
  split
  · exact NF.nil
  · split
    · exact NF.nil
    · dsimp only
      split
      · exact NF.nil
      split
      · exact NF.nil
      split
      · exact NF.nil
      split
      · refine NF.append (NF.append (NF.append (fun o ho => ?_) (committedHere_nf _ _))
          (nf_sendAll _ _)) (checkWaiting_nf _ _)
        simp only [List.mem_singleton] at ho; subst ho; rfl
      · exact NF.nil

theorem hValidateOK_nf (τ : RState C) (alive : Nat → Bool) (m : ValidateOK) :
    NF (hValidateOK τ alive m).2 := by
  unfold hValidateOK
  dsimp only
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact NF.nil
  · dsimp only
    split
    · exact NF.nil
    split
    · exact NF.nil
    split
    · exact NF.nil
    split
    · exact recoveryAccept_nf _ alive m.x _ _ _ _
    split
    · exact recoveryAccept_nf _ alive m.x _ _ _ _
    refine NF.append (NF.append (fun o ho => ?_) (fun o ho => ?_)) (checkWaiting_nf _ _)
    · simp only [List.mem_singleton] at ho; subst ho; rfl
    · simp only [List.mem_map] at ho; obtain ⟨q, _, rfl⟩ := ho; rfl

theorem hRecover_nf (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    NF (hRecover τ alive x).2 := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool),
      NF (if stop = true then (τ0, ([] : List (Out C))) else
        match nextBallot τ0 r0.bal 0 with
        | none => (τ0, [])
        | some b =>
          (τ0.setInst x { r0 with bal := b, lb := some { (lbDefault : LbRec C) with
              clientProposals := r0.lb.bind (·.clientProposals), lastTriedBallot := b,
              prepareReplies := [recoverOK τ0 { r0 with bal := b } x], preparing := true } },
            [Out.ev (.selfReply (recoverOK τ0 { r0 with bal := b } x))] ++
              bcastPrepare τ0 alive x b)).2 := by
    intro τ0 r0 stop
    split
    · exact NF.nil
    · split
      · exact NF.nil
      · refine NF.append (fun o ho => ?_) (by unfold bcastPrepare; exact nf_sendAll _ _)
        simp only [List.mem_singleton] at ho; subst ho; rfl
  rcases τ.inst x with _ | r0
  · exact key _ _ _
  · exact key _ _ _

theorem validateHere_nf (τ : RState C) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) : NF (validateHere τ x b cmds seq deps).2.2 := by
  unfold validateHere
  dsimp only
  intro o ho
  simp only [List.mem_singleton] at ho; subst ho; rfl

theorem hValidate_nf (τ : RState C) (m : Accept C) : NF (hValidate τ m).2 := by
  unfold hValidate
  dsimp only
  split
  · exact NF.nil
  · refine NF.append (validateHere_nf _ _ _ _ _ _) (fun o ho => ?_)
    simp only [List.mem_singleton] at ho; subst ho; rfl

theorem hPreAccept_nf (τ : RState C) (m : PreAccept C) : NF (hPreAccept τ m).2 := by
  unfold hPreAccept
  dsimp only
  split
  · exact NF.nil
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> rfl

theorem hPropose_nf (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C)) :
    NF (hPropose τ alive props).2 := by
  unfold hPropose
  split
  · exact NF.nil
  · unfold startPhase1
    dsimp only
    intro o ho
    simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
    rcases ho with rfl | ho
    · rfl
    · exact nf_sendAll _ _ o ho

theorem recoverFromQuorum_nf (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    NF (recoverFromQuorum τ alive x).2 := by
  unfold recoverFromQuorum
  rcases hl : (τ.inst x).bind (·.lb) with _ | lb0
  · exact NF.nil
  dsimp only
  split
  · exact recoveryCommit_nf τ alive x _ _ _
  split
  · exact recoveryAccept_nf τ alive x _ _ _ _
  split
  · exact recoveryAccept_nf τ alive x _ _ _ _
  split
  · exact recoveryAccept_nf τ alive x _ _ _ _
  split
  · exact recoveryAccept_nf τ alive x _ _ _ _
  refine NF.append (NF.append (validateHere_nf _ _ _ _ _ _) (fun o ho => ?_))
    (hValidateOK_nf _ alive _)
  simp only [List.mem_map] at ho
  obtain ⟨e, _, rfl⟩ := ho; rfl

theorem hPrepareReply_nf (τ : RState C) (alive : Nat → Bool) (m : PrepareReply C) :
    NF (hPrepareReply τ alive m).2 := by
  unfold hPrepareReply
  dsimp only
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact NF.nil
  · dsimp only
    split
    · exact NF.nil
    split
    · exact NF.nil
    split
    · exact checkWaiting_nf _ alive
    split
    · exact NF.nil
    exact NF.append (recoverFromQuorum_nf _ alive m.x) (checkWaiting_nf _ alive)

/-! ## The fast path -/

/-- What `hPreAcceptReply` (reply `m`) checked before logging `fastCommit x v`. -/
def FastCase (τ : RState C) (m : PreAcceptReply) (x : InstId) (v : Val C) : Prop :=
  x = m.x ∧ ∃ r lb, τ.inst m.x = some r ∧ r.lb = some lb ∧ isPreAccepted r.status = true ∧
    isPreAccepted lb.status = true ∧ m.ballot = lb.lastTriedBallot ∧ lb.allEqual = true ∧
    m.seq = r.initSeq ∧ m.deps = r.initDeps.getD [] ∧ fastQuorumReplies ≤ lb.preAcceptOKs + 1 ∧
    v = ⟨lb.cmds.getD [], r.initSeq, r.initDeps.getD []⟩

theorem pa_of_ne {s : Nat} (h : ¬(s ≠ stPREACCEPTED ∧ s ≠ stPREACCEPTED_EQ)) :
    isPreAccepted s = true := by
  unfold isPreAccepted
  by_cases h1 : s = stPREACCEPTED
  · simp [h1]
  · have h2 : s = stPREACCEPTED_EQ := Decidable.of_not_not (fun h2 => h ⟨h1, h2⟩)
    simp [h2]

theorem hPreAcceptReply_fast (τ : RState C) (alive : Nat → Bool) (m : PreAcceptReply)
    (x : InstId) (v : Val C) (ho : Out.ev (.fastCommit x v) ∈ (hPreAcceptReply τ alive m).2) :
    FastCase τ m x v := by
  revert ho
  unfold hPreAcceptReply
  split
  · intro ho; cases ho
  · rename_i r hr
    split
    · intro ho; cases ho
    · rename_i lb hlb
      dsimp only
      split
      · intro ho; cases ho
      split
      · intro ho; cases ho
      split
      · intro ho; cases ho
      rename_i hg3
      split
      · intro ho; cases ho
      rename_i hg4
      split
      · intro ho; cases ho
      rename_i hg5
      split
      · rename_i hg6
        intro ho
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with (((ho | ho) | ho) | ho) | ho
        · cases ho
        · simp only [Out.ev.injEq, Ev.fastCommit.injEq] at ho
          obtain ⟨rfl, rfl⟩ := ho
          obtain ⟨hae, hok⟩ := hg6
          simp only [Bool.and_eq_true, beq_iff_eq, sameDeps] at hae
          obtain ⟨he0, hs1, hd1⟩ := hae
          have hpa : isPreAccepted r.status = true := by
            revert hg3; cases isPreAccepted r.status <;> simp
          exact ⟨rfl, r, lb, hr, hlb, hpa, pa_of_ne hg5, Decidable.of_not_not hg4, he0, hs1, hd1,
            hok, rfl⟩
        · exact absurd ho (NF.not_mem (committedHere_nf _ _) _ _)
        · exact absurd ho (NF.not_mem (checkWaiting_nf _ _) _ _)
        · exact absurd ho (NF.not_mem (nf_sendAll _ _) _ _)
      split
      · intro ho
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ho | ho
        · cases ho
        · exact absurd ho (NF.not_mem (nf_sendAll _ _) _ _)
      · intro ho; cases ho

/-! ## The invariant -/

/-- **A-fastQ** for a fast commit of `v` for `x`. -/
def FastQ (S : Sys C) (x : InstId) (v : Val C) : Prop :=
  (x.q, Ev.preAccepted x (x.q : Int) v.cmds v.seq v.deps v) ∈ S.evs ∧
  ∃ P : List Nat, P.Nodup ∧ fastQuorumReplies ≤ P.length ∧
    ∀ p ∈ P, p ≠ x.q ∧ ∃ s d, (p, Ev.preAccepted x (x.q : Int) v.cmds s d v) ∈ S.evs

def FQInv (S : Sys C) : Prop := ∀ x v, fastCommitted S x v → FastQ S x v

theorem FastQ.mono {S S' : Sys C} {x : InstId} {v : Val C} (h : FastQ S x v)
    (he : ∀ a ∈ S.evs, a ∈ S'.evs) : FastQ S' x v := by
  obtain ⟨h1, P, h2, h3, h4⟩ := h
  refine ⟨he _ h1, P, h2, h3, fun p hp => ?_⟩
  obtain ⟨a1, s, d, a2⟩ := h4 p hp
  exact ⟨a1, s, d, he _ a2⟩

theorem FQInv.apply {S T : Sys C} (hI : FQInv S) (hTe : T.evs = S.evs) (i : Nat) (σ : RState C)
    (os : List (Out C))
    (hk : ∀ x v, Out.ev (.fastCommit x v) ∈ os → i = x.q → FastQ (T.apply i σ os) x v) :
    FQInv (T.apply i σ os) := by
  have lift : ∀ a ∈ S.evs, a ∈ (T.apply i σ os).evs := fun a h => by
    simp only [Sys.apply_evs]; exact List.mem_append_left _ (hTe ▸ h)
  intro x v h
  unfold fastCommitted evAt at h
  rcases mem_apply_evs.mp h with h0 | ⟨hi, ho⟩
  · rw [hTe] at h0; exact (hI x v h0).mono lift
  · exact hk x v ho hi.symm

theorem FQInv.apply_nf {S T : Sys C} (hI : FQInv S) (hTe : T.evs = S.evs) (i : Nat)
    (σ : RState C) (os : List (Out C)) (hn : NF os) : FQInv (T.apply i σ os) :=
  hI.apply hTe i σ os (fun x v ho _ => absurd ho (hn.not_mem x v))

/-- The fast-path step: the delivered PreAcceptOK `a` (from `fr` to `to`) completes a fast
quorum. -/
theorem fast_new {S : Sys C} (hR : Reachable S) {fr to : Nat} {a : PreAcceptReply}
    (hhead : Msg.preAcceptReply a ∈ S.net fr to) {x : InstId} {v : Val C}
    (hc : FastCase (S.rs to) a x v) : FastQ S x v := by
  obtain ⟨rfl, r, lb, hr, hl, hpaR, hpaL, hab, hae, hs1, hd1, hok, rfl⟩ := hc
  obtain ⟨g1, g2, c, s0, d0, g3, g4, L, g5, g6, g7, g8, g9⟩ :=
    lbPA_reachable S hR to a.x r lb hr hl hpaL
  subst g2
  obtain ⟨-, hiS, hiD⟩ := pa_triple hR hr hpaR g3
  have hsentA : (fr, a.x.q, Msg.preAcceptReply a) ∈ S.sent :=
    (ballotInv_reachable S hR).net fr a.x.q _ hhead
  have hfrto : fr ≠ a.x.q := (no_self_sends S hR _ _ _ hsentA).1
  obtain ⟨cf, sf, df, hef⟩ := (LbPA.paInv_reachable S hR).msg fr a.x.q a hsentA
  have hpx : LbPA.isPARx (C := C) a.x (Msg.preAcceptReply a) = true := by simp [LbPA.isPARx]
  have hnew : fr ∉ L.map (·.1) := by
    intro hm
    obtain ⟨pa, hpa, hpe⟩ := List.mem_map.mp hm
    obtain ⟨-, -, -, -, a4, -⟩ := g7 pa hpa
    have := a4 _ (hpe ▸ hhead)
    rw [hpx] at this; cases this
  have hv : (⟨lb.cmds.getD [], r.initSeq, r.initDeps.getD []⟩ : Val C) = ⟨c, s0, d0⟩ := by
    rw [g4, hiS, hiD]; rfl
  rw [hv]
  -- the repliers' payloads are the coordinator's
  have hpay : ∀ p c' s d w, (p, Ev.preAccepted a.x (a.x.q : Int) c' s d w) ∈ S.evs → c' = c :=
    fun p c' s d w he => (initUnique_reachable S hR p a.x.q a.x c' c s s0 d d0
      (Or.inl ⟨w, _, he⟩) (Or.inl ⟨_, _, g3⟩)).1
  refine ⟨g3, (L ++ [(fr, a)]).map (·.1), ?_, ?_, fun p hp => ?_⟩
  · rw [List.map_append]
    exact (List.perm_append_singleton _ _).nodup_iff.mpr (List.nodup_cons.mpr ⟨hnew, g6⟩)
  · simp only [List.length_map, List.length_append, List.length_singleton, g5]; exact hok
  · obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp hp
    rcases List.mem_append.mp hpa with hpa | hpa
    · obtain ⟨a1, -, -, -, -, c', s, d, he⟩ := g7 pa hpa
      obtain ⟨e1, e2⟩ := g9 hae pa hpa
      have := hpay _ _ _ _ _ he
      subst this
      rw [e1, e2] at he
      exact ⟨a1, s, d, he⟩
    · simp only [List.mem_singleton] at hpa; subst hpa
      rw [hab, g1] at hef
      have := hpay _ _ _ _ _ hef
      subst this
      have e1 : a.seq = s0 := hs1.trans hiS
      have e2 : a.deps = d0 := by rw [hd1, hiD]; rfl
      rw [e1, e2] at hef
      exact ⟨hfrto, sf, df, hef⟩

theorem fqInv_step {S S' : Sys C} (hR : Reachable S) (hI : FQInv S) (hs : Step S S') :
    FQInv S' := by
  cases hs with
  | propose i alive props _ _ _ => exact hI.apply_nf rfl i _ _ (hPropose_nf (S.rs i) alive props)
  | deliver fr to alive m rest _ hnet =>
    have hhead : m ∈ S.net fr to := by rw [hnet]; exact List.mem_cons_self ..
    refine hI.apply (T := ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C)) rfl to
      _ _ ?_
    show ∀ x v, Out.ev (.fastCommit x v) ∈ (hMsg (S.rs to) alive m).2 → to = x.q → FastQ _ x v
    have nf : NF (hMsg (S.rs to) alive m).2 → ∀ x v, Out.ev (.fastCommit x v) ∈
        (hMsg (S.rs to) alive m).2 → to = x.q →
        FastQ ((({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C)).apply to
          (hMsg (S.rs to) alive m).1 (hMsg (S.rs to) alive m).2) x v :=
      fun hn x v ho _ => absurd ho (hn.not_mem x v)
    cases m with
    | prepare pm => exact nf (hPrepare_nf _ pm)
    | prepareReply pm => exact nf (hPrepareReply_nf _ alive pm)
    | preAccept pm => exact nf (hPreAccept_nf _ pm)
    | preAcceptReply pm =>
      intro x v ho _
      refine (fast_new hR hhead (hPreAcceptReply_fast _ alive pm x v ho)).mono (fun a h => ?_)
      simp only [Sys.apply_evs]; exact List.mem_append_left _ h
    | accept am => exact nf (hAccept_nf _ am)
    | acceptReply am => exact nf (hAcceptReply_nf _ alive am)
    | commit am => exact nf (hCommit_nf _ alive am)
    | validate am => exact nf (hValidate_nf _ am)
    | validateOK vm => exact nf (hValidateOK_nf _ alive vm)
    | waiting w => exact nf (hWaiting_nf _ alive w)
  | lose fr to m rest _ => exact hI
  | recover i alive x _ _ _ => exact hI.apply_nf rfl i _ _ (hRecover_nf (S.rs i) alive x)
  | beLeader i _ => exact hI

theorem fqInv_init (t : Bool) : FQInv (Sys.init (C := C) t) :=
  fun x v h => by simp [fastCommitted, evAt, Sys.init] at h

theorem fqInv_reachable : ∀ S : Sys C, Reachable S → FQInv S :=
  reachable_induction _ fqInv_init (fun _ _ hR hI hs => fqInv_step hR hI hs)

/-- **A-fastQ** (plan §11.2): a fast commit of `v` for `x` ⇒ `x.q` pre-accepted `x` at the initial
ballot reporting `v` with initial attributes `(v.seq, v.deps)`, and `n - e - 1` distinct replicas
`≠ x.q` pre-accepted `x` at the initial ballot reporting `v`. -/
theorem fastQ_reachable (S : Sys C) (hR : Reachable S) (x : InstId) (v : Val C)
    (h : fastCommitted S x v) :
    (x.q, Ev.preAccepted x (x.q : Int) v.cmds v.seq v.deps v) ∈ S.evs ∧
    ∃ P : List Nat, P.Nodup ∧ fastQuorumReplies ≤ P.length ∧
      ∀ p ∈ P, p ≠ x.q ∧ ∃ s d, (p, Ev.preAccepted x (x.q : Int) v.cmds s d v) ∈ S.evs :=
  fqInv_reachable S hR x v h

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
