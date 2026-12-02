/-
The initial system satisfies the invariant (`inv_init`, M1 of
notes/epaxos-optimized-quorum-plan.md): no message, no event, no instance.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.InvDefs

@[expose] public section

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

theorem inv_init (thrifty : Bool) : Inv (Sys.init (C := C) thrifty) where
  agreement := by
    intro x b b' v v' h; simp [commitIssued, sentMsg, evAt, Sys.init] at h
  visibility := by
    intro x x' b b' v v' _ h; simp [commitIssued, sentMsg, evAt, Sys.init] at h
  preAcceptOnce := by intro p x; simp [Sys.init]
  stableDecided := by intro p x b v h; simp [evAt, Sys.init] at h
  abalDecided := by intro p x r h; simp [Sys.init, RState.init] at h
  keepsPayload := by
    intro p x c s d h; simp [preAcc, validatedBy, evAt, Sys.init] at h
  initUnique := by
    intro p p' x c c' s s' d d' h; simp [preAcc, validatedBy, evAt, Sys.init] at h
  regCovers := by
    intro p x c s d h; simp [preAcc, validatedBy, evAt, Sys.init] at h
  fastSeen := by intro x v Q b h; simp [fastCommitted, evAt, Sys.init] at h
  preAcceptsCover := by
    intro p x x' c c' s s' d d' v v' _ h; simp [preAcc, evAt, Sys.init] at h
  chosenSafe := by
    intro x b v ⟨Q, _, hQ, hp⟩
    cases Q with
    | nil =>
      have : 1 ≤ slowQuorum := by unfold slowQuorum; ep_n; omega
      simp at hQ; omega
    | cons p _ => have := hp p (by simp); simp [evAt, Sys.init] at this
  fastSafe := by intro x v h; simp [fastCommitted, evAt, Sys.init] at h
  decidedOrigin := by
    intro x b v h; simp [acceptIssued, commitIssued, sentMsg, evAt, Sys.init] at h
  validateFinds := by
    intro p x y b c s D inv c' s' D' i j _ _ h; simp [Sys.init] at h
  waitingExcludesFast := by
    intro x x' c c' s s' d d' k p _ h; simp [initOf, preAcc, evAt, Sys.init] at h
  ackSound := by intro fr to x b h; simp [Sys.init] at h
  stateRecorded := by intro p x r h; simp [Sys.init, RState.init] at h
  ownRowFresh := by intro p i _ _; simp [Sys.init, RState.init]
  ballotsOwned := by intro p x b v h; simp [evAt, Sys.init] at h

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
