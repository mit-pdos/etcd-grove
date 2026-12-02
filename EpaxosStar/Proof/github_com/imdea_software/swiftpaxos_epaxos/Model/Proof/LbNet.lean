/-
A-lb, the ACCEPTED phase's counting, part 1 (notes/epaxos-optimized-quorum-plan.md §11.2): the stream
facts the count of AcceptOKs rests on.

* `NetSub`: every stream `net fr to` is a sublist of what `fr` sent `to` (`stream S fr to`).
* `PeerInv`: every replica's `peerOrder` has no duplicates (a rotation of `range n`), so a broadcast's
  recipients are distinct (`bcastTo_nodup`).
* `AccOnce`: a replica sends at most one Accept `(x, b)` to each peer (`stream` count `≤ 1`). The new
  Accepts of a block are at pairs not `Held` at its start (One's `Held`: an earlier Accept `(x, b)`
  leaves the bookkeeping at status ≥ ACCEPTED at `b`, and an Accept is sent only from one below
  ACCEPTED), each to distinct recipients; per block `SKBu U σ p`, the `LbFlag.lean` traversal with
  Accepts in place of Commits.
* `AokTok`: the AcceptOKs `(x, b)` that `p` sent `l`, plus the Accepts `(x, b' ≥ b)` still in
  `net l p`, are at most the Accepts `(x, b' ≥ b)` that `l` sent `p` (`hAccept` answers an Accept
  `(x, b')` from its sender with an AcceptOK at its promise `≤ b'`, and nothing else sends one).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.LbFlag

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

namespace LbCnt

open LbFl _root_.Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.One

/-! ## Streams -/

/-- What `fr` sent `to`, in order. -/
def stream (S : Sys C) (fr to : Nat) : List (Msg C) :=
  S.sent.filterMap (fun t => if t.1 = fr ∧ t.2.1 = to then some t.2.2 else none)

theorem fm_stream (os : List (Out C)) (i fr to : Nat) :
    (os.filterMap (fun o => (Out.sendOf o).map (fun tm => (i, tm.1, tm.2)))).filterMap
      (fun t => if t.1 = fr ∧ t.2.1 = to then some t.2.2 else none) =
    (if fr = i then os.filterMap (Out.sendTo to) else []) := by
  induction os with
  | nil => split <;> rfl
  | cons o os ih =>
    cases o with
    | send q m =>
      show List.filterMap _ ((i, q, m) :: List.filterMap _ os) = _
      rw [List.filterMap_cons, ih]
      by_cases h1 : fr = i
      · subst h1
        by_cases h2 : q = to
        · subst h2; simp [Out.sendTo]
        · simp [h2, Out.sendTo]
      · simp [h1, Ne.symm h1]
    | repropose p =>
      show List.filterMap _ (List.filterMap _ os) = _
      rw [ih]
      by_cases h1 : fr = i <;> simp [h1, List.filterMap_cons, Out.sendTo]
    | ev e =>
      show List.filterMap _ (List.filterMap _ os) = _
      rw [ih]
      by_cases h1 : fr = i <;> simp [h1, List.filterMap_cons, Out.sendTo]

theorem stream_apply (S : Sys C) (i : Nat) (σ : RState C) (os : List (Out C)) (fr to : Nat) :
    stream (S.apply i σ os) fr to =
      stream S fr to ++ (if fr = i then os.filterMap (Out.sendTo to) else []) := by
  unfold stream
  rw [Sys.apply_sent, List.filterMap_append, fm_stream]

theorem mem_stream {S : Sys C} {fr to : Nat} {m : Msg C} :
    m ∈ stream S fr to ↔ (fr, to, m) ∈ S.sent := by
  unfold stream
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b, c⟩, h, he⟩
    dsimp only at he
    split at he
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc; cases he; exact h
    · cases he
  · intro h; exact ⟨(fr, to, m), h, by simp⟩

/-- Every stream is a sublist of what its source sent its destination. -/
def NetSub (S : Sys C) : Prop := ∀ fr to, List.Sublist (S.net fr to) (stream S fr to)

theorem NetSub.apply {S S1 : Sys C} (hI : NetSub S) (hsent : S1.sent = S.sent)
    (hnet : ∀ fr to, List.Sublist (S1.net fr to) (S.net fr to)) (i : Nat) (σ : RState C)
    (os : List (Out C)) : NetSub (S1.apply i σ os) := by
  intro fr to
  rw [Sys.apply_net, stream_apply]
  have hs : stream S1 fr to = stream S fr to := by unfold stream; rw [hsent]
  rw [hs]
  exact ((hnet fr to).trans (hI fr to)).append (List.Sublist.refl _)

theorem netSub_step {S S' : Sys C} (hI : NetSub S) (hs : Step S S') : NetSub S' := by
  cases hs with
  | propose i alive props _ _ _ => exact hI.apply rfl (fun _ _ => List.Sublist.refl _) i _ _
  | deliver fr to alive m rest _ hnet =>
    exact NetSub.apply (S1 := { S with net := upd S.net fr (upd (S.net fr) to rest) }) hI rfl
      (LbPA.net_shrink_sub S fr to m rest hnet) to _ _
  | lose fr to m rest hnet =>
    intro a b
    exact (LbPA.net_shrink_sub S fr to m rest hnet a b).trans (hI a b)
  | recover i alive x _ _ _ => exact hI.apply rfl (fun _ _ => List.Sublist.refl _) i _ _
  | beLeader i _ => exact hI

theorem netSub_init (t : Bool) : NetSub (Sys.init (C := C) t) :=
  fun _ _ => by simp [Sys.init]

theorem netSub_reachable : ∀ S : Sys C, Reachable S → NetSub S :=
  reachable_induction _ netSub_init (fun _ _ _ hI hs => netSub_step hI hs)

/-! ## Peer orders -/

theorem rot_inj {n a j1 j2 : Nat} (h1 : j1 < n) (h2 : j2 < n) (h : (a + j1) % n = (a + j2) % n) :
    j1 = j2 := by
  rcases Nat.le_total j1 j2 with hle | hle
  · have := Nat.sub_mod_eq_zero_of_mod_eq h.symm
    rw [show a + j2 - (a + j1) = j2 - j1 by omega, Nat.mod_eq_of_lt (by omega)] at this
    omega
  · have := Nat.sub_mod_eq_zero_of_mod_eq h
    rw [show a + j1 - (a + j2) = j1 - j2 by omega, Nat.mod_eq_of_lt (by omega)] at this
    omega

theorem init_peerOrder_nodup (i : Nat) :
    ((List.range nR).map (fun j => (i + 1 + j) % nR)).Nodup := by
  refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun h1 h2 hne h => hne ?_)
    List.nodup_range)
  exact rot_inj (List.mem_range.mp h1) (List.mem_range.mp h2) h

/-- Every replica's peer order has no duplicates. -/
def PeerInv (S : Sys C) : Prop := ∀ i, (S.rs i).peerOrder.Nodup

theorem PeerInv.apply {S S1 : Sys C} (hI : PeerInv S) (hrs : S1.rs = S.rs) (i : Nat)
    (σ : RState C) (os : List (Out C)) (hm : Mono (S.rs i) σ) : PeerInv (S1.apply i σ os) := by
  intro j
  simp only [Sys.apply_rs, upd_apply, hrs]
  split
  · rename_i h; subst h; rw [hm.peerOrder]; exact hI j
  · exact hI j

theorem peerInv_step {S S' : Sys C} (hI : PeerInv S) (hs : Step S S') : PeerInv S' := by
  cases hs with
  | propose i alive props _ _ _ => exact hI.apply rfl i _ _ ((Mono.refl _).hPropose alive props)
  | deliver fr to alive m rest _ _ =>
    exact PeerInv.apply (S1 := { S with net := upd S.net fr (upd (S.net fr) to rest) }) hI rfl to _ _
      ((Mono.refl _).hMsg alive m)
  | lose fr to m rest _ => exact hI
  | recover i alive x _ _ _ => exact hI.apply rfl i _ _ ((Mono.refl _).hRecover alive x)
  | beLeader i _ =>
    intro j
    show (upd S.rs i { S.rs i with isLeader := true } j).peerOrder.Nodup
    rw [upd_apply]; split
    · rename_i h; subst h; exact hI j
    · exact hI j

theorem peerInv_init (t : Bool) : PeerInv (Sys.init (C := C) t) :=
  fun i => init_peerOrder_nodup i

theorem peerInv_reachable : ∀ S : Sys C, Reachable S → PeerInv S :=
  reachable_induction _ peerInv_init (fun _ _ _ hI hs => peerInv_step hI hs)

theorem bcastTo_nodup {σ : RState C} (h : σ.peerOrder.Nodup) (alive : Nat → Bool) (need : Nat) :
    (bcastTo σ alive need).Nodup := by
  unfold bcastTo
  exact List.Sublist.nodup (List.take_sublist _ _)
    (List.Pairwise.filter _ (List.Sublist.nodup (List.take_sublist _ _) h))

/-! ## Accept sends -/

/-- The pair of an Accept an output sends. -/
def aOf : Out C → Option (InstId × Int)
  | .send _ (.accept a) => some (a.x, a.ballot)
  | _ => none

def apairs (os : List (Out C)) : List (InstId × Int) := os.filterMap aOf

/-- An Accept for `(x, b)`. -/
def isAccXB (x : InstId) (b : Int) : Msg C → Bool
  | .accept a => decide (a.x = x ∧ a.ballot = b)
  | _ => false

/-- An output that sends no AcceptOK. -/
def NoAOK (o : Out C) : Prop := ∀ q a, o ≠ .send q (.acceptReply a)

/-- An output that sends neither an Accept nor an AcceptOK. -/
structure QO (o : Out C) : Prop where
  acc : aOf o = none
  aok : NoAOK o

theorem apairs_append (o1 o2 : List (Out C)) : apairs (o1 ++ o2) = apairs o1 ++ apairs o2 := by
  simp [apairs, List.filterMap_append]

theorem mem_apairs {os : List (Out C)} {e : InstId × Int} :
    e ∈ apairs os ↔ ∃ o ∈ os, aOf o = some e := List.mem_filterMap

theorem apairs_q {os : List (Out C)} (h : ∀ o ∈ os, QO o) : apairs os = [] :=
  List.filterMap_eq_nil_iff.mpr (fun o ho => (h o ho).acc)

/-- A counted Accept to `q` for `(x, b)` is a pair of the outputs. -/
theorem ap_of_count {os : List (Out C)} {q : Nat} {x : InstId} {b : Int}
    (h : 0 < (os.filterMap (Out.sendTo q)).countP (isAccXB x b)) : (x, b) ∈ apairs os := by
  obtain ⟨m, hm, hx⟩ := List.countP_pos_iff.mp h
  obtain ⟨o, ho, he⟩ := List.mem_filterMap.mp hm
  cases o with
  | send t m' =>
    simp only [Out.sendTo] at he
    split at he
    · cases he
      cases m with
      | accept a =>
        simp only [isAccXB, decide_eq_true_eq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact mem_apairs.mpr ⟨_, ho, rfl⟩
      | _ => simp [isAccXB] at hx
    · cases he
  | _ => simp [Out.sendTo] at he

theorem count_zero_of {os : List (Out C)} {q : Nat} {x : InstId} {b : Int}
    (h : (x, b) ∉ apairs os) : (os.filterMap (Out.sendTo q)).countP (isAccXB x b) = 0 := by
  by_cases h0 : (os.filterMap (Out.sendTo q)).countP (isAccXB x b) = 0
  · exact h0
  · exact absurd (ap_of_count (Nat.pos_of_ne_zero h0)) h

theorem count_q {os : List (Out C)} (h : ∀ o ∈ os, QO o) (q : Nat) (x : InstId) (b : Int) :
    (os.filterMap (Out.sendTo q)).countP (isAccXB x b) = 0 :=
  count_zero_of (by rw [apairs_q h]; simp)

/-- The new Accepts of `os` are at pairs not in `E`, at most one per recipient and pair. -/
def AccNew (E : List (InstId × Int)) (os : List (Out C)) : Prop :=
  (∀ e ∈ apairs os, e ∉ E) ∧ ∀ q x b, (os.filterMap (Out.sendTo q)).countP (isAccXB x b) ≤ 1

theorem accNew_q {E : List (InstId × Int)} {os : List (Out C)} (h : ∀ o ∈ os, QO o) :
    AccNew E os := by
  refine ⟨fun e he => (by rw [apairs_q h] at he; cases he), fun q x b => ?_⟩
  rw [count_q h]; exact Nat.zero_le _

theorem AccNew.append {E : List (InstId × Int)} {o1 o2 : List (Out C)} (h1 : AccNew E o1)
    (h2 : AccNew (E ++ apairs o1) o2) : AccNew E (o1 ++ o2) := by
  refine ⟨fun e he hE => ?_, fun q x b => ?_⟩
  · rw [apairs_append] at he
    rcases List.mem_append.mp he with he | he
    · exact h1.1 e he hE
    · exact h2.1 e he (List.mem_append_left _ hE)
  · rw [List.filterMap_append, List.countP_append]
    by_cases hc : (o2.filterMap (Out.sendTo q)).countP (isAccXB x b) = 0
    · rw [hc]; exact h1.2 q x b
    · have hx := ap_of_count (Nat.pos_of_ne_zero hc)
      have hn : (x, b) ∉ apairs o1 := fun h => h2.1 _ hx (List.mem_append_right _ h)
      rw [count_zero_of hn]; simpa using h2.2 q x b

theorem accNew_qpre {E : List (InstId × Int)} {l os : List (Out C)} (hl : ∀ o ∈ l, QO o)
    (h : AccNew E os) : AccNew E (l ++ os) :=
  (accNew_q hl).append (by rw [apairs_q hl, List.append_nil]; exact h)

theorem accNew_qpost {E : List (InstId × Int)} {l os : List (Out C)} (hl : ∀ o ∈ l, QO o)
    (h : AccNew E os) : AccNew E (os ++ l) :=
  h.append (accNew_q hl)

/-! ## Blocks -/

/-- From `σ` to `p` under `U`: `Mono`, no AcceptOK sent, and for every `HSt E σ` (with distinct
peers), the block's Accepts are new to `E` and its pairs are held at its end. -/
def SKBu (U : Prop) (σ : RState C) (p : RState C × List (Out C)) : Prop :=
  Mono σ p.1 ∧ (∀ o ∈ p.2, NoAOK o) ∧
    ∀ E, HSt E σ → σ.peerOrder.Nodup → U → AccNew E p.2 ∧ HSt (E ++ apairs p.2) p.1

abbrev SKB (σ : RState C) (p : RState C × List (Out C)) : Prop := SKBu True σ p

theorem q_ev (e : Ev C) : QO (.ev e) := ⟨rfl, fun _ _ h => by cases h⟩
theorem q_rep (p : Proposal C) : QO (.repropose p) := ⟨rfl, fun _ _ h => by cases h⟩
theorem q_send {q : Nat} {m : Msg C} (h1 : ∀ a, m ≠ .accept a) (h2 : ∀ a, m ≠ .acceptReply a) :
    QO (.send q m) := by
  refine ⟨?_, fun q' a h => h2 a (Out.send.inj h).2⟩
  cases m <;> first | rfl | exact absurd rfl (h1 _)
theorem q_sendAll {to : List Nat} {m : Msg C} (h1 : ∀ a, m ≠ .accept a)
    (h2 : ∀ a, m ≠ .acceptReply a) : ∀ o ∈ sendAll to m, QO o := by
  intro o ho
  obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho
  exact q_send h1 h2
theorem q_bcastCommitOf (σ : RState C) (alive : Nat → Bool) (x : InstId) (lb : LbRec C) :
    ∀ o ∈ bcastCommitOf σ alive x lb, QO o := by
  unfold bcastCommitOf; exact q_sendAll (fun _ h => by cases h) (fun _ h => by cases h)

/-- Show an output list Accept- and AcceptOK-free (split over `++` and `::`). -/
macro "q_tac" : tactic => `(tactic| (
  simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, and_true]
  repeat' apply And.intro
  all_goals first
    | exact q_ev _
    | exact q_send (fun _ h => by cases h) (fun _ h => by cases h)
    | exact q_sendAll (fun _ h => by cases h) (fun _ h => by cases h)
    | exact q_bcastCommitOf _ _ _ _
    | (intro _ h; cases h)
    | skip))

namespace SKBu

variable {U U' : Prop} {τ σ σ' σ1 σ2 : RState C} {os o1 o2 l : List (Out C)}

theorem ofOKBu {p : RState C × List (Out C)} (h : OKBu U σ p) (hm : Mono σ p.1)
    (hq : ∀ o ∈ p.2, QO o) : SKBu U σ p := by
  refine ⟨hm, fun o ho => (hq o ho).aok, fun E hE _ hu => ⟨accNew_q hq, ?_⟩⟩
  rw [apairs_q hq, List.append_nil]
  exact hst_of ((h.1 _ (ost_of hE) hu).sub (fun e he => List.mem_append_left _ he))

theorem nil (hm : Mono σ σ') (hs : ∀ E, HSt E σ → U → HSt E σ') : SKBu U σ (σ', []) :=
  ⟨hm, (fun _ h => by cases h), fun E h _ hu => ⟨accNew_q (fun _ h => by cases h), by
    simp only [apairs, List.filterMap_nil, List.append_nil]; exact hs E h hu⟩⟩

theorem of (hm : Mono τ σ) (hs : ∀ E, HSt E τ → U → HSt E σ ∧ U') {p : RState C × List (Out C)}
    (h : SKBu U' σ p) : SKBu U τ p :=
  ⟨hm.trans h.1, h.2.1, fun E he hp hu =>
    h.2.2 E (hs E he hu).1 (by rw [hm.peerOrder]; exact hp) (hs E he hu).2⟩

theorem ofT (hm : Mono τ σ) (hs : ∀ E, HSt E τ → U → HSt E σ) {p : RState C × List (Out C)}
    (h : SKB σ p) : SKBu U τ p :=
  of hm (fun E he hu => ⟨hs E he hu, trivial⟩) h

theorem mono (hU : U → U') {p : RState C × List (Out C)} (h : SKBu U' σ p) : SKBu U σ p :=
  ⟨h.1, h.2.1, fun E he hp hu => h.2.2 E he hp (hU hu)⟩

theorem seq (h1 : SKBu U τ (σ1, o1)) (h2 : SKB σ1 (σ2, o2)) : SKBu U τ (σ2, o1 ++ o2) := by
  refine ⟨h1.1.trans h2.1, fun o ho => (List.mem_append.mp ho).elim (h1.2.1 o) (h2.2.1 o),
    fun E he hp hu => ?_⟩
  obtain ⟨a1, s1⟩ := h1.2.2 E he hp hu
  have hp1 : σ1.peerOrder.Nodup := by rw [h1.1.peerOrder]; exact hp
  obtain ⟨a2, s2⟩ := h2.2.2 _ s1 hp1 trivial
  refine ⟨a1.append a2, ?_⟩
  show HSt (E ++ apairs (o1 ++ o2)) σ2
  rw [apairs_append, ← List.append_assoc]; exact s2

theorem pre (hl : ∀ o ∈ l, QO o) (h : SKBu U τ (σ, os)) : SKBu U τ (σ, l ++ os) := by
  refine ⟨h.1, fun o ho => (List.mem_append.mp ho).elim (fun h' => (hl o h').aok) (h.2.1 o),
    fun E he hp hu => ?_⟩
  obtain ⟨a, s⟩ := h.2.2 E he hp hu
  refine ⟨accNew_qpre hl a, ?_⟩
  show HSt (E ++ apairs (l ++ os)) σ
  rw [apairs_append, apairs_q hl, List.nil_append]; exact s

theorem post (hl : ∀ o ∈ l, QO o) (h : SKBu U τ (σ, os)) : SKBu U τ (σ, os ++ l) := by
  refine ⟨h.1, fun o ho => (List.mem_append.mp ho).elim (h.2.1 o) (fun h' => (hl o h').aok),
    fun E he hp hu => ?_⟩
  obtain ⟨a, s⟩ := h.2.2 E he hp hu
  refine ⟨accNew_qpost hl a, ?_⟩
  show HSt (E ++ apairs (os ++ l)) σ
  rw [apairs_append, apairs_q hl, List.append_nil]; exact s

end SKBu

/-! ## The building blocks -/

theorem committedHere_q (σ : RState C) (x : InstId) : ∀ o ∈ (committedHere σ x).2, QO o := by
  unfold committedHere
  repeat' split
  all_goals intro o ho
  all_goals first
    | (cases ho; done)
    | skip
  simp only [List.mem_map] at ho
  obtain ⟨p, _, rfl⟩ := ho
  exact q_rep p

theorem sendAll_count {to : List Nat} (hn : to.Nodup) (m : Msg C) (q : Nat) (f : Msg C → Bool) :
    ((sendAll to m).filterMap (Out.sendTo q)).countP f ≤ 1 := by
  refine Nat.le_trans List.countP_le_length ?_
  have : ((sendAll to m).filterMap (Out.sendTo q)).length = to.count q := by
    unfold sendAll
    induction to with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.filterMap_cons, Out.sendTo, List.count_cons]
      rw [← ih (List.nodup_cons.mp hn).2]
      by_cases h : a = q
      · subst h; simp
      · simp [h]
  rw [this]
  exact List.nodup_iff_count.mp hn q

@[simp] theorem peer_setInst (σ : RState C) (x : InstId) (r : InstRec C) :
    (σ.setInst x r).peerOrder = σ.peerOrder := rfl
@[simp] theorem peer_updateConflicts (σ : RState C) (cmds : List C) (x : InstId) (seq : Int) :
    (updateConflicts σ cmds x seq).peerOrder = σ.peerOrder := rfl
@[simp] theorem peer_bumpCrt (σ : RState C) (q : Nat) (n : Int) :
    (σ.bumpCrt q n).peerOrder = σ.peerOrder := by unfold RState.bumpCrt; split <;> rfl
@[simp] theorem peer_bumpRecv (σ : RState C) (b : Int) :
    (σ.bumpRecv b).peerOrder = σ.peerOrder := by unfold RState.bumpRecv; split <;> rfl

/-- An acceptance's broadcast from its write `σ'`, after Accept-free outputs `pre`. -/
theorem acc_core {σ' : RState C} {E : List (InstId × Int)} {x : InstId} {β : Int}
    (alive : Nat → Bool) (lbB : LbRec C) (hb : lbB.lastTriedBallot = β) (hnE : (x, β) ∉ E)
    (hp : σ'.peerOrder.Nodup) (pre : List (Out C)) (hpre : ∀ o ∈ pre, QO o)
    (hS : HSt (E ++ [(x, β)]) σ') :
    AccNew E (pre ++ bcastAcceptOf σ' alive x lbB) ∧
      HSt (E ++ apairs (pre ++ bcastAcceptOf σ' alive x lbB)) σ' := by
  have hap : ∀ e ∈ apairs (pre ++ bcastAcceptOf σ' alive x lbB), e = (x, β) := by
    intro e he
    rw [apairs_append, apairs_q hpre, List.nil_append] at he
    obtain ⟨o, ho, hc⟩ := mem_apairs.mp he
    unfold bcastAcceptOf at ho
    obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho
    cases hc; rw [hb]
  refine ⟨⟨fun e he hE => hnE (hap e he ▸ hE), fun q y b => ?_⟩, hS.sub (fun e he => ?_)⟩
  · rw [List.filterMap_append, List.countP_append, count_q hpre, Nat.zero_add]
    unfold bcastAcceptOf
    exact sendAll_count (bcastTo_nodup hp _ _) _ q _
  · rcases List.mem_append.mp he with he | he
    · exact List.mem_append_left _ he
    · rw [hap e he]; exact List.mem_append_right _ (List.mem_singleton_self _)

theorem recoveryAccept_skbu (σ : RState C) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) (fv : Bool) :
    SKBu (Undec σ x) σ (recoveryAccept σ alive x cmds seq deps fv) := by
  refine ⟨(Mono.refl σ).recoveryAccept alive x cmds seq deps fv, ?_, ?_⟩
  · intro o ho
    unfold recoveryAccept at ho
    split at ho
    · split at ho
      · dsimp only at ho
        rcases List.mem_append.mp ho with ho | ho
        · rcases List.mem_append.mp ho with ho | ho
          · rw [List.mem_singleton] at ho; subst ho; exact (q_ev _).aok
          · split at ho
            · rw [List.mem_singleton] at ho; subst ho; exact (q_ev _).aok
            · cases ho
        · unfold bcastAcceptOf at ho
          obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho
          exact fun _ _ h => by cases h
      · cases ho
    · cases ho
  · intro E hE hp hu
    unfold recoveryAccept
    split
    · rename_i r hr
      split
      · rename_i lb hlb
        dsimp only
        have hnE : (x, lb.lastTriedBallot) ∉ E := by
          intro hm
          obtain ⟨r1, lb1, e1, e2, -, e4⟩ := hE.2 _ hm
          rw [hr] at e1; cases e1; rw [hlb] at e2; cases e2
          exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hu r lb hr hlb) (e4 rfl))
        refine acc_core alive _ (by rfl) hnE
          (by simp only [peer_updateConflicts, peer_bumpCrt, peer_setInst]; exact hp) _ ?hpre ?hS
        case hpre =>
          intro o ho
          rcases List.mem_append.mp ho with ho | ho
          · rw [List.mem_singleton] at ho; subst ho; exact q_ev _
          · split at ho
            · rw [List.mem_singleton] at ho; subst ho; exact q_ev _
            · cases ho
        case hS =>
          exact ((HSt.add (hE.setInst_lb hr hlb _ _ (by rfl) (by rfl) (fun _ => by exact Nat.le_refl _)
            (by one_flag_tac)) (held_set (by rfl) (by exact Nat.le_refl _)
            (by exact Int.le_refl _))).bumpCrt _ _).updateConflicts _ _ _
      · simp only [apairs, List.filterMap_nil, List.append_nil]
        exact ⟨accNew_q (fun _ h => by cases h), hE⟩
    · simp only [apairs, List.filterMap_nil, List.append_nil]
      exact ⟨accNew_q (fun _ h => by cases h), hE⟩

theorem recoveryCommit_q (σ : RState C) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) : ∀ o ∈ (recoveryCommit σ alive x cmds seq deps).2, QO o := by
  unfold recoveryCommit
  split
  · split
    · dsimp only
      intro o ho
      rcases List.mem_append.mp ho with ho | ho
      · rcases List.mem_append.mp ho with ho | ho
        · rw [List.mem_singleton] at ho; subst ho; exact q_ev _
        · exact committedHere_q _ _ o ho
      · exact q_bcastCommitOf _ _ _ _ o ho
    · intro o ho; cases ho
  · intro o ho; cases ho

theorem recoveryCommit_skb (σ : RState C) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) : SKB σ (recoveryCommit σ alive x cmds seq deps) :=
  SKBu.ofOKBu (recoveryCommit_okb σ alive x cmds seq deps)
    ((Mono.refl σ).recoveryCommit alive x cmds seq deps) (recoveryCommit_q σ alive x cmds seq deps)

theorem endWait_skbu (σ : RState C) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait σ alive x = some p) : SKBu (Undec σ x) σ p := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first
         | exact SKBu.ofT (Mono.refl σ) (fun _ h _ => h) (recoveryCommit_skb σ alive x _ _ _)
         | exact recoveryAccept_skbu σ alive x _ _ _ _)

theorem checkWaitingPass_skb (τ : RState C) (alive : Nat → Bool) :
    SKB τ ((checkWaitingPass τ alive).1, (checkWaitingPass τ alive).2.1) := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => SKB τ (acc.1, acc.2.1))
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
    τ.waitingRecoveries (τ, [], [], false) (SKBu.nil (Mono.refl τ) (fun _ h _ => h)) ?_
  · exact ⟨key.1.waitingRecoveries _, key.2.1, fun E h hp u =>
      ⟨(key.2.2 E h hp u).1, (key.2.2 E h hp u).2.waitingRecoveries _⟩⟩
  · intro acc iid _ hacc
    rcases acc with ⟨σ1, outs, still, pr⟩
    dsimp only at hacc ⊢
    split
    · exact hacc
    · rename_i lb hlbb
      split
      · exact hacc
      · rename_i hw
        have hw' : lb.waiting = true := by revert hw; cases lb.waiting <;> simp
        rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb2⟩
        · dsimp only
          refine ⟨hacc.1.recoveryLB_of hr, hacc.2.1, fun E h hp u => ?_⟩
          obtain ⟨a, s⟩ := hacc.2.2 E h hp u
          exact ⟨a, s.lift (fun _ h' => recoveryLB_st_of h' hr)⟩
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            have hk := endWait_skbu σ2 alive iid he
            refine ⟨(hacc.1.trans hk.1).modLb iid _,
              fun o' ho => (List.mem_append.mp ho).elim (hacc.2.1 o') (hk.2.1 o'),
              fun E h hp u => ?_⟩
            obtain ⟨a1, h1⟩ := hacc.2.2 E h hp u
            obtain ⟨r0, hr0, hl0⟩ := bind_lb_some hlbb
            have hu : Undec σ2 iid := fun r' lb' e1 e2 => by
              rw [hr0] at e1; cases e1; rw [hl0] at e2; cases e2
              rw [h1.1 _ _ _ hr0 hl0 (Or.inr (Or.inr hw'))]; decide
            have hp2 : σ2.peerOrder.Nodup := by rw [hacc.1.peerOrder]; exact hp
            obtain ⟨a2, h2⟩ := hk.2.2 _ h1 hp2 hu
            refine ⟨a1.append a2, ?_⟩
            show HSt (E ++ apairs (outs ++ o)) _
            rw [apairs_append, ← List.append_assoc]
            exact h2.modLb iid _ (OFix.keep h2.1 (fun lb => ⟨rfl, rfl, by one_flag_tac⟩))

theorem checkWaitingN_skb (alive : Nat → Bool) (k : Nat) (τ : RState C) :
    SKB τ (checkWaitingN alive k τ) := by
  induction k generalizing τ with
  | zero => exact SKBu.nil (Mono.refl τ) (fun _ h _ => h)
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact SKBu.seq (checkWaitingPass_skb τ alive) (ih _)
    · have := checkWaitingPass_skb τ alive
      first | exact this | simpa using this

theorem checkWaiting_skb (τ : RState C) (alive : Nat → Bool) : SKB τ (checkWaiting τ alive) :=
  checkWaitingN_skb alive _ τ

/-- A write `σ1`, `committedHere`, then `checkWaiting`, after Accept-free outputs `pre`. -/
theorem commit_chain_skb {U : Prop} {τ σ1 : RState C} (hm : Mono τ σ1)
    (hS : ∀ E, HSt E τ → U → HSt E σ1) (x : InstId) (alive : Nat → Bool) {pre : List (Out C)}
    (hpre : ∀ o ∈ pre, QO o ∨ o ∈ (committedHere σ1 x).2) :
    SKBu U τ ((checkWaiting (committedHere σ1 x).1 alive).1,
      pre ++ (checkWaiting (committedHere σ1 x).1 alive).2) :=
  SKBu.pre (fun o ho => (hpre o ho).elim id (committedHere_q σ1 x o))
    (SKBu.ofT (hm.committedHere x) (fun E h hu => (hS E h hu).lift (fun _ h' => committedHere_st h' x))
      (checkWaiting_skb _ alive))

theorem validateHere_q (σ : RState C) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) : ∀ o ∈ (validateHere σ x b cmds seq deps).2.2, QO o := by
  unfold validateHere
  dsimp only
  intro o ho
  rw [List.mem_singleton] at ho; subst ho; exact q_ev _

/-! ## The handlers -/

theorem hCommit_skb (τ : RState C) (alive : Nat → Bool) (m : Accept C) :
    SKB τ (hCommit τ alive m) := by
  unfold hCommit
  dsimp only
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x
  have hm0 : Mono τ (getOrDefault ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x).1 :=
    (((Mono.refl τ).bumpCrt _ _).bumpRecv _).getOrDefault _
  have h0 : ∀ E, HSt E τ → True →
      HSt E (getOrDefault ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x).1 :=
    fun E h _ => ((h.bumpCrt _ _).bumpRecv _).getOrDefault _
  split
  · exact SKBu.nil hm0 h0
  · split
    · exact SKBu.nil hm0 h0
    · refine commit_chain_skb ((hm0.setInst _ _).updateConflicts _ _ _) (fun E h u =>
        ((h0 E h u).setInst_keep h2 _ (by rfl)).updateConflicts _ _ _) m.x alive (fun o ho => ?_)
      rcases List.mem_append.mp ho with ho | ho
      · rw [List.mem_singleton] at ho; subst ho; exact Or.inl (q_ev _)
      · exact Or.inr ho

theorem hWaiting_skb (τ : RState C) (alive : Nat → Bool) (m : Waiting) :
    SKB τ (hWaiting τ alive m) := by
  unfold hWaiting
  dsimp only
  split
  · exact SKBu.nil (Mono.refl τ) (fun _ h _ => h)
  · have h2 := Mono.getOrDefault_snd_eq τ m.x
    have h3 : ∀ E, HSt E τ → True → HSt E (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      intro E h _
      split
      · exact (h.getOrDefault m.x).setInst_keep h2 _ rfl
      · exact h.getOrDefault m.x
    have hm3 : Mono τ (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      split
      · exact ((Mono.refl τ).getOrDefault _).setInst _ _
      · exact (Mono.refl τ).getOrDefault _
    exact SKBu.ofT hm3 h3 (checkWaiting_skb _ alive)

theorem hAcceptReply_skb (τ : RState C) (alive : Nat → Bool) (m : AcceptReply) :
    SKB τ (hAcceptReply τ alive m) := by
  unfold hAcceptReply
  split
  · exact SKBu.nil (Mono.refl τ) (fun _ h _ => h)
  · rename_i r hr
    split
    · exact SKBu.nil (Mono.refl τ) (fun _ h _ => h)
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have hm0 : Mono τ (τ.bumpRecv m.ballot) := (Mono.refl τ).bumpRecv _
      have h0 : ∀ E, HSt E τ → True → HSt E (τ.bumpRecv m.ballot) := fun E h _ => h.bumpRecv _
      dsimp only
      split
      · exact SKBu.nil hm0 h0
      rename_i hc1
      split
      · exact SKBu.nil hm0 h0
      split
      · exact SKBu.nil hm0 h0
      split
      · simp only [not_or, ne_eq, Decidable.not_not] at hc1
        refine commit_chain_skb (hm0.setInst _ _) (fun E h _ => (h.bumpRecv _).setInst_lb
          hr' hlb _ _ (by rfl) (by rfl) (fun _ => by exact acc_le_comm)
          (fun hf => absurd (h.1 _ _ _ hr hlb (by exact hf)) (by rw [hc1.1]; decide))) m.x alive
          (fun o ho => ?_)
        rcases List.mem_append.mp ho with ho | ho
        · rcases List.mem_append.mp ho with ho | ho
          · rw [List.mem_singleton] at ho; subst ho; exact Or.inl (q_ev _)
          · exact Or.inr ho
        · exact Or.inl (q_bcastCommitOf _ _ _ _ o ho)
      · exact SKBu.nil (hm0.setInst _ _) (fun E h _ => (h.bumpRecv _).setInst_lb hr' hlb _ _
          (by rfl) (by rfl) (fun h => by exact h) (fun hf => by exact h.1 m.x r lb hr hlb hf))

theorem hPreAcceptReply_skb (τ : RState C) (alive : Nat → Bool) (m : PreAcceptReply) :
    SKB τ (hPreAcceptReply τ alive m) := by
  unfold hPreAcceptReply
  split
  · exact SKBu.nil (Mono.refl τ) (fun _ h _ => h)
  · rename_i r hr
    split
    · exact SKBu.nil (Mono.refl τ) (fun _ h _ => h)
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have hm0 : Mono τ (τ.bumpRecv m.ballot) := (Mono.refl τ).bumpRecv _
      have h0 : ∀ E, HSt E τ → True → HSt E (τ.bumpRecv m.ballot) := fun E h _ => h.bumpRecv _
      dsimp only
      split
      · exact SKBu.nil hm0 h0
      split
      · exact SKBu.nil hm0 h0
      split
      · exact SKBu.nil hm0 h0
      split
      · exact SKBu.nil hm0 h0
      split
      · exact SKBu.nil hm0 h0
      rename_i hc5
      have hst : lb.status ≠ stNONE ∧ lb.status < stACCEPTED := by
        simp only [stPREACCEPTED, stPREACCEPTED_EQ, stNONE, stACCEPTED, ne_eq] at hc5 ⊢; omega
      split
      · refine SKBu.post (q_bcastCommitOf _ _ _ _) (commit_chain_skb (hm0.setInst _ _)
          (fun E h _ => (h.bumpRecv _).setInst_lb hr' hlb _ _ (by rfl) (by rfl)
          (fun _ => by exact acc_le_comm) (fun hf => absurd (h.1 _ _ _ hr hlb (by exact hf)) hst.1))
          m.x alive (fun o ho => ?_))
        rcases List.mem_append.mp ho with ho | ho
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl <;> exact Or.inl (q_ev _)
        · exact Or.inr ho
      split
      · refine ⟨hm0.setInst _ _, ?_, fun E h hp _ => ?_⟩
        · intro o ho
          rcases List.mem_append.mp ho with ho | ho
          · rw [List.mem_singleton] at ho; subst ho; exact (q_ev _).aok
          · unfold bcastAcceptOf at ho
            obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho
            exact fun _ _ h => by cases h
        · have hnE : (m.x, lb.lastTriedBallot) ∉ E := by
            intro hmm
            obtain ⟨r1, lb1, e1, e2, -, e4⟩ := h.2 _ hmm
            rw [hr] at e1; cases e1; rw [hlb] at e2; cases e2
            exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hst.2 (e4 rfl))
          refine acc_core alive _ (by rfl) hnE
            (by simp only [peer_setInst, peer_bumpRecv]; exact hp) _
            (fun o ho => by rw [List.mem_singleton] at ho; subst ho; exact q_ev _) ?_
          exact HSt.add ((h.bumpRecv _).setInst_lb hr' hlb _ _ (by rfl) (by rfl)
            (fun _ => by exact Nat.le_refl _) (fun hf => absurd (h.1 _ _ _ hr hlb (by exact hf)) hst.1))
            (held_set (by rfl) (by exact Nat.le_refl _) (by exact Int.le_refl _))
      · exact SKBu.nil (hm0.setInst _ _) (fun E h _ => (h.bumpRecv _).setInst_lb hr' hlb _ _
          (by rfl) (by rfl) (fun h => by exact h) (fun hf => by exact h.1 m.x r lb hr hlb hf))

theorem hValidateOK_skb (τ : RState C) (alive : Nat → Bool) (m : ValidateOK) :
    SKB τ (hValidateOK τ alive m) := by
  unfold hValidateOK
  dsimp only
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact SKBu.nil (((Mono.refl τ).bumpRecv _).recoveryLB_of hr)
      (fun E h _ => (h.bumpRecv _).lift (fun _ h' => recoveryLB_st_of h' hr))
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm0 : Mono τ (τ.bumpRecv m.ballot) := (Mono.refl τ).bumpRecv _
    split
    · exact SKBu.nil hm0 (fun E h _ => h.bumpRecv _)
    rename_i hval
    have hv : lb.validating = true := by revert hval; cases lb.validating <;> simp
    split
    · exact SKBu.nil hm0 (fun E h _ => h.bumpRecv _)
    have hON0 : ON τ (τ.bumpRecv m.ballot) m.x := fun E h => ⟨h.bumpRecv _, fun r0 lb0 e1 e2 => by
      rw [hrr] at e1; cases e1; rw [hlb] at e2; cases e2
      exact (h.bumpRecv _).1 _ _ _ hrr hlb (Or.inr (Or.inl hv))⟩
    have hm := hON0.modLb (f := fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
      (fun r0 lb0 e1 e2 => by
      rw [hrr] at e1; cases e1; rw [hlb] at e2; cases e2; exact ⟨rfl, rfl⟩)
    split
    · exact SKBu.nil (hm0.modLb _ _) (fun E h _ => (hON hm h).1)
    have hm2 := hm.modLb (f := fun lb => { lb with validating := false })
      (fun _ _ _ _ => ⟨rfl, rfl⟩)
    split
    · exact SKBu.of ((hm0.modLb _ _).modLb _ _) (fun E h _ => ⟨(hON hm2 h).1, (hON hm2 h).2.undec⟩)
        (recoveryAccept_skbu _ alive m.x _ _ _ _)
    split
    · exact SKBu.of ((hm0.modLb _ _).modLb _ _) (fun E h _ => ⟨(hON hm2 h).1, (hON hm2 h).2.undec⟩)
        (recoveryAccept_skbu _ alive m.x _ _ _ _)
    have hm3 := hm2.modLb (f := fun lb => { lb with waiting := true }) (fun _ _ _ _ => ⟨rfl, rfl⟩)
    refine SKBu.pre ?_ (SKBu.ofT ((waitingK_mono (((hm0.modLb _ _).modLb _ _).modLb _ _) m.x _).waitingRecoveries _)
      (fun E h _ => ((hON hm3 h).1.lift (fun _ h' => waitingK_st h' m.x _)).waitingRecoveries _)
      (checkWaiting_skb _ alive))
    intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · rw [List.mem_singleton] at ho; subst ho; exact q_ev _
    · simp only [List.mem_map] at ho; obtain ⟨q, _, rfl⟩ := ho
      exact q_send (fun _ h => by cases h) (fun _ h => by cases h)

theorem rfq_core_skb {U : Prop} {τ σa : RState C} (hm : Mono τ σa)
    (hS : ∀ E, HSt E τ → U → HSt E σa)
    (alive : Nat → Bool) (x : InstId) (b : Int) (cmd : List C) (seq : Int) (deps : List Int)
    (sends : List (Out C)) (hs : ∀ o ∈ sends, QO o) :
    SKBu U τ ((hValidateOK (validateHere σa x b cmd seq deps).1 alive
        (validateHere σa x b cmd seq deps).2.1).1,
      (validateHere σa x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).2) :=
  SKBu.pre (fun o ho => (List.mem_append.mp ho).elim (validateHere_q _ _ _ _ _ _ o) (hs o))
    (SKBu.ofT (hm.validateHere _ _ _ _ _) (fun E h hu => (hS E h hu).lift
      (fun _ h' => validateHere_st h' _ _ _ _ _)) (hValidateOK_skb _ alive _))

theorem recoverFromQuorum_skbu (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    SKBu (NoneAt τ x) τ (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  split
  · exact SKBu.nil (Mono.refl τ) (fun _ h _ => h)
  · rename_i lb hlb
    obtain ⟨r, hr, hrl⟩ := bind_lb_some hlb
    dsimp only
    split
    · exact SKBu.ofT (Mono.refl τ) (fun _ h _ => h) (recoveryCommit_skb τ alive x _ _ _)
    split
    · exact SKBu.mono NoneAt.undec (recoveryAccept_skbu τ alive x _ _ _ _)
    split
    · exact SKBu.mono NoneAt.undec (recoveryAccept_skbu τ alive x _ _ _ _)
    split
    · exact SKBu.mono NoneAt.undec (recoveryAccept_skbu τ alive x _ _ _ _)
    split
    · exact SKBu.mono NoneAt.undec (recoveryAccept_skbu τ alive x _ _ _ _)
    exact rfq_core_skb ((Mono.refl τ).modLb x _) (fun E h hN => h.modLb x _ (OFix.none hN
      (fun r0 lb0 e1 e2 => by
        rw [hr] at e1; cases e1; rw [hrl] at e2; cases e2; exact ⟨rfl, rfl⟩))) alive x _ _ _ _ _
      (fun o ho => by
        simp only [List.mem_map] at ho; obtain ⟨e, _, rfl⟩ := ho
        exact q_send (fun _ h => by cases h) (fun _ h => by cases h))

theorem hPrepareReply_skb (τ : RState C) (alive : Nat → Bool) (m : PrepareReply C) :
    SKB τ (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact SKBu.nil (((Mono.refl τ).bumpRecv _).recoveryLB_of hr)
      (fun E h _ => (h.bumpRecv _).lift (fun _ h' => recoveryLB_st_of h' hr))
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm0 : Mono τ (τ.bumpRecv m.ballot) := (Mono.refl τ).bumpRecv _
    have hm : ∀ E, HSt E τ → True → HSt E (modLb (τ.bumpRecv m.ballot) m.x
        (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })) := fun E h _ =>
      (h.bumpRecv _).modLb m.x _ (OFix.const (h.bumpRecv _).1 hrr hlb (by rfl) (by rfl)
        (by one_flag_tac))
    split
    · exact SKBu.nil hm0 (fun E h _ => h.bumpRecv _)
    split
    · exact SKBu.nil hm0 (fun E h _ => h.bumpRecv _)
    split
    · exact SKBu.ofT (hm0.modLb _ _) hm (checkWaiting_skb _ alive)
    split
    · exact SKBu.nil (hm0.modLb _ _) hm
    rename_i hprep
    have hp : lb.preparing = true := by revert hprep; cases lb.preparing <;> simp
    have hON1 : ON τ (modLb (τ.bumpRecv m.ballot) m.x
        (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })) m.x := fun E h =>
      ⟨((h.bumpRecv _).modLb m.x _ (OFix.const (h.bumpRecv _).1 hrr hlb (by rfl) (by rfl)
        (by one_flag_tac))), NoneAt.modLb (fun r0 lb0 e1 e2 => by
        rw [hrr] at e1; cases e1; rw [hlb] at e2; cases e2
        exact (h.bumpRecv _).1 _ _ _ hrr hlb (Or.inl hp)) (fun r0 lb0 e1 e2 => by
        rw [hrr] at e1; cases e1; rw [hlb] at e2; cases e2; rfl)⟩
    have hON2 := hON1.modLb (f := fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
      (fun _ _ _ _ => ⟨rfl, rfl⟩)
    exact SKBu.seq (SKBu.of ((hm0.modLb _ _).modLb _ _) (fun E h _ => hON hON2 h)
      (recoverFromQuorum_skbu _ alive m.x)) (checkWaiting_skb _ alive)

theorem hPrepare_q (τ : RState C) (m : Prepare) : ∀ o ∈ (hPrepare τ m).2, QO o := by
  unfold hPrepare; dsimp only; split
  · intro o ho; cases ho
  · intro o ho; rw [List.mem_singleton] at ho; subst ho
    exact q_send (fun _ h => by cases h) (fun _ h => by cases h)

theorem hValidate_q (τ : RState C) (m : Accept C) : ∀ o ∈ (hValidate τ m).2, QO o := by
  unfold hValidate; dsimp only; split
  · intro o ho; cases ho
  · intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact validateHere_q _ _ _ _ _ _ o ho
    · rw [List.mem_singleton] at ho; subst ho
      exact q_send (fun _ h => by cases h) (fun _ h => by cases h)

theorem hPreAccept_q (τ : RState C) (m : PreAccept C) : ∀ o ∈ (hPreAccept τ m).2, QO o := by
  unfold hPreAccept; dsimp only; split
  · intro o ho; cases ho
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact q_ev _
    · exact q_send (fun _ h => by cases h) (fun _ h => by cases h)

theorem hPropose_q (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C)) :
    ∀ o ∈ (hPropose τ alive props).2, QO o := by
  unfold hPropose
  split
  · intro o ho; cases ho
  · unfold startPhase1; dsimp only
    intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · rw [List.mem_singleton] at ho; subst ho; exact q_ev _
    · exact q_sendAll (fun _ h => by cases h) (fun _ h => by cases h) o ho

theorem hRecover_q (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    ∀ o ∈ (hRecover τ alive x).2, QO o := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool),
      ∀ o ∈ (if stop = true then (τ0, ([] : List (Out C))) else
        match nextBallot τ0 r0.bal 0 with
        | none => (τ0, [])
        | some b =>
          (τ0.setInst x { r0 with bal := b, lb := some { (lbDefault : LbRec C) with
              clientProposals := r0.lb.bind (·.clientProposals), lastTriedBallot := b,
              prepareReplies := [recoverOK τ0 { r0 with bal := b } x], preparing := true } },
            [Out.ev (.selfReply (recoverOK τ0 { r0 with bal := b } x))] ++
              bcastPrepare τ0 alive x b)).2, QO o := by
    intro τ0 r0 stop
    split
    · intro o ho; cases ho
    · split
      · intro o ho; cases ho
      · intro o ho
        rcases List.mem_append.mp ho with ho | ho
        · rw [List.mem_singleton] at ho; subst ho; exact q_ev _
        · unfold bcastPrepare at ho
          exact q_sendAll (fun _ h => by cases h) (fun _ h => by cases h) o ho
  rcases hh : τ.inst x with _ | r0
  · exact key _ newInstanceDefault false
  · exact key _ _ _

/-- Every handler but `hAccept`'s. -/
theorem hMsg_skb (τ : RState C) (alive : Nat → Bool) (m : Msg C) (hm : ∀ a, m ≠ .accept a) :
    SKB τ (hMsg τ alive m) := by
  cases m with
  | accept a => exact absurd rfl (hm a)
  | prepare m => exact SKBu.ofOKBu (hPrepare_okb τ m) ((Mono.refl τ).hPrepare m) (hPrepare_q τ m)
  | prepareReply m => exact hPrepareReply_skb τ alive m
  | preAccept m => exact SKBu.ofOKBu (hPreAccept_okb τ m) ((Mono.refl τ).hPreAccept m) (hPreAccept_q τ m)
  | preAcceptReply m => exact hPreAcceptReply_skb τ alive m
  | acceptReply m => exact hAcceptReply_skb τ alive m
  | commit m => exact hCommit_skb τ alive m
  | validate m => exact SKBu.ofOKBu (hValidate_okb τ m) ((Mono.refl τ).hValidate m) (hValidate_q τ m)
  | validateOK m => exact hValidateOK_skb τ alive m
  | waiting m => exact hWaiting_skb τ alive m

/-- `hAccept` sends no Accept, and at most one AcceptOK, to the Accept's leader, about its instance,
at most at its ballot. -/
theorem hAccept_outs' (τ : RState C) (m : Accept C) :
    (∀ o ∈ (hAccept τ m).2, aOf o = none) ∧
    ∀ q a, Out.send q (.acceptReply a) ∈ (hAccept τ m).2 →
      q = m.leaderId ∧ a.x = m.x ∧ a.ballot ≤ m.ballot ∧
      ((hAccept τ m).2.filterMap (Out.sendTo q)).length ≤ 1 := by
  unfold hAccept
  dsimp only
  split
  · exact ⟨(fun o ho => by cases ho), fun q a h => by cases h⟩
  · rename_i hg
    split
    · refine ⟨fun o ho => ?_, fun q a h => ?_⟩
      · simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        subst ho; rfl
      · simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Out.send.injEq,
          Msg.acceptReply.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨rfl, rfl, Int.not_lt.mp hg, ?_⟩
        simp only [List.nil_append, List.filterMap_cons, Out.sendTo, List.filterMap_nil]
        split <;> simp
    · refine ⟨fun o ho => ?_, fun q a h => ?_⟩
      · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at ho
        rcases ho with rfl | rfl <;> rfl
      · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
          Out.send.injEq, Msg.acceptReply.injEq, reduceCtorEq, false_or] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨rfl, rfl, Int.le_refl _, ?_⟩
        simp only [List.cons_append, List.nil_append, List.filterMap_cons, Out.sendTo,
          List.filterMap_nil]
        split <;> simp

/-! ## The system invariants -/

/-- An AcceptOK about `(x, b)`. -/
def isAOK (x : InstId) (b : Int) : Msg C → Bool
  | .acceptReply a => decide (a.x = x ∧ a.ballot = b)
  | _ => false

/-- An Accept for `x` at a ballot `≥ b`. -/
def isAccGe (x : InstId) (b : Int) : Msg C → Bool
  | .accept a => decide (a.x = x ∧ b ≤ a.ballot)
  | _ => false

/-- **One Accept per peer and pair**: `l` sent `p` at most one Accept `(x, b)`. -/
def AccOnce (S : Sys C) : Prop := ∀ l p x b, (stream S l p).countP (isAccXB x b) ≤ 1

/-- **The AcceptOK tokens**: the AcceptOKs `(x, b)` from `p` to `l` and the Accepts `(x, ≥ b)` still in
`net l p` are at most the Accepts `(x, ≥ b)` `l` sent `p`. -/
def AokTok (S : Sys C) : Prop :=
  ∀ l p x b, (stream S p l).countP (isAOK x b) + (S.net l p).countP (isAccGe x b) ≤
    (stream S l p).countP (isAccGe x b)

/-- The pairs of the Accepts `i` sent. -/
def sentPairs (S : Sys C) (i : Nat) : List (InstId × Int) :=
  S.sent.filterMap (fun t => if t.1 = i then aOf (.send t.2.1 t.2.2) else none)

theorem mem_sentPairs {S : Sys C} {i : Nat} {e : InstId × Int} :
    e ∈ sentPairs S i ↔ ∃ to a, (i, to, Msg.accept a) ∈ S.sent ∧ e = (a.x, a.ballot) := by
  unfold sentPairs; rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨fr, to, m⟩, h, he⟩
    dsimp only at he
    split at he
    · rename_i hfr; subst hfr
      cases m with
      | accept a => cases he; exact ⟨to, a, h, rfl⟩
      | _ => cases he
    · cases he
  · rintro ⟨to, a, h, rfl⟩
    exact ⟨(i, to, .accept a), h, by simp [aOf]⟩

theorem hst_sentPairs {S : Sys C} (hR : Reachable S) (i : Nat) : HSt (sentPairs S i) (S.rs i) := by
  have hO := oneInv_reachable S hR
  have hOw := ownInv_reachable S hR
  refine ⟨(hO.st i).1, fun e he => ?_⟩
  obtain ⟨to, a, h, rfl⟩ := mem_sentPairs.mp he
  exact (hO.st i).2.2 _ _ _ (mem_ownAccs.mpr ⟨hO.msg i to a h, hOw.msg i to _ a.ballot h rfl⟩)

theorem count_old_zero {S : Sys C} {i p : Nat} {x : InstId} {b : Int}
    (h : (x, b) ∉ sentPairs S i) : (stream S i p).countP (isAccXB x b) = 0 := by
  refine List.countP_eq_zero.mpr (fun m hm hx => h ?_)
  rw [mem_stream] at hm
  cases m with
  | accept a =>
    simp only [isAccXB, decide_eq_true_eq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact mem_sentPairs.mpr ⟨p, a, hm, rfl⟩
  | _ => simp [isAccXB] at hx

theorem AccOnce.apply {S S1 : Sys C} (_hR : Reachable S) (hI : AccOnce S) (hsent : S1.sent = S.sent)
    (i : Nat) (σ : RState C) (os : List (Out C)) (hn : AccNew (sentPairs S i) os) :
    AccOnce (S1.apply i σ os) := by
  intro l p x b
  have hs : stream S1 l p = stream S l p := by unfold stream; rw [hsent]
  rw [stream_apply, hs, List.countP_append]
  split
  · rename_i hli; subst hli
    by_cases hc : (os.filterMap (Out.sendTo p)).countP (isAccXB x b) = 0
    · rw [hc]; exact hI l p x b
    · have hx := ap_of_count (Nat.pos_of_ne_zero hc)
      rw [count_old_zero (hn.1 _ hx)]; simpa using hn.2 p x b
  · simpa using hI l p x b

theorem AokTok.apply {S S1 : Sys C} (hI : AokTok S) (hsent : S1.sent = S.sent)
    (hnet : ∀ fr to, List.Sublist (S1.net fr to) (S.net fr to)) (i : Nat) (σ : RState C)
    (os : List (Out C)) (hq : ∀ o ∈ os, NoAOK o) : AokTok (S1.apply i σ os) := by
  intro l p x b
  have hs : ∀ a c, stream S1 a c = stream S a c := fun a c => by unfold stream; rw [hsent]
  rw [stream_apply, stream_apply, Sys.apply_net, hs, hs, List.countP_append, List.countP_append,
    List.countP_append]
  have h0 : (if p = i then os.filterMap (Out.sendTo l) else []).countP (isAOK x b) = 0 := by
    split
    · refine List.countP_eq_zero.mpr (fun m hm hx => ?_)
      have := LbPA.mem_sendTo hm
      cases m with
      | acceptReply a => exact hq _ this l a rfl
      | _ => simp [isAOK] at hx
    · rfl
  rw [h0]
  have h1 := (hnet l p).countP_le (p := isAccGe x b)
  have h2 := hI l p x b
  omega

theorem accOnce_step {S S' : Sys C} (hR : Reachable S) (hI : AccOnce S) (hs : Step S S') :
    AccOnce S' := by
  have hN := namesInv_reachable S hR
  have hB := balInv_reachable S hR
  have hpeer := peerInv_reachable S hR
  cases hs with
  | propose i alive props hi _ _ =>
    have hfresh : (S.rs i).inst ⟨(S.rs i).id, ((S.rs i).crtInstance (S.rs i).id + 1).toNat⟩ =
        none := by
      rw [hN.id i]
      have hl := hN.low i i
      exact ownRowFresh_reachable S hR i _ hi (by omega)
    exact hI.apply hR rfl i _ _ (((SKBu.ofOKBu (hPropose_okb _ alive props hfresh)
      ((Mono.refl _).hPropose alive props) (hPropose_q _ alive props)).2.2 _
      (hst_sentPairs hR i) (hpeer i) trivial).1)
  | deliver fr to alive m rest _ _ =>
    refine AccOnce.apply (S1 := { S with net := upd S.net fr (upd (S.net fr) to rest) }) hR hI rfl
      to _ _ ?_
    show AccNew (sentPairs S to) (hMsg (S.rs to) alive m).2
    by_cases hm : ∃ a, m = .accept a
    · obtain ⟨a, rfl⟩ := hm
      show AccNew (sentPairs S to) (hAccept (S.rs to) a).2
      have hap : apairs (hAccept (S.rs to) a).2 = [] :=
        List.filterMap_eq_nil_iff.mpr (hAccept_outs' (S.rs to) a).1
      refine ⟨fun e he => (by rw [hap] at he; cases he), fun q y c => ?_⟩
      rw [count_zero_of (by rw [hap]; simp)]; exact Nat.zero_le _
    · exact ((hMsg_skb _ alive m (fun a h => hm ⟨a, h⟩)).2.2 _ (hst_sentPairs hR to) (hpeer to)
        trivial).1
  | lose fr to m rest _ =>
    intro l p x b
    exact hI l p x b
  | recover i alive x _ _ _ =>
    exact hI.apply hR rfl i _ _ ((SKBu.ofOKBu (hRecover_okb _ (hB.st i) alive x)
      ((Mono.refl _).hRecover alive x) (hRecover_q _ alive x)).2.2 _ (hst_sentPairs hR i)
      (hpeer i) trivial).1
  | beLeader i _ => exact hI

theorem accOnce_init (t : Bool) : AccOnce (Sys.init (C := C) t) :=
  fun _ _ _ _ => by simp [stream, Sys.init]

theorem accOnce_reachable : ∀ S : Sys C, Reachable S → AccOnce S :=
  reachable_induction _ accOnce_init (fun _ _ hR hI hs => accOnce_step hR hI hs)

theorem aokTok_step {S S' : Sys C} (hR : Reachable S) (hI : AokTok S) (hs : Step S S') :
    AokTok S' := by
  have hB := ballotInv_reachable S hR
  have hSf := selfInv_reachable S hR
  cases hs with
  | propose i alive props _ _ _ =>
    exact hI.apply rfl (fun _ _ => List.Sublist.refl _) i _ _
      (fun o ho => (hPropose_q _ alive props o ho).aok)
  | deliver fr to alive m rest _ hnet =>
    by_cases hm : ∃ a, m = .accept a
    · obtain ⟨ma, rfl⟩ := hm
      have hsent : (fr, to, Msg.accept ma) ∈ S.sent := hB.net fr to _ (by rw [hnet]; exact List.mem_cons_self ..)
      have hlead : ma.leaderId = fr := (hSf.msg fr to _ hsent).2 _ rfl
      have hne : fr ≠ to := (hSf.msg fr to _ hsent).1
      obtain ⟨hna, haok⟩ := hAccept_outs' (S.rs to) ma
      intro l p x b
      show (stream (({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C).apply to
          (hAccept (S.rs to) ma).1 (hAccept (S.rs to) ma).2) p l).countP (isAOK x b) +
        ((({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C).apply to
          (hAccept (S.rs to) ma).1 (hAccept (S.rs to) ma).2).net l p).countP (isAccGe x b) ≤
        (stream (({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C).apply to
          (hAccept (S.rs to) ma).1 (hAccept (S.rs to) ma).2) l p).countP (isAccGe x b)
      have hs1 : ∀ a c, stream ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C) a c =
          stream S a c := fun _ _ => rfl
      rw [stream_apply, stream_apply, Sys.apply_net, hs1, hs1, List.countP_append, List.countP_append,
        List.countP_append]
      -- no Accept from `to`
      have hnoacc : ∀ q, (if l = to then (hAccept (S.rs to) ma).2.filterMap (Out.sendTo q) else
          []).countP (isAccGe x b) = 0 := by
        intro q
        split
        · refine List.countP_eq_zero.mpr (fun m' hm' hx => ?_)
          have := hna _ (LbPA.mem_sendTo hm')
          cases m' with
          | accept a => cases this
          | _ => simp [isAccGe] at hx
        · rfl
      rw [hnoacc, Nat.add_zero, Nat.add_zero]
      have h2 := hI l p x b
      show _ + (upd S.net fr (upd (S.net fr) to rest) l p).countP (isAccGe x b) ≤ _
      by_cases hlp : l = fr ∧ p = to
      · obtain ⟨rfl, rfl⟩ := hlp
        simp only [upd_same, ↓reduceIte]
        rw [hnet, List.countP_cons] at h2
        -- the new AcceptOK, if counted, is for `(ma.x, ≤ ma.ballot)`
        by_cases hc : ((hAccept (S.rs p) ma).2.filterMap (Out.sendTo l)).countP (isAOK x b) = 0
        · rw [hc]; split at h2 <;> omega
        · obtain ⟨m', hm', hx⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero hc)
          cases m' with
          | acceptReply a =>
            simp only [isAOK, decide_eq_true_eq] at hx
            obtain ⟨_, hax, hab, hlen⟩ := haok _ a (LbPA.mem_sendTo hm')
            have hc1 : ((hAccept (S.rs p) ma).2.filterMap (Out.sendTo l)).countP (isAOK x b) ≤ 1 :=
              Nat.le_trans List.countP_le_length hlen
            have hacc : isAccGe x b (Msg.accept ma) = true := by
              simp only [isAccGe, decide_eq_true_eq]; exact ⟨hax ▸ hx.1, hx.2 ▸ hab⟩
            simp only [hacc, ↓reduceIte] at h2
            omega
          | _ => simp [isAOK] at hx
      · have hnet' : upd S.net fr (upd (S.net fr) to rest) l p = S.net l p := by
          by_cases hl : l = fr
          · subst hl
            have hp : p ≠ to := fun h => hlp ⟨rfl, h⟩
            simp [upd_other _ _ _ _ hp]
          · simp [upd_other _ _ _ _ hl]
        rw [hnet']
        have hc : (if p = to then (hAccept (S.rs to) ma).2.filterMap (Out.sendTo l) else
            []).countP (isAOK x b) = 0 := by
          split
          · rename_i hp; subst hp
            refine List.countP_eq_zero.mpr (fun m' hm' hx => ?_)
            cases m' with
            | acceptReply a =>
              obtain ⟨hq, -⟩ := haok _ a (LbPA.mem_sendTo hm')
              exact hlp ⟨hq.trans hlead, rfl⟩
            | _ => simp [isAOK] at hx
          · rfl
        rw [hc]; omega
    · have hm' : ∀ a, m ≠ .accept a := fun a h => hm ⟨a, h⟩
      exact AokTok.apply (S1 := { S with net := upd S.net fr (upd (S.net fr) to rest) }) hI rfl
        (LbPA.net_shrink_sub S fr to m rest hnet) to _ _ (hMsg_skb _ alive m hm').2.1
  | lose fr to m rest hnet =>
    intro l p x b
    have h2 := hI l p x b
    have h1 := (LbPA.net_shrink_sub S fr to m rest hnet l p).countP_le (p := isAccGe x b)
    show (stream S p l).countP (isAOK x b) + _ ≤ (stream S l p).countP (isAccGe x b)
    omega
  | recover i alive x _ _ _ =>
    exact hI.apply rfl (fun _ _ => List.Sublist.refl _) i _ _
      (fun o ho => (hRecover_q _ alive x o ho).aok)
  | beLeader i _ => exact hI

theorem aokTok_init (t : Bool) : AokTok (Sys.init (C := C) t) :=
  fun _ _ _ _ => by simp [stream, Sys.init]

theorem aokTok_reachable : ∀ S : Sys C, Reachable S → AokTok S :=
  reachable_induction _ aokTok_init (fun _ _ hR hI hs => aokTok_step hR hI hs)

end LbCnt

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
