/-
**Paxos safety without the agreement/visibility cycle** (notes/epaxos-optimized-quorum-plan.md
§11.4; helper h139's design, /shared/tmp/zeldovich-proving-3/i76/h139/design.md).

`Safe.accept_safe` reads `visibility` of the same state (l. 65/70, a committed conflicting `y`),
and `visibility_of_agreement` reads `agreement` of the same state: at one state the two are a
cycle, which only time breaks (the commit of `x` that Lemma 9 finds precedes the validation of `y`,
which precedes the Accept it justifies). The hard step is a fast commit made while older recovery
Accepts of `x` exist. This file states the fast half of Paxos safety *before* the fast commit:

- `XF S x v`: `x.q` pre-accepted `x` at its initial ballot reporting `v` with initial attributes
  `(v.seq, v.deps)`, never accepted `x` at `x.q`, and every RecoverOK it sent for `x` above `x.q` is
  decided;
- `Bl S x v p` (stable): `p` can never be in a fast quorum for `v` (Bl1: an undecided RecoverOK of
  `p` outside `rset`'s filter, A-rok 3; Bl2: a pre-accept of a conflicting `y ∉ v.deps` without `x`
  in its reported deps, Inv. 8; Bl3: a validation of a conflicting `y ∉ v.deps` with no earlier
  pre-accept of `x`, VC); `ManyBl`: more than `e` such replicas;
- **`FG S`**: `XF S x v ∧ ¬ ManyBl S x v` ⇒ every Accept and Commit of `x` carries `v`.

`FG` gives `fastSafe` (a fast quorum meets every `e + 1` replicas, `fast_noMany`), hence
`chosenSafe` (`chosenSafe_of_fast`: `accept_safe`'s slow half, no visibility), and it is preserved
(`fg_succ`): A-chosen's step proof (here `cho_step`) makes every commit of the post-state chosen in
the pre-state or a fast commit of the step, so `FG` of the pre-state fixes the commit events of `x`
(`FA`), and a static strong induction on the Accept's ballot (`fg_step`) closes every line of the
recovery, l. 65/70's committed `y` through `y`'s side (`Vis.side`) and Lemma 9 with `FA`.

The joint induction is over `FG ∧ AChosen` (`fgA_reachable`), given `JustInv` and `FX` of every
reachable state (`Safe.lean`); `agreement` and `visibility` follow (`safety_of_just`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Safe
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Visibility

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

namespace FG

open Safe AC

/-! ## Definitions -/

/-- `x` can be (or was) fast-committed with `v`. -/
def XF (S : Sys C) (x : InstId) (v : Val C) : Prop :=
  (x.q, Ev.preAccepted x (x.q : Int) v.cmds v.seq v.deps v) ∈ S.evs ∧
  (∀ w, ¬ evAt S x.q (.accepted x (x.q : Int) w)) ∧
  (∀ m, recReply S m → m.x = x → m.acceptorId = x.q → (x.q : Int) < m.ballot →
    stACCEPTED ≤ m.status)

/-- `rset`'s filter. -/
def rsetB (m : PrepareReply C) : Bool :=
  isPreAccepted m.status && m.seq == m.initSeq && sameDeps m.deps m.initDeps

/-- `p` can never be in a fast quorum of `x` for `v`. -/
def Bl (S : Sys C) (x : InstId) (v : Val C) (p : Nat) : Prop :=
  (∃ m, recReply S m ∧ m.x = x ∧ m.acceptorId = p ∧ m.status < stACCEPTED ∧ rsetB m = false) ∨
  (∃ y b c s d w, y ≠ x ∧ (p, Ev.preAccepted y b c s d w) ∈ S.evs ∧ conflictBatch c v.cmds = true ∧
    inDeps w.deps x = false ∧ inDeps v.deps y = false) ∨
  (∃ y, ∃ j : Nat, ∃ b c s D inv, y ≠ x ∧ S.evs[j]? = some (p, Ev.validated y b c s D inv) ∧
    conflictBatch c v.cmds = true ∧ inDeps v.deps y = false ∧
    ∀ i : Nat, i < j → ∀ b' c' s' d' w', S.evs[i]? ≠ some (p, Ev.preAccepted x b' c' s' d' w'))

/-- More than `e` replicas are blocked. -/
def ManyBl (S : Sys C) (x : InstId) (v : Val C) : Prop :=
  ∃ B : List Nat, B.Nodup ∧ eR < B.length ∧ ∀ p ∈ B, Bl S x v p

/-- **The fast half of Paxos safety, before the fast commit.** -/
def FG (S : Sys C) : Prop :=
  ∀ x v, XF S x v → ¬ ManyBl S x v →
    (∀ b w, acceptIssued S x b w → w = v) ∧ (∀ b w, commitIssued S x b w → w = v)

/-- The replies of `Q` outside `rset Q`. -/
def outR (Q : List (PrepareReply C)) : List Nat :=
  (Q.filter (fun m => !rsetB m)).map (·.acceptorId)

/-! ## Monotonicity -/

theorem pre_get {α : Type} {l l' : List α} (h : l <+: l') {i : Nat} (hi : i < l.length) :
    l'[i]? = l[i]? := by
  obtain ⟨t, rfl⟩ := h
  exact List.getElem?_append_left hi

theorem recReply_mono {S S' : Sys C} (hG : Grows S S') {m : PrepareReply C} (h : recReply S m) :
    recReply S' m := by
  rcases h with ⟨fr, to, h⟩ | ⟨p, h⟩
  · exact Or.inl ⟨fr, to, hG.sent.subset h⟩
  · exact Or.inr ⟨p, hG.evs.subset h⟩

theorem bl_mono {S S' : Sys C} (hG : Grows S S') {x : InstId} {v : Val C} {p : Nat}
    (h : Bl S x v p) : Bl S' x v p := by
  rcases h with ⟨m, h1, h2, h3, h4, h5⟩ | ⟨y, b, c, s, d, w, h1, h2, h3, h4, h5⟩ |
      ⟨y, j, b, c, s, D, inv, h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨m, recReply_mono hG h1, h2, h3, h4, h5⟩
  · exact Or.inr (Or.inl ⟨y, b, c, s, d, w, h1, hG.evs.subset h2, h3, h4, h5⟩)
  · have hjl : j < S.evs.length := (List.getElem?_eq_some_iff.mp h2).1
    refine Or.inr (Or.inr ⟨y, j, b, c, s, D, inv, h1, ?_, h3, h4, fun i hi b' c' s' d' w' => ?_⟩)
    · rw [pre_get hG.evs hjl]; exact h2
    · rw [pre_get hG.evs (by omega)]; exact h5 i hi b' c' s' d' w'

theorem outR_len (Q : List (PrepareReply C)) : (outR Q).length + (rset Q).length = Q.length := by
  have := filter_len_split rsetB Q
  unfold outR
  rw [List.length_map]
  show _ + (Q.filter rsetB).length = _
  omega

theorem slow_ev {S : Sys C} {x : InstId} {b : Int} {v : Val C} (h : slowChosen S x b v) :
    ∃ p, evAt S p (.accepted x b v) := by
  obtain ⟨Q, -, hl, hacc⟩ := h
  match Q, hl, hacc with
  | [], hl, _ =>
    exfalso
    rw [List.length_nil] at hl
    unfold slowQuorum at hl; ep_n; omega
  | p :: _, _, hacc => exact ⟨p, hacc p (by simp)⟩

/-! ## A step's new owner pre-accept names a fresh instance -/

theorem hPropose_inst (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C))
    {x : InstId} {b : Int} {c : List C} {s : Int} {d : List Int} {v : Val C}
    (ho : Out.ev (.preAccepted x b c s d v) ∈ (hPropose τ alive props).2) :
    x = ⟨τ.id, (τ.crtInstance τ.id + 1).toNat⟩ := by
  unfold hPropose at ho
  split at ho
  · cases ho
  · unfold startPhase1 at ho
    dsimp only at ho
    rcases List.mem_append.mp ho with ho | ho
    · simp only [List.mem_singleton, Out.ev.injEq, Ev.preAccepted.injEq] at ho
      exact ho.1
    · obtain ⟨q, _, h⟩ := mem_sendAll.mp ho; cases h

/-- When the owner's pre-accept of `x` is new in a step, nothing in the pre-state names `x`. -/
theorem own_new {S S' : Sys C} (hR : Reachable S) (hs : Step S S') {x : InstId} {b : Int}
    {c : List C} {s : Int} {d : List Int} {w : Val C}
    (h : (x.q, Ev.preAccepted x b c s d w) ∈ S'.evs)
    (hn : (x.q, Ev.preAccepted x b c s d w) ∉ S.evs) :
    ∀ p e, (p, e) ∈ S.evs → Ev.inst e ≠ x := by
  have hN := namesInv_reachable S hR
  cases hs with
  | propose i alive props _ _ _ =>
    rcases mem_apply_evs.mp h with h | ⟨-, ho⟩
    · exact absurd h hn
    · have hx := hPropose_inst _ alive props ho
      rw [hN.id i] at hx
      intro p e he hex
      have hok := hN.ev p e he
      rw [hex, hx] at hok
      simp only [okName, ownerCrt] at hok
      have h0 := hN.low i i
      have h1 : (((S.rs i).crtInstance i + 1).toNat : Int) = (S.rs i).crtInstance i + 1 :=
        Int.toNat_of_nonneg (by omega)
      omega
  | deliver fr to alive m rest hto hnet =>
    have hmem : (fr, to, m) ∈ S.sent :=
      (ballotInv_reachable S hR).net fr to m (by rw [hnet]; exact List.mem_cons_self ..)
    rcases mem_apply_evs' (T := { S with net := upd S.net fr (upd (S.net fr) to rest) }) rfl h
      with h | ⟨hto', ho⟩
    · exact absurd h hn
    · cases m with
      | preAccept a =>
        obtain ⟨rfl, hb⟩ := WaitFast.hPreAccept_ev ho
        exfalso
        have h1 := (no_self_sends S hR fr to _ hmem).1
        have h2 := (ballots_owner S hR).1 fr to _ a.ballot hmem rfl
        have h3 : a.x.q < nR := WaitFast.msg_row_lt hR hmem
        rw [hb] at h2
        have h4 : (a.x.q : Int) % (nR : Int) = a.x.q := Int.emod_eq_of_lt (by omega) (by omega)
        omega
      | _ =>
        have := ((hMsg_nk (hN.st to) alive _ (hN.msg fr to _ hmem) (fun _ h => by cases h)).2 _ ho).2
        simp [Ev.isPA] at this
  | lose fr to m rest _ => exact absurd h hn
  | recover i alive y _ _ hx =>
    rcases mem_apply_evs.mp h with h | ⟨-, ho⟩
    · exact absurd h hn
    · have := ((hRecover_nk (hN.st i) alive y (Int.le_trans hx ((hN.st i).2 y.q))).2 _ ho).2
      simp [Ev.isPA] at this
  | beLeader i _ => exact absurd h hn

/-! ## A-chosen's step, read against the pre-state -/

/-- Chosen in the pre-state `S`, or fast-committed in the post-state `S'`. -/
def ChO (S S' : Sys C) (x : InstId) (b : Int) (v : Val C) : Prop :=
  Ch S x b v ∨ fastCommitted S' x v

theorem ChO.le {S S' : Sys C} {x : InstId} {b b' : Int} {v : Val C} (h : ChO S S' x b v)
    (hb : b ≤ b') : ChO S S' x b' v := by
  rcases h with h | h
  · exact Or.inl (h.le hb)
  · exact Or.inr h

theorem cho_apply {S T : Sys C} (hI : AChosen S) (hTs : T.sent = S.sent) (hTe : T.evs = S.evs)
    (i : Nat) (σ : RState C) (os : List (Out C)) (hk : COK (ChO S (T.apply i σ os)) i os) :
    ∀ x b v, commitIssued (T.apply i σ os) x b v → ChO S (T.apply i σ os) x b v := by
  have hnew : ∀ x b v, (ChO S (T.apply i σ os) x b v ∨ AC.FA i os x v) →
      ChO S (T.apply i σ os) x b v := by
    intro x b v h
    rcases h with h | ⟨hq, ho⟩
    · exact h
    · exact Or.inr (mem_apply_evs.mpr (Or.inr ⟨hq, ho⟩))
  intro x b v h
  rcases h with ⟨l, fr, to, hm⟩ | ⟨p, he⟩
  · rcases mem_apply_sent.mp hm with hm | ⟨-, ho⟩
    · rw [hTs] at hm
      exact Or.inl (hI x b v (Or.inl ⟨l, fr, to, hm⟩))
    · exact hnew x b v (hk _ ho)
  · rcases mem_apply_evs.mp he with he | ⟨-, ho⟩
    · rw [hTe] at he
      exact Or.inl (hI x b v (Or.inr ⟨p, he⟩))
    · exact hnew x b v (hk _ ho)

theorem cst_pre' {S S' : Sys C} (hR : Reachable S) (hI : AChosen S) (i : Nat) :
    CSt (ChO S S') (S.rs i) := by
  intro x r lb hr hl e hem hs
  obtain ⟨h1, -⟩ := (repInv_reachable S hR).st i x r lb hr hl
  obtain ⟨hx, hb, hprov⟩ := h1 e hem
  have hrec : recReply S e := by
    rcases hprov with ⟨-, h⟩ | h
    · exact Or.inr ⟨i, h⟩
    · exact Or.inl ⟨_, _, h⟩
  have h2 := (rok_reachable S hR e hrec).2.1 hs
  rw [hx] at h2
  rw [← hb]
  exact ChO.le (S' := S') (Or.inl (hI x _ _ h2)) (vb_reachable S hR e hrec)

/-- Every commit of the post-state was chosen in the pre-state, or fast-committed by the step. -/
theorem cho_step {S S' : Sys C} (hR : Reachable S) (hI : AChosen S) (hc : chosenSafe S)
    (hf : fastSafe S) (hs : Step S S') :
    ∀ x b v, commitIssued S' x b v → ChO S S' x b v := by
  have hpre : ∀ x b v, commitIssued S x b v → ChO S S' x b v :=
    fun x b v h => Or.inl (hI x b v h)
  have hZ : ∀ j, CSt (ChO S S') (S.rs j) := cst_pre' hR hI
  cases hs with
  | propose i alive props _ _ _ => exact cho_apply hI rfl rfl i _ _ (hPropose_c _ alive props)
  | deliver fr to alive m rest _ hnet =>
    have hhead : m ∈ S.net fr to := by rw [hnet]; exact List.mem_cons_self ..
    have hmem : (fr, to, m) ∈ S.sent := (ballotInv_reachable S hR).net fr to m hhead
    refine cho_apply (T := ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C)) hI
      rfl rfl to _ _ ?_
    show COK _ to (hMsg (S.rs to) alive m).2
    cases m with
    | prepare pm => exact hPrepare_c _ pm
    | prepareReply pm =>
      refine hPrepareReply_c (hZ to) alive pm (fun hst => ?_)
      have hrec : recReply S pm := Or.inl ⟨fr, to, hmem⟩
      exact (hpre _ _ _ ((rok_reachable S hR pm hrec).2.1 hst)).le (vb_reachable S hR pm hrec)
    | preAccept pm => exact hPreAccept_c _ pm
    | preAcceptReply pm =>
      refine hPreAcceptReply_c (hZ to) alive pm (fun v hfc => ?_)
      obtain ⟨-, r, lb, hr, hl, -, hpaL, -⟩ := hfc
      exact (lbPA_reachable S hR to pm.x r lb hr hl hpaL).2.1
    | accept am => exact hAccept_c _ am
    | acceptReply am =>
      refine hAcceptReply_c (hZ to) alive am (fun r lb hr hl hst hcm hbal hb hq => ?_)
      obtain ⟨hball, -, hrec⟩ := lbAcc_reachable S hR to am.x r lb hr hl hst
      obtain ⟨hvb, hv⟩ := hrec hbal hcm
      have h := acc_chosen hR hI hc hf hhead hr hl hst hb hq
      refine ⟨?_, ?_⟩
      · rw [hvb]
        show ChO _ _ am.x _ (valOf r)
        rw [hv]; exact Or.inl h
      · rw [hball]; exact Or.inl h
    | commit am =>
      exact hCommit_c (hZ to) alive am (hpre _ _ _ (Or.inl ⟨am.leaderId, fr, to, hmem⟩))
    | validate am => exact hValidate_c _ am
    | validateOK vm => exact hValidateOK_c (hZ to) alive vm
    | waiting w => exact hWaiting_c (hZ to) alive w
  | lose fr to m rest _ => exact fun x b v h => hpre x b v h
  | recover i alive x _ _ _ => exact cho_apply hI rfl rfl i _ _ (hRecover_c _ alive x)
  | beLeader i _ => exact fun x b v h => hpre x b v h

section laws
variable [LawfulEpCmd C]

/-! ## `chosenSafe` from `fastSafe` (`accept_safe`'s slow half) -/

/-- An Accept `(x, b', w)` carries every value slow-chosen at `b ≤ b'`. -/
def PSs (S : Sys C) (x : InstId) (b' : Int) (w : Val C) : Prop :=
  ∀ b u, b ≤ b' → slowChosen S x b u → w = u

theorem slow_issued {S : Sys C} (hA : AChosen S) (hf : fastSafe S) {x : InstId} {b' c : Int}
    {u : Val C} (IH : ∀ c, c < b' → ∀ u, acceptIssued S x c u → PSs S x c u) (hc : c < b')
    (hu : acceptIssued S x c u ∨ commitIssued S x c u) : PSs S x c u := by
  rcases hu with hu | hu
  · exact IH c hc u hu
  · rcases hA x c u hu with hfc | ⟨b0, hb0, hs⟩
    · intro b u0 _ hs0; exact ((hf x u hfc).1 b u0 (slow_acc hs0)).symm
    · have hP0 := IH b0 (by omega) u (slow_acc hs)
      intro b u0 hb hs0
      rcases Int.le_total b b0 with h | h
      · exact hP0 b u0 h hs0
      · exact (IH b (by omega) u0 (slow_acc hs0) b0 u h hs).symm

theorem step_slow {S : Sys C} (hR : Reachable S) (hJ : JustInv S) (hA : AChosen S)
    (hf : fastSafe S) {x : InstId} {b' : Int} {w : Val C}
    (IH : (nR : Int) ≤ b' → ∀ c, c < b' → ∀ u, acceptIssued S x c u → PSs S x c u)
    (hw : acceptIssued S x b' w) : PSs S x b' w := by
  have same : ∀ u, slowChosen S x b' u → w = u := fun u hs =>
    acceptIssued_unique S hR x b' w u hw (slow_acc hs)
  rcases hJ x b' w hw with hlt | ⟨hge, Q, hQ, hcase⟩
  · intro b u hb hs
    obtain ⟨hbq, -⟩ := init_accept S hR hw hlt
    obtain ⟨hbq', -⟩ := init_accept S hR (slow_acc hs) (by omega)
    have : b = b' := by omega
    subst this; exact same u hs
  have IH' := IH hge
  have hvbs := vbs_reachable S hR
  rcases hcase with ⟨e, he, hst, hmax, rfl⟩ | ⟨hd, -⟩
  · have hQ' := hQ
    obtain ⟨hQl, hQn, hQm⟩ := hQ'
    obtain ⟨hrep, hex, heb⟩ := hQm e he
    have hvb : e.vballot < b' := by have := hvbs e hrep; rw [heb] at this; exact this
    have hiss := rep_issued hR hrep hst
    rw [hex] at hiss
    have hP := slow_issued hA hf IH' hvb hiss
    intro b u hb hs
    by_cases heq : b = b'
    · subst heq; exact same u hs
    have hlt : b < b' := by omega
    have hs' := hs
    obtain ⟨Q', hnd, hlen, hacc⟩ := hs'
    have hidlow : ∀ a ∈ Q.map (·.acceptorId), a < nR := by
      intro a ha
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
      exact rep_acceptor_lt hR (hQm m hm).1
    obtain ⟨q, hq1, hq2⟩ := LbQ.quorum_meet (Q.map (·.acceptorId)) Q' hQn hnd hidlow
      (fun p hp => ev_replica_lt hR (hacc p hp))
      (by rw [List.length_map, hQl]; unfold slowQuorum at hlen ⊢; ep_n; omega)
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq1
    obtain ⟨hrepm, hmx, hmb⟩ := hQm m hm
    have hev : evAt S m.acceptorId (.accepted m.x b u) := by rw [hmx]; exact hacc _ hq2
    have h2 := rok2_reachable S hR m hrepm b u (Or.inl hev) (by rw [hmb]; exact hlt)
    have hle : abal m.vballot ≤ bmaxOf Q := LbQ.fmax_ge 0 hm
    rcases Int.lt_or_le b nR with hbn | hbn
    · have hbq := (init_accept S hR (slow_acc hs) hbn).1
      rcases Int.lt_or_le e.vballot b with hc | hc
      · rcases hiss with ha | hcm
        · exfalso
          have := (init_accept S hR ha (by omega)).1; omega
        · rcases hA x _ _ hcm with hf' | ⟨b0, hb0, hs0⟩
          · exact ((hf x _ hf').1 b u (slow_acc hs)).symm
          · exfalso
            have := (init_accept S hR (slow_acc hs0) (by omega)).1; omega
      · exact hP b u hc hs
    · have hc : b ≤ e.vballot := by
        have h1 : abal m.vballot = m.vballot := by
          unfold abal; simp only [show ¬ m.vballot < (nR : Int) by omega, ↓reduceIte]
        have h3 : abal e.vballot = e.vballot ∨ abal e.vballot = 0 := by
          unfold abal; split <;> simp
        have hn1 : (0 : Int) < nR := by ep_n; omega
        rcases h3 with h3 | h3 <;> omega
      exact hP b u hc hs
  · intro b u hb hs
    rcases Int.lt_or_eq_of_le hb with hlt | heq
    · exact absurd hs (noSlow S hR Q x b' hQ hd b u hlt)
    · subst heq; exact same u hs

theorem slow_lt {S : Sys C} (hR : Reachable S) (hJ : JustInv S) (hA : AChosen S)
    (hf : fastSafe S) (x : InstId) :
    ∀ k : Nat, ∀ b' : Int, b' < k → ∀ w, acceptIssued S x b' w → PSs S x b' w := by
  intro k
  induction k with
  | zero =>
    intro b' hb w hw
    exact step_slow hR hJ hA hf (fun hge => absurd hge (by omega)) hw
  | succ k ih =>
    intro b' hb w hw
    exact step_slow hR hJ hA hf (fun _ c hc u hu => ih c (by omega) u hu) hw

/-- **`chosenSafe`** (Inv. 9) from `fastSafe`, without visibility. -/
theorem chosenSafe_of_fast {S : Sys C} (hR : Reachable S) (hJ : JustInv S) (hA : AChosen S)
    (hf : fastSafe S) : chosenSafe S := by
  intro x b v hs
  have acc : ∀ b' w, acceptIssued S x b' w → PSs S x b' w := fun b' w hw =>
    slow_lt hR hJ hA hf x (b'.toNat + 1) b' (by have := Int.self_le_toNat b'; omega) w hw
  refine ⟨fun b' v' hb hacc => acc b' v' hacc b v hb hs, fun b' v' hb hcm => ?_⟩
  rcases hA x b' v' hcm with hf' | ⟨b0, hb0, hs0⟩
  · exact ((hf x v' hf').1 b v (slow_acc hs)).symm
  · rcases Int.le_total b b0 with h | h
    · exact acc b0 v' (slow_acc hs0) b v h hs
    · exact (acc b v (slow_acc hs) b0 v' h hs0).symm

/-! ## `XF`, `Bl` at one state -/

theorem own_val {S : Sys C} (hR : Reachable S) {x : InstId} {v : Val C} (hX : XF S x v)
    {p : Nat} {b : Int} {c : List C} {s : Int} {d : List Int} {w : Val C}
    (h : (p, Ev.preAccepted x b c s d w) ∈ S.evs) : c = v.cmds ∧ s = v.seq ∧ d = v.deps :=
  initUnique_reachable S hR p x.q x c v.cmds s v.seq d v.deps (Or.inl ⟨w, b, h⟩)
    (Or.inl ⟨v, _, hX.1⟩)

theorem fast_eq {S : Sys C} (hR : Reachable S) {x : InstId} {v u : Val C} (hX : XF S x v)
    (hf : fastCommitted S x u) : u = v := by
  obtain ⟨e1, e2, e3⟩ := own_val hR hX (fastQ_reachable S hR x u hf).1
  exact val_ext' e1 e2 e3

theorem rset_v {S : Sys C} (hR : Reachable S) {x : InstId} {v : Val C} (hX : XF S x v)
    {Q : List (PrepareReply C)} (hQm : ∀ m ∈ Q, recReply S m ∧ m.x = x) {h : PrepareReply C}
    (hh : h ∈ rset Q) : (⟨h.command, h.seq, h.deps⟩ : Val C) = v := by
  have hm := List.mem_filter.mp hh
  have hf2 := hm.2
  simp only [Bool.and_eq_true, beq_iff_eq, sameDeps] at hf2
  obtain ⟨⟨hpa, hsq⟩, hdd⟩ := hf2
  obtain ⟨hrep, hmx⟩ := hQm h hm.1
  obtain ⟨b, h4⟩ := rok4_reachable S hR h hrep hpa
  rw [hmx] at h4
  obtain ⟨e1, e2, e3⟩ := own_val hR hX h4
  exact val_ext' e1 (hsq.trans e2) (hdd.trans e3)

theorem bl_lt {S : Sys C} (hR : Reachable S) {x : InstId} {v : Val C} {p : Nat}
    (h : Bl S x v p) : p < nR := by
  rcases h with ⟨m, h1, -, rfl, -⟩ | ⟨_, _, _, _, _, _, -, h2, -⟩ | ⟨_, _, _, _, _, _, _, -, h2, -⟩
  · exact rep_acceptor_lt hR h1
  · exact ev_replica_lt hR h2
  · exact ev_replica_lt hR (List.mem_of_getElem? h2)

/-- A replica that pre-accepted `x` reporting `v` is not blocked. -/
theorem bl_fq {S : Sys C} (hR : Reachable S) {x : InstId} {v : Val C} (hX : XF S x v)
    {p : Nat} {bx : Int} {s : Int} {d : List Int}
    (hp : (p, Ev.preAccepted x bx v.cmds s d v) ∈ S.evs) (hb : Bl S x v p) : False := by
  obtain ⟨-, rfl, rfl⟩ := own_val hR hX hp
  rcases hb with ⟨m, hrep, hmx, hmp, hst, hrs⟩ | ⟨y, b, c, s', d', w, hyx, hy, hcf, hxw, hyv⟩ |
      ⟨y, j, b, c, s', D, inv, hyx, hj, hcf, hyv, hno⟩
  · have h3 := rok3_reachable S hR m hrep v.cmds v.seq v.deps v ⟨bx, by rw [hmp, hmx]; exact hp⟩
    obtain ⟨-, hs, hdp, his, hid⟩ := h3.2 hst
    have hpa : isPreAccepted m.status = true := by
      refine pa_of_lt ?_ hst
      have := h3.1
      simp only [stNONE, stPREACCEPTED] at this ⊢
      omega
    simp [rsetB, hpa, hs, hdp, his, hid, sameDeps] at hrs
  · have hcf' : conflictBatch v.cmds c = true := by rw [conflictBatch_symm]; exact hcf
    rcases preAcceptsCover_reachable S hR p x y v.cmds c v.seq s' v.deps d' v w (Ne.symm hyx)
        ⟨bx, hp⟩ ⟨b, hy⟩ hcf' with h | h
    · rw [hyv] at h; cases h
    · rw [hxw] at h; cases h
  · obtain ⟨i, hi⟩ := Vis.idx_of hp
    rcases Nat.lt_trichotomy i j with hij | rfl | hji
    · exact hno i hij bx v.cmds v.seq v.deps v hi
    · rw [hi] at hj; simp at hj
    · have := vc_reachable S hR hji hj rfl hi hyx hcf
      rw [hyv] at this; cases this

/-- A fast quorum meets every `e + 1` replicas. -/
theorem fast_noMany {S : Sys C} (hR : Reachable S) {x : InstId} {v : Val C}
    (hf : fastCommitted S x v) (hX : XF S x v) : ¬ ManyBl S x v := by
  rintro ⟨B, hBn, hBl, hB⟩
  obtain ⟨hown, P, hPn, hPl, hP⟩ := fastQ_reachable S hR x v hf
  have hFn : (x.q :: P).Nodup := List.nodup_cons.mpr ⟨fun h => (hP x.q h).1 rfl, hPn⟩
  have hFlt : ∀ p ∈ x.q :: P, p < nR := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ev_replica_lt hR hown
    · obtain ⟨-, s, d, he⟩ := hP p hp; exact ev_replica_lt hR he
  obtain ⟨p, hp1, hp2⟩ := LbQ.quorum_meet _ B hFn hBn hFlt (fun p hp => bl_lt hR (hB p hp)) (by
    simp only [List.length_cons]; unfold fastQuorumReplies at hPl; ep_n; omega)
  rcases List.mem_cons.mp hp1 with rfl | hp1
  · exact bl_fq hR hX hown (hB _ hp2)
  · obtain ⟨-, s, d, he⟩ := hP p hp1
    exact bl_fq hR hX he (hB _ hp2)

theorem fast_xf {S : Sys C} (hR : Reachable S) (hF : FX S) {x : InstId} {v : Val C}
    (hf : fastCommitted S x v) : XF S x v := by
  refine ⟨(fastQ_reachable S hR x v hf).1, (hF x v hf).2, fun m hrep hmx hmq hlt => ?_⟩
  exact (rok2_reachable S hR m hrep (x.q : Int) v
    (Or.inr (by rw [hmq, hmx]; exact (hF x v hf).1)) hlt).1

/-- **`fastSafe`** (Inv. 10) from `FG`. -/
theorem fastSafe_of_fg {S : Sys C} (hR : Reachable S) (hF : FX S) (hG : FG S) : fastSafe S :=
  fun x v hf => hG x v (fast_xf hR hF hf) (fast_noMany hR hf (fast_xf hR hF hf))

/-! ## `FG` at one state, given the commit events of `x` (`FA`) -/

theorem fg_step {S : Sys C} (hR : Reachable S) (hJ : JustInv S) (hA : AChosen S) {x : InstId}
    {v : Val C} (hX : XF S x v) (hM : ¬ ManyBl S x v)
    (hFA : ∀ q b w, evAt S q (.committed x b w) → w = v) {b' : Int} {w : Val C}
    (IH : (nR : Int) ≤ b' → ∀ c, c < b' → ∀ u, acceptIssued S x c u → u = v)
    (hw : acceptIssued S x b' w) : w = v := by
  have hvbs := vbs_reachable S hR
  have hxn : x.q < nR := by
    have := ev_row_lt hR hX.1
    simpa [Ev.inst] using this
  have many : ∀ B : List Nat, B.Nodup → eR < B.length → (∀ p ∈ B, Bl S x v p) → False :=
    fun B h1 h2 h3 => hM ⟨B, h1, h2, h3⟩
  rcases hJ x b' w hw with hlt | ⟨hge, Q, hQ, hcase⟩
  · exact absurd (init_accept S hR hw hlt).2 (hX.2.1 w)
  have IH' := IH hge
  have iss : ∀ c u, c < b' → (acceptIssued S x c u ∨ commitIssued S x c u) → u = v := by
    intro c u hc hu
    rcases hu with hu | hu
    · exact IH' c hc u hu
    · rcases hA x c u hu with hf | ⟨b0, hb0, hs⟩
      · exact fast_eq hR hX hf
      · exact IH' b0 (by omega) u (slow_acc hs)
  have hQ' := hQ
  obtain ⟨hQl, hQn, hQm⟩ := hQ'
  have hQm2 : ∀ m ∈ Q, recReply S m ∧ m.x = x := fun m hm => ⟨(hQm m hm).1, (hQm m hm).2.1⟩
  rcases hcase with ⟨e, he, hst, hmax, rfl⟩ | ⟨hd, hU⟩
  · -- l. 53-55
    obtain ⟨hrep, hex, heb⟩ := hQm e he
    have hvb : e.vballot < b' := by have := hvbs e hrep; rw [heb] at this; exact this
    have hiss := rep_issued hR hrep hst
    rw [hex] at hiss
    exact iss _ _ hvb hiss
  have hund := q_undec hR (fun m hm => (hQm m hm).1) hd
  have hNn : (outR Q).Nodup := ((List.filter_sublist (l := Q)).map _).nodup hQn
  have hNl := outR_len Q
  have hNb : ∀ p ∈ outR Q, Bl S x v p := by
    intro p hp
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hmQ, hmr⟩ := List.mem_filter.mp hm
    obtain ⟨hrep, hmx, -⟩ := hQm m hmQ
    refine Or.inl ⟨m, hrep, hmx, rfl, hund m hmQ, ?_⟩
    simpa using hmr
  have hNq : ∀ p ∈ outR Q, p ∈ Q.map (·.acceptorId) := by
    intro p hp
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
    exact List.mem_map.mpr ⟨m, (List.mem_filter.mp hm).1, rfl⟩
  rcases hU with ⟨-, m, hrep, hmx, hmb, hmq, hms⟩ | ⟨hxq, hU⟩ | ⟨m, hrep, hmx, hmb, hms, rfl⟩
  · -- l. 56/79: `x.q` answered undecided above its initial ballot
    exfalso
    have := hX.2.2 m hrep hmx hmq (by rw [hmb]; omega)
    omega
  · have hhv : ∀ h ∈ rset Q, (⟨h.command, h.seq, h.deps⟩ : Val C) = v :=
      fun h hh => rset_v hR hX hQm2 hh
    rcases hU with ⟨-, hlt⟩ | ⟨h, hh, rfl⟩ | ⟨-, hW⟩
    · -- l. 57/59-60: more than `e` replies outside `rset`
      exfalso
      exact many (outR Q) hNn (by omega) hNb
    · -- l. 64/72-73: the head of `rset`
      apply hhv h
      cases hr : rset Q with
      | nil => rw [hr] at hh; cases hh
      | cons a t => rw [hr] at hh; cases hh; simp
    · -- l. 65/70/74
      exfalso
      obtain ⟨h, rest, y, hr, hyx, hyD, hW⟩ := hW
      have hh := hhv h (by rw [hr]; simp)
      have e1 : h.command = v.cmds := by rw [← hh]
      have e3 : h.deps = v.deps := by rw [← hh]
      have hyv : inDeps v.deps y = false := by rw [← e3]; exact hyD
      rcases hW with ⟨b2, vy, hcy, hny, hcf, hxd⟩ | ⟨c', s', d', hi, hcf, hxd, hb⟩
      · -- a committed conflicting `y` without `x`: its side is blocked
        have hcf' : conflictBatch vy.cmds v.cmds = true := by rw [← e1]; exact hcf
        obtain ⟨W, hWn, hWl, hWp⟩ := Vis.side hR hcy hny
        refine many W hWn (by unfold slowQuorum at hWl; ep_n; omega) (fun p hp => ?_)
        rcases hWp p hp with ⟨b3, s3, d3, w3, hev, hcov, -⟩ | ⟨l, b3, inv, hev, hres⟩
        · refine Or.inr (Or.inl ⟨y, b3, vy.cmds, s3, d3, w3, hyx, hev, hcf', ?_, hyv⟩)
          cases h1 : inDeps w3.deps x
          · rfl
          · rw [hcov x h1] at hxd; cases hxd
        · obtain ⟨j, hj⟩ := Vis.idx_of hev
          rcases Classical.em (∃ i, i < j ∧ ∃ b4 c4 s4 d4 w4,
              S.evs[i]? = some (p, Ev.preAccepted x b4 c4 s4 d4 w4)) with hpre | hpre
          · exfalso
            obtain ⟨i, hij, b4, c4, s4, d4, w4, hi⟩ := hpre
            obtain ⟨rfl, -, rfl⟩ := own_val hR hX (List.mem_of_getElem? hi)
            have hnn : isNop v.cmds = false := ownNN_reachable S hR x _ _ _ _ _ hX.1
            have fin : ∀ q b5 (w5 : Val C), evAt S q (.committed x b5 w5) →
                (isNop w5.cmds = true ∨ inDeps w5.deps y = true) → False := by
              intro q b5 w5 hev5 hw5
              rw [hFA q b5 w5 hev5] at hw5
              rcases hw5 with hw5 | hw5
              · rw [hnn] at hw5; cases hw5
              · rw [hyv] at hw5; cases hw5
            rcases validateFinds_reachable S hR p y x b3 vy.cmds vy.seq vy.deps inv v.cmds s4
                v.deps i j hyx hij hj (Or.inl ⟨b4, w4, hi⟩) hcf' hxd hyv with
              ⟨st, hst⟩ | ⟨b5, w5, hev5, hw5⟩
            · obtain ⟨b5, w5, hev5, hw5⟩ := hres _ hst
              exact fin l b5 w5 hev5 hw5
            · exact fin p b5 w5 hev5 hw5
          · exact Or.inr (Or.inr ⟨y, j, b3, vy.cmds, vy.seq, vy.deps, inv, hyx, hj, hcf', hyv,
              fun i hi b4 c4 s4 d4 w4 h => hpre ⟨i, hi, b4, c4, s4, d4, w4, h⟩⟩)
      · obtain ⟨pi, vi, bi, hei⟩ := hi
        obtain ⟨vv, hvv⟩ := ownInit_of S hR (p := pi) (Or.inl ⟨vi, bi, hei⟩)
        have hrep := WaitFast.ownRep_reachable S hR y _ c' s' d' vv hvv
        subst hrep
        have hcf' : conflictBatch c' v.cmds = true := by rw [← e1]; exact hcf
        have hyq : Bl S x v y.q :=
          Or.inr (Or.inl ⟨y, _, c', s', d', ⟨c', s', d'⟩, hyx, hvv, hcf', hxd, hyv⟩)
        rcases hb with ⟨hyQ, hle⟩ | ⟨p, k, hwk, hk⟩
        · -- Lemma 11's count: `y.q` and the replies outside `rset`
          refine many (y.q :: outR Q) (List.nodup_cons.mpr ⟨fun h => hyQ (hNq _ h), hNn⟩) ?_
            (fun p hp => ?_)
          · simp only [List.length_cons]
            rw [hQl] at hNl hle; unfold slowQuorum at hNl hle; ep_n; omega
          · rcases List.mem_cons.mp hp with rfl | hp
            · exact hyq
            · exact hNb p hp
        · -- Lemma 12's count: `y.q` and the Waiting's `rset`
          obtain ⟨Q', b6, ⟨hQl', hQn', hQm'⟩, h57, hkQ⟩ := waitingQ_reachable S hR p y k hwk
          have hRn : ((rset Q').map (·.acceptorId)).Nodup :=
            ((List.filter_sublist (l := Q')).map _).nodup hQn'
          have hRb : ∀ q ∈ (rset Q').map (·.acceptorId), Bl S x v q := by
            intro q hq
            obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
            have hmq := (List.mem_filter.mp hm).1
            have hf2 := (List.mem_filter.mp hm).2
            simp only [Bool.and_eq_true, beq_iff_eq, sameDeps] at hf2
            obtain ⟨⟨hpa, -⟩, hdd⟩ := hf2
            obtain ⟨hrep, hmx, -⟩ := hQm' m hmq
            obtain ⟨b7, h4⟩ := rok4_reachable S hR m hrep hpa
            rw [hmx] at h4
            obtain ⟨e5, -, e6⟩ := initUnique_reachable S hR _ y.q y _ c' _ s' _ d'
              (Or.inl ⟨_, b7, h4⟩) (Or.inl ⟨_, _, hvv⟩)
            rw [hdd, e5, e6] at h4
            exact Or.inr (Or.inl ⟨y, b7, c', _, d', ⟨c', m.seq, d'⟩, hyx, h4, hcf', hxd, hyv⟩)
          have hyR : y.q ∉ (rset Q').map (·.acceptorId) := by
            intro h
            obtain ⟨m, hm, he⟩ := List.mem_map.mp h
            exact h57.2 (List.mem_map.mpr ⟨m, (List.mem_filter.mp hm).1, he⟩)
          refine many (y.q :: (rset Q').map (·.acceptorId)) (List.nodup_cons.mpr ⟨hyR, hRn⟩) ?_
            (fun q hq => ?_)
          · simp only [List.length_cons, List.length_map]
            rw [hkQ] at hk; unfold slowQuorum at hk; ep_n; omega
          · rcases List.mem_cons.mp hq with rfl | hq
            · exact hyq
            · exact hRb q hq
  · -- l. 76-78: a decided late reply
    have hvb : m.vballot < b' := by have := hvbs m hrep; rw [hmb] at this; exact this
    have hiss := rep_issued hR hrep hms
    rw [hmx] at hiss
    exact iss _ _ hvb hiss

theorem fg_static {S : Sys C} (hR : Reachable S) (hJ : JustInv S) (hA : AChosen S) {x : InstId}
    {v : Val C} (hX : XF S x v) (hM : ¬ ManyBl S x v)
    (hFA : ∀ q b w, evAt S q (.committed x b w) → w = v) :
    (∀ b w, acceptIssued S x b w → w = v) ∧ (∀ b w, commitIssued S x b w → w = v) := by
  have key : ∀ k : Nat, ∀ b' : Int, b' < k → ∀ w, acceptIssued S x b' w → w = v := by
    intro k
    induction k with
    | zero =>
      intro b' hb w hw
      exact fg_step hR hJ hA hX hM hFA (fun hge => absurd hge (by omega)) hw
    | succ k ih =>
      intro b' hb w hw
      exact fg_step hR hJ hA hX hM hFA (fun _ c hc u hu => ih c (by omega) u hu) hw
  have acc : ∀ b w, acceptIssued S x b w → w = v := fun b w hw =>
    key (b.toNat + 1) b (by have := Int.self_le_toNat b; omega) w hw
  refine ⟨acc, fun b w hc => ?_⟩
  rcases hA x b w hc with hf | ⟨b0, -, hs⟩
  · exact fast_eq hR hX hf
  · exact acc b0 w (slow_acc hs)

/-! ## The induction -/

theorem fg_succ {S S' : Sys C} (hR : Reachable S) (hJ' : JustInv S') (hG : FG S)
    (hA : AChosen S) (hc : chosenSafe S) (hf : fastSafe S) (hs : Step S S') : FG S' := by
  have hR' : Reachable S' := by
    obtain ⟨t, hr⟩ := hR
    exact ⟨t, Reach.step _ _ _ hr hs⟩
  have hA' := aChosen_step hR hA hc hf hs
  have hGr := hs.grows
  have lift : ∀ a ∈ S.evs, a ∈ S'.evs := fun a h => hGr.evs.subset h
  intro x v hX hM
  have hM0 : ¬ ManyBl S x v := fun ⟨B, h1, h2, h3⟩ =>
    hM ⟨B, h1, h2, fun p hp => bl_mono hGr (h3 p hp)⟩
  have hX0 : (x.q, Ev.preAccepted x (x.q : Int) v.cmds v.seq v.deps v) ∈ S.evs → XF S x v :=
    fun h => ⟨h, fun w hw => hX.2.1 w (lift _ hw), fun m hm => hX.2.2 m (recReply_mono hGr hm)⟩
  have hFA : ∀ q b w, evAt S' q (.committed x b w) → w = v := by
    intro q b w hq
    rcases cho_step hR hA hc hf hs x b w (Or.inr ⟨q, hq⟩) with (hfc | ⟨b0, -, hs0⟩) | hfc
    · exact fast_eq hR' hX (lift _ hfc)
    · rcases Classical.em ((x.q, Ev.preAccepted x (x.q : Int) v.cmds v.seq v.deps v) ∈ S.evs)
        with hin | hin
      · exact (hG x v (hX0 hin) hM0).1 b0 w (slow_acc hs0)
      · exfalso
        obtain ⟨p, hp⟩ := slow_ev hs0
        exact own_new hR hs hX.1 hin p _ hp rfl
    · exact fast_eq hR' hX hfc
  exact fg_static hR' hJ' hA' hX hM hFA

theorem fg_init (t : Bool) : FG (Sys.init (C := C) t) := by
  intro x v _ _
  refine ⟨fun b w h => ?_, fun b w h => ?_⟩
  · rcases h with ⟨l, fr, to, hm⟩ | ⟨p, he⟩
    · simp [Sys.init] at hm
    · simp [Sys.init, evAt] at he
  · rcases h with ⟨l, fr, to, hm⟩ | ⟨p, he⟩
    · simp [Sys.init] at hm
    · simp [Sys.init, evAt] at he

/-- **`FG` and A-chosen of every reachable system**, given `JustInv` and `FX` of every reachable
system. -/
theorem fgA_reachable (hJ : ∀ S : Sys C, Reachable S → JustInv S)
    (hFX : ∀ S : Sys C, Reachable S → FX S) : ∀ S : Sys C, Reachable S → FG S ∧ AChosen S :=
  reachable_induction _ (fun t => ⟨fg_init t, aChosen_init t⟩) (fun S S' hR hI hs => by
    have hf := fastSafe_of_fg hR (hFX S hR) hI.1
    have hc := chosenSafe_of_fast hR (hJ S hR) hI.2 hf
    have hR' : Reachable S' := by
      obtain ⟨t, hr⟩ := hR
      exact ⟨t, Reach.step _ _ _ hr hs⟩
    exact ⟨fg_succ hR (hJ S' hR') hI.1 hI.2 hc hf hs, aChosen_step hR hI.2 hc hf hs⟩)

end laws

end FG

open FG Safe in
/-- **Paxos safety, Agreement, `ackSound` and Visibility of every reachable system**, given
`JustInv` and `FX` of every reachable system (Safe.lean's history-only hypotheses). -/
theorem safety_of_just [LawfulEpCmd C] (hJ : ∀ S : Sys C, Reachable S → JustInv S)
    (hFX : ∀ S : Sys C, Reachable S → FX S) (S : Sys C) (hR : Reachable S) :
    chosenSafe S ∧ fastSafe S ∧ agreement S ∧ ackSound S ∧ visibility S := by
  obtain ⟨hG, hA⟩ := fgA_reachable hJ hFX S hR
  have hf := fastSafe_of_fg hR (hFX S hR) hG
  have hc := chosenSafe_of_fast hR (hJ S hR) hA hf
  have hag := agreement_of hc hf hA
  exact ⟨hc, hf, hag, ackSound_of_safe S hR hc hf hA, visibility_of_agreement S hR hag⟩

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
