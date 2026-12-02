/-
**VC** (an earlier pre-accept or validation is covered by a later pre-accept), for `visibility`
(Inv. 2; /shared/tmp/zeldovich-proving-3/i76/h135/design.md): when replica `p` pre-accepted or
validated `x` with payload `c` and LATER pre-accepted `x' ≠ x` with a conflicting payload `c'`, the
later pre-accept reported `x` in its deps. Cover.lean's `preAcceptsCover` argument, with the earlier
event any registering one (`Ev.regOf`): the later pre-accept ran `updateAttributes` over the
pre-state's conflicts map (`PAOK`), which registers the earlier payload (`RegInv`), so `ua_cover`. Both
in one step is impossible: a validating step has no other pre-accept or validation (`VO`,
ValidateFinds.lean), and a step's pre-accepts are of one instance (`PAOne`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.ValidateFinds
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Cover

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

namespace VisC

open VF

/-- A step: no new event, or the events of replica `i`'s outputs `os` appended, `os` both `PAOK`
(Deps.lean) and `VO` (ValidateFinds.lean). -/
theorem step_pv {S S' : Sys C} (hR : Reachable S) (hs : Step S S') :
    S'.evs = S.evs ∨ ∃ i os, S'.evs = S.evs ++ os.filterMap (fun o => (Out.evOf o).map (i, ·)) ∧
      PAOK (S.rs i) os ∧ PAOne os ∧ VO (S.rs i) os := by
  have hN := namesInv_reachable S hR
  have hD := depsInv_reachable S hR
  cases hs with
  | propose i alive props _ _ _ =>
    exact Or.inr ⟨i, _, by rw [Sys.apply_evs], (hPropose_paok (S.rs i) alive props).1,
      (hPropose_paok (S.rs i) alive props).2, Or.inl (hPropose_nv (S.rs i) alive props)⟩
  | deliver fr to alive m rest _ hnet =>
    have hmem : (fr, to, m) ∈ S.sent :=
      (ballotInv_reachable S hR).net fr to m (by rw [hnet]; exact List.mem_cons_self ..)
    refine Or.inr ⟨to, (hMsg (S.rs to) alive m).2, by rw [Sys.apply_evs], ?_⟩
    have hpa : PAOK (S.rs to) (hMsg (S.rs to) alive m).2 ∧ PAOne (hMsg (S.rs to) alive m).2 := by
      cases m
      case preAccept pm => exact hPreAccept_paok (S.rs to) pm (preAccept_dok hR hD hmem)
      all_goals exact paok_noPA (hMsg_nk (hN.st to) alive _ (hN.msg fr to _ hmem)
        (fun _ h => by cases h)).2
    have hvo : VO (S.rs to) (hMsg (S.rs to) alive m).2 := by
      cases m with
      | prepare pm => exact VO.of_nr (hPrepare_nr _ pm)
      | prepareReply pm => exact hPrepareReply_vo _ alive pm
      | preAccept pm => exact Or.inl (hPreAccept_nv _ pm)
      | preAcceptReply pm => exact VO.of_nr (hPreAcceptReply_nr _ alive pm)
      | accept am => exact VO.of_nr (hAccept_nr _ am)
      | acceptReply am => exact VO.of_nr (hAcceptReply_nr _ alive am)
      | commit am => exact VO.of_nr (hCommit_nr _ alive am)
      | validate am => exact hValidate_vo _ am
      | validateOK vm => exact VO.of_nr (hValidateOK_nr _ alive vm)
      | waiting w => exact VO.of_nr (hWaiting_nr _ alive w)
    exact ⟨hpa.1, hpa.2, hvo⟩
  | lose fr to m rest _ => exact Or.inl rfl
  | recover i alive x _ _ hx =>
    exact Or.inr ⟨i, _, by rw [Sys.apply_evs],
      (paok_noPA (τ := S.rs i) (hRecover_nk (hN.st i) alive x (Int.le_trans hx ((hN.st i).2 x.q))).2).1,
      (paok_noPA (τ := S.rs i) (hRecover_nk (hN.st i) alive x (Int.le_trans hx ((hN.st i).2 x.q))).2).2,
      VO.of_nr (hRecover_nr _ alive x)⟩
  | beLeader i _ => exact Or.inl rfl

/-- **VC** on list splits: every registering event of `p` before `p`'s pre-accept of `x'` is
covered by it. -/
def VCP (S : Sys C) : Prop :=
  ∀ L1 L2 p x' b' c' s' d' w', S.evs = L1 ++ (p, Ev.preAccepted x' b' c' s' d' w') :: L2 →
    ∀ e x c, (p, e) ∈ L1 → e.regOf = some (x, c) → x ≠ x' → conflictBatch c c' = true →
      inDeps w'.deps x = true

variable [LawfulEpCmd C]

/-- Two registering outputs of one step: both pre-accepts (then of one instance), or impossible. -/
theorem two_new {τ : RState C} {os : List (Out C)} (hone : PAOne os) (hvo : VO τ os)
    {e : Ev C} {x x' : InstId} {c : List C} {b' : Int} {c' : List C} {s' : Int} {d' : List Int}
    {w' : Val C} (he : Out.ev e ∈ os) (hr : e.regOf = some (x, c))
    (hp : Out.ev (Ev.preAccepted x' b' c' s' d' w') ∈ os) : x = x' := by
  cases e with
  | preAccepted y b c0 s0 d0 v0 =>
    simp only [Ev.regOf, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact hone _ _ _ _ _ _ _ _ _ _ _ _ he hp
  | validated y b c0 s0 d0 inv =>
    exfalso
    rcases hvo with hnv | ⟨x0, A, B, b0, c1, s1, D1, σ0, -, hos, hA, hB⟩
    · exact absurd (hnv _ he) (by simp [Ev.isV])
    · rw [hos] at hp
      rcases List.mem_append.mp hp with h | h
      · have := hA _ h; simp [Out.regOf, Ev.regOf] at this
      · rcases List.mem_cons.mp h with h | h
        · cases h
        · have := hB _ h; simp [Out.regOf, Ev.regOf] at this
  | _ => simp [Ev.regOf] at hr

theorem VCP.step {S S' : Sys C} (hR : Reachable S) (hI : VCP S) (hs : Step S S') : VCP S' := by
  rcases step_pv hR hs with he | ⟨i, os, hev, hok, hone, hvo⟩
  · intro L1 L2 p x' b' c' s' d' w' heq
    rw [he] at heq; exact hI L1 L2 p x' b' c' s' d' w' heq
  intro L1 L2 p x' b' c' s' d' w' heq
  rw [hev] at heq
  have hnew : ∀ M, L1 = S.evs ++ M →
      os.filterMap (fun o => (Out.evOf o).map (i, ·)) =
        M ++ (p, Ev.preAccepted x' b' c' s' d' w') :: L2 →
      ∀ e x c, (p, e) ∈ L1 → e.regOf = some (x, c) → x ≠ x' → conflictBatch c c' = true →
        inDeps w'.deps x = true := by
    intro M hL1 hN e x c he hr hne hcf
    have hin : (p, Ev.preAccepted x' b' c' s' d' w') ∈
        os.filterMap (fun o => (Out.evOf o).map (i, ·)) := by rw [hN]; simp
    obtain ⟨rfl, hin2⟩ := fm_mem.mp hin
    rw [hL1] at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨-, σ, s0, d0, hregs, hd0, hv⟩ := hok _ _ _ _ _ _ hin2
      have hreg := regInv_reachable S hR p e x c he hr
      have hq : x.q < nR := by
        have := ev_row_lt hR he; rwa [regOf_inst hr] at this
      rw [hv]
      refine ua_cover (fun cmd hcmd => ?_) hcf hq hd0.1
      rw [hregs]; exact hreg cmd hcmd
    · have he' : (p, e) ∈ os.filterMap (fun o => (Out.evOf o).map (p, ·)) := by
        rw [hN]; exact List.mem_append_left _ he
      exact absurd (two_new hone hvo (fm_mem.mp he').2 hr hin2) hne
  rcases List.append_eq_append_iff.mp heq with ⟨a', hL1, hN⟩ | ⟨c'', hS, hN⟩
  · exact hnew a' hL1 hN
  · cases c'' with
    | nil =>
      simp only [List.nil_append] at hN
      simp only [List.append_nil] at hS
      exact hnew [] (by simp [hS]) hN.symm
    | cons a c3 =>
      simp only [List.cons_append, List.cons.injEq] at hN
      obtain ⟨rfl, rfl⟩ := hN
      exact hI L1 _ p x' b' c' s' d' w' hS

theorem vcp_reachable : ∀ S : Sys C, Reachable S → VCP S :=
  reachable_induction _ (fun t L1 L2 p x' b' c' s' d' w' h => by simp [Sys.init] at h)
    (fun _ _ hR hI hs => hI.step hR hs)

end VisC

open VisC in
/-- **VC** by history index: `p`'s registering event of `x` (a pre-accept or validation with payload
`c`) at index `j`, `p`'s pre-accept of `x' ≠ x` with a conflicting payload at a later index `i`:
the later one reported `x` in its deps. -/
theorem vc_reachable [LawfulEpCmd C] (S : Sys C) (hR : Reachable S) {p : Nat} {x x' : InstId}
    {e : Ev C} {c c' : List C} {b' s' : Int} {d' : List Int} {w' : Val C} {i j : Nat}
    (hji : j < i) (hj : S.evs[j]? = some (p, e)) (hr : e.regOf = some (x, c))
    (hi : S.evs[i]? = some (p, Ev.preAccepted x' b' c' s' d' w')) (hne : x ≠ x')
    (hcf : conflictBatch c c' = true) : inDeps w'.deps x = true := by
  obtain ⟨hil, hiv⟩ := List.getElem?_eq_some_iff.mp hi
  have hsplit : S.evs = S.evs.take i ++ (p, Ev.preAccepted x' b' c' s' d' w') ::
      S.evs.drop (i + 1) := by
    conv => lhs; rw [← List.take_append_drop i S.evs]
    rw [List.drop_eq_getElem_cons hil, hiv]
  have hmem : (p, e) ∈ S.evs.take i := by
    have : (S.evs.take i)[j]? = some (p, e) := by rw [List.getElem?_take_of_lt hji]; exact hj
    exact List.mem_of_getElem? this
  exact vcp_reachable S hR _ _ p x' b' c' s' d' w' hsplit e x c hmem hr hne hcf

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
