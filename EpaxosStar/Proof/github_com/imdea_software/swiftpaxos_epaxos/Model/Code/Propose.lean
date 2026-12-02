/-
`InvExec` under `handlePropose` (`CStep.propose`; the InvExec part of `Epaxos/`'s `HPropose.lean`
and `ProposeChan.lean`): the batch leaves the channel (each of its ops once there: `chanOnce`), the
new instance (unless the row is full) is owned by the batch, which its leader holds, and whose
payload its leader pre-accepts. The new instance is fresh: no event, message, owner or bookkeeping
names it before (`NamesInv`, `ownerName`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.ExecHandle

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
variable [EpN]

open github_com.imdea_software.swiftpaxos_epaxos.kvs

namespace ExecOrd

/-! ## Lists -/

theorem nodup_mem_diff {α : Type} [DecidableEq α] {a : α} :
    ∀ {l₁ : List α} (l₂ : List α), l₁.Nodup → a ∈ l₁.diff l₂ → a ∉ l₂
  | _, [], _, _, h => by simp at h
  | l₁, b :: l₂, hn, h, hm => by
    rw [List.diff_cons] at h
    rcases List.mem_cons.mp hm with e | hm
    · subst e
      exact hn.not_mem_erase ((List.diff_subset _ _) h)
    · exact nodup_mem_diff l₂ (hn.erase b) h hm

theorem nodup_map_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _, _, hx, _, _, _ => by cases hx
  | a :: l, h, x, hx, y, hy, he => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (by rw [he]; exact List.mem_map_of_mem hy') h.1
    · exact absurd (by rw [← he]; exact List.mem_map_of_mem hx') h.1
    · exact nodup_map_inj h.2 x hx' y hy' he

/-- The cids of a channel are distinct (from `chanOnce`). -/
theorem chan_nodup {S : CSys} (hX : InvExec S) (i : Nat) :
    ((S.proposeChan i).map (·.cid)).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  intro a b ha hb hab hc
  have := (hX.chanOnce i i a b _ _ (List.getElem?_eq_getElem ha) (List.getElem?_eq_getElem hb) hc).2
  omega

/-- `chanOnce` from distinct cids in each channel and across channels. -/
theorem chanOnce_of {C : Nat → List (Proposal WCmd)} (hnd : ∀ j, ((C j).map (·.cid)).Nodup)
    (hdis : ∀ j1 j2 (p1 p2 : Proposal WCmd), j1 ≠ j2 → p1 ∈ C j1 → p2 ∈ C j2 → p1.cid ≠ p2.cid) :
    ∀ (i j n m : Nat) (p p' : Proposal WCmd), (C i)[n]? = some p → (C j)[m]? = some p' →
      p.cid = p'.cid → i = j ∧ n = m := by
  intro i j n m p p' h1 h2 h3
  by_cases hij : i = j
  · subst hij
    refine ⟨rfl, ?_⟩
    have ha : n < ((C i).map (·.cid)).length := by
      simpa using (List.getElem?_eq_some_iff.mp h1).1
    have hm1 : ((C i).map (·.cid))[n]? = some p.cid := by rw [List.getElem?_map, h1]; rfl
    have hm2 : ((C i).map (·.cid))[m]? = some p'.cid := by rw [List.getElem?_map, h2]; rfl
    rw [h3, ← hm2] at hm1
    exact (List.Nodup.getElem?_inj ha (hnd i)).mp hm1
  · exact absurd h3 (hdis i j p p' hij (List.mem_of_getElem? h1) (List.mem_of_getElem? h2))

/-! ## The new instance is fresh -/

section
variable {S : CSys} (hR : Reachable S.core) {i : Nat}
include hR

theorem newInst_fresh : ¬ okName (ownerCrt S.core) (CSys.newInst (S.core.rs i)) := by
  have hN := namesInv_reachable S.core hR
  intro h
  simp only [okName, ownerCrt, CSys.newInst] at h
  rw [hN.id i] at h
  have hl := hN.low i i
  omega

theorem newInst_q : (CSys.newInst (S.core.rs i)).q = i :=
  (namesInv_reachable S.core hR).id i

theorem newInst_noOwnInit {c : List WCmd} {s : Int} {d : List Int} :
    ¬ OwnInit S.core (CSys.newInst (S.core.rs i)) c s d := by
  rintro ⟨v, hv⟩
  exact newInst_fresh hR ((namesInv_reachable S.core hR).ev _ _ hv)

theorem newInst_notCommitted {v : Val WCmd} :
    ¬ S.committedVal (CSys.newInst (S.core.rs i)) v := by
  rintro ⟨b, ⟨l, fr, to, hm⟩ | ⟨p, he⟩⟩
  · exact newInst_fresh hR ((namesInv_reachable S.core hR).msg _ _ _ hm)
  · exact newInst_fresh hR ((namesInv_reachable S.core hR).ev _ _ he)

end

/-! ## `handlePropose`'s outputs -/

/-- `hPropose`'s pre-accept is of the new instance, with the batch's commands. -/
theorem hPropose_pa' (τ : RState WCmd) (alive : Nat → Bool) (props : List (Proposal WCmd))
    {x : InstId} {b : Int} {c : List WCmd} {s : Int} {d : List Int} {v : Val WCmd}
    (ho : Out.ev (.preAccepted x b c s d v) ∈ (hPropose τ alive props).2) :
    ¬ CSys.rowFull τ ∧ x = CSys.newInst τ ∧ c = props.map (·.cmd) := by
  unfold hPropose at ho
  split at ho
  · cases ho
  · rename_i hc
    unfold startPhase1 at ho
    dsimp only at ho
    rcases List.mem_append.mp ho with ho | ho
    · simp only [List.mem_singleton, Out.ev.injEq, Ev.preAccepted.injEq] at ho
      obtain ⟨rfl, -, rfl, -⟩ := ho
      exact ⟨hc, rfl, rfl⟩
    · obtain ⟨q, _, h⟩ := mem_sendAll.mp ho; cases h

/-- After `hPropose`, the leader's `crtInstance` reached the new instance. -/
theorem hPropose_crt (τ : RState WCmd) (alive : Nat → Bool) (props : List (Proposal WCmd))
    (hrf : ¬ CSys.rowFull τ) :
    τ.crtInstance τ.id + 1 ≤ (hPropose τ alive props).1.crtInstance τ.id := by
  have hrf' : ¬ (τ.crtInstance τ.id + 1 ≥ (MAX_INSTANCE : Int) - 1) := hrf
  unfold hPropose
  rw [if_neg hrf']
  dsimp only
  have hm := (Mono.refl ({ τ with crtInstance := upd τ.crtInstance τ.id (τ.crtInstance τ.id + 1) } :
    RState WCmd)).startPhase1 alive (props.map (·.cmd)) ⟨τ.id, (τ.crtInstance τ.id + 1).toNat⟩ props
  have := hm.crt τ.id
  simp only [upd_same] at this
  exact this

/-! ## The step -/

theorem invExec_propose {S : CSys} (hP : PHyp) (h0 : PH S) (hX : InvExec S) {i : Nat}
    {alive : Nat → Bool} {batch : List (Proposal WCmd)} (hi : i < nR)
    (hsub : batch.Subperm (S.proposeChan i)) (hbne : batch ≠ [])
    (hnone : ∀ p ∈ batch, EpCmd.isNone p.cmd = false) :
    InvExec (S.propose i alive batch) := by
  generalize hσ : S.core.rs i = σ
  have hRc : Reach S.core (S.core.apply i (hPropose σ alive batch).1 (hPropose σ alive batch).2) := by
    rw [← hσ]; exact reach_one (propose_core_step S.core i alive batch hi hbne hnone)
  generalize hS' : S.propose i alive batch = S'
  have ecore : S'.core = S.core.apply i (hPropose σ alive batch).1 (hPropose σ alive batch).2 := by
    subst hS' hσ; unfold CSys.propose CSys.handle; dsimp only; try (first | rfl | (split <;> rfl))
  have eown : S'.owner = if CSys.rowFull σ then S.owner
      else upd S.owner (CSys.newInst σ) (some batch) := by
    subst hS' hσ; unfold CSys.propose CSys.handle; dsimp only; split <;> rfl
  have eops : S'.ops = S.ops := by
    subst hS' hσ; unfold CSys.propose CSys.handle; dsimp only; try (first | rfl | (split <;> rfl))
  have echan : S'.proposeChan = upd S.proposeChan i ((S.proposeChan i).diff batch) := by
    subst hS' hσ; unfold CSys.propose CSys.handle; dsimp only
    have := hPropose_rpro (S.core.rs i) alive batch
    try (split <;> (simp only [this, List.append_nil, upd_same, upd_upd_same]))
  have eob : S'.outbox = upd S.outbox i
      (fun to => S.outbox i to ++ (hPropose σ alive batch).2.filterMap (Out.sendTo to)) := by
    subst hS' hσ; unfold CSys.propose CSys.handle; dsimp only; try (first | rfl | (split <;> rfl))
  have efld : S'.execLog = S.execLog ∧ S'.execCur = S.execCur ∧ S'.execIdx = S.execIdx ∧
      S'.store = S.store ∧ S'.execedUpTo = S.execedUpTo ∧ S'.gexec = S.gexec ∧
      S'.fired = S.fired := by
    subst hS'; unfold CSys.propose CSys.handle; dsimp only
    try (split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have hRc' : Reach S.core S'.core := by rw [ecore]; exact hRc
  have hR' : Reachable S'.core := reachable_of_reach h0.reach hRc'
  have h0' : PH S' := PH.of hP hR'
  have hσi : σ.id = i := by rw [← hσ]; exact (namesInv_reachable S.core h0.reach).id i
  have hq : (CSys.newInst σ).q = i := by rw [← hσ]; exact newInst_q h0.reach
  have hrs : ∀ p, S'.core.rs p = if p = i then (hPropose σ alive batch).1 else S.core.rs p := by
    intro p; rw [ecore, Sys.apply_rs, upd_apply]
  have hcv : ∀ x v, S.committedVal x v → S'.committedVal x v :=
    fun x v h => committedVal_mono hRc' h
  -- the new instance is fresh
  have hfresh_own : S.owner (CSys.newInst σ) = none := by
    cases h : S.owner (CSys.newInst σ) with
    | none => rfl
    | some ps =>
      have := hX.ownerName _ ps h
      rw [← hσ] at this
      exact absurd this (newInst_fresh (S := S) (i := i) h0.reach)
  have hfresh_cv : ∀ v, ¬ S.committedVal (CSys.newInst σ) v := by
    intro v; rw [← hσ]; exact newInst_notCommitted h0.reach
  -- the slots' ops
  have hso : ∀ s, S'.slotOp s = if ¬ CSys.rowFull σ ∧ s.1 = CSys.newInst σ then batch[s.2]?
      else S.slotOp s := by
    intro s
    simp only [CSys.slotOp, eown]
    split
    · rename_i hrf
      rw [if_neg (fun h => h.1 hrf)]
    · rename_i hrf
      rw [upd_apply]
      by_cases he : s.1 = CSys.newInst σ
      · rw [if_pos he, if_pos ⟨hrf, he⟩]; rfl
      · rw [if_neg he, if_neg (fun h => he h.2)]
  have hso_old : ∀ s p, S.slotOp s = some p → s.1 ≠ CSys.newInst σ := by
    intro s p h e
    simp only [CSys.slotOp, e, hfresh_own] at h; cases h
  -- the batch's cids are distinct, and the batch is in the channel
  have hchnd := chan_nodup hX i
  have hbnd : (batch.map (·.cid)).Nodup := by
    obtain ⟨l, hp, hs⟩ := hsub
    exact ((hp.map (·.cid)).nodup_iff).mp ((hs.map (·.cid)).nodup hchnd)
  have hbch : ∀ p ∈ batch, p ∈ S.proposeChan i := fun p hp => hsub.subset hp
  -- the bookkeeping holding proposals
  have hcp : ∀ p x w' lb' ps, (S'.core.rs p).inst x = some w' → w'.lb = some lb' →
      lb'.clientProposals = some ps → cpAt (S.core.rs p) x ps ∨
        (p = i ∧ ¬ CSys.rowFull σ ∧ x = CSys.newInst σ ∧ ps = batch) := by
    intro p x w' lb' ps h1 h2 h3
    rw [hrs] at h1
    split at h1
    · rename_i he; subst he
      rcases hPropose_cpk σ alive batch x w' lb' ps h1 h2 h3 with h | ⟨a, b, c⟩
      · left; rw [hσ]; exact h
      · right; refine ⟨rfl, a, ?_, c⟩
        rw [b]; rfl
    · exact Or.inl ⟨w', lb', h1, h2, h3⟩
  have hdead : ∀ x, S.propDead x → S'.propDead x := by
    intro x hd
    obtain ⟨⟨v, h1, h2⟩, h4⟩ := hd
    refine ⟨⟨v, hcv _ _ h1, h2⟩, fun w' lb' hw' hlb' => ?_⟩
    cases hc : lb'.clientProposals with
    | none => rfl
    | some ps =>
      rcases hcp x.q x w' lb' ps hw' hlb' hc with ⟨w, lb, hw, hlb, hps⟩ | ⟨-, -, hx, -⟩
      · rw [h4 w lb hw hlb] at hps; cases hps
      · exact (hfresh_cv v (by rw [← hx]; exact h1)).elim
  have hoi : ∀ x c s d, OwnInit S'.core x c s d → ∃ ps, S'.owner x = some ps ∧
      c = ps.map (·.cmd) := by
    intro x c s d h
    obtain ⟨v, hv⟩ := h
    rw [ecore, Sys.apply_evs] at hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨ps, h1, h2⟩ := hX.ownerInit x c s d ⟨v, hv⟩
      have hx : x ≠ CSys.newInst σ := fun e => by rw [e, hfresh_own] at h1; cases h1
      refine ⟨ps, ?_, h2⟩
      rw [eown]; split
      · exact h1
      · rw [upd_other _ _ _ _ hx]; exact h1
    · obtain ⟨o, ho, he⟩ := List.mem_filterMap.mp hv
      cases o with
      | ev e =>
        simp only [Out.evOf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨-, rfl⟩ := he
        obtain ⟨hrf, hx, hc⟩ := hPropose_pa' σ alive batch ho
        refine ⟨batch, ?_, hc⟩
        rw [eown, if_neg hrf, hx, upd_same]
      | send => simp [Out.evOf] at he
      | repropose => simp [Out.evOf] at he
  have hchE : (S.proposeChan i).Nodup := by
    unfold List.Nodup
    have := hchnd; unfold List.Nodup at this; rw [List.pairwise_map] at this
    exact this.imp (fun h e => h (congrArg (·.cid) e))
  have hmono : Mono σ (hPropose σ alive batch).1 := Mono.hPropose (Mono.refl σ) alive batch
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := efld
  refine invExec_core h0 h0' hX hRc' e1 e2 e3 e4 e5 e6 e7 eops (fun k e he => ?_)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the executed slots keep their ops
    obtain ⟨-, -, -, ⟨p, hp, -⟩, -⟩ := hX.gEntry k e he
    rw [hso, if_neg (fun h => hso_old _ _ hp h.2)]
  · -- outboxSuffix
    intro fr to
    rw [ecore, Sys.apply_net, eob]
    obtain ⟨W, hW⟩ := hX.outboxSuffix fr to
    rw [hW, upd_apply]
    split
    · rename_i he; subst he; exact ⟨W, by simp⟩
    · exact ⟨W, by simp⟩
  · -- slotsVal
    exact slotsVal_of hR' hoi
  · -- ownerInit
    exact hoi
  · -- ownerOps
    intro x ps h
    rw [eops]
    rw [eown] at h
    split at h
    · exact hX.ownerOps x ps h
    · rw [upd_apply] at h
      split at h
      · rename_i hx
        simp only [Option.some.injEq] at h
        subst h
        intro p hp
        rw [hx, hq]; exact hX.chanOps i p (hbch p hp)
      · exact hX.ownerOps x ps h
  · -- tokSlot
    intro s s' p p' hne h1 h2 h3
    rw [hso] at h1 h2
    split at h1 <;> split at h2
    · rename_i c1 c2
      have hm1 : (batch.map (·.cid))[s.2]? = some p.cid := by rw [List.getElem?_map, h1]; rfl
      have hm2 : (batch.map (·.cid))[s'.2]? = some p'.cid := by rw [List.getElem?_map, h2]; rfl
      rw [h3, ← hm2] at hm1
      have ha : s.2 < (batch.map (·.cid)).length := by
        simpa using (List.getElem?_eq_some_iff.mp h1).1
      have := (List.Nodup.getElem?_inj ha hbnd).mp hm1
      exact absurd (Prod.ext (c1.2.trans c2.2.symm) this) hne
    · exact Or.inr (hdead _ (hX.tokChan i p s' p' (hbch p (List.mem_of_getElem? h1)) h2 h3.symm))
    · exact Or.inl (hdead _ (hX.tokChan i p' s p (hbch p' (List.mem_of_getElem? h2)) h1 h3))
    · exact (hX.tokSlot s s' p p' hne h1 h2 h3).imp (hdead _) (hdead _)
  · -- tokChan
    intro j p s p' h1 h2 h3
    rw [echan, upd_apply] at h1
    rw [hso] at h2
    split at h1
    · rename_i hj; subst hj
      have hpc : p ∈ S.proposeChan j := List.diff_subset _ _ h1
      have hpb : p ∉ batch := nodup_mem_diff batch hchE h1
      split at h2
      · have hp'b := List.mem_of_getElem? h2
        have := nodup_map_inj hchnd p' (hbch p' hp'b) p hpc h3
        subst this; exact absurd hp'b hpb
      · exact hdead _ (hX.tokChan j p s p' hpc h2 h3)
    · rename_i hj
      split at h2
      · have hp'c := hbch p' (List.mem_of_getElem? h2)
        obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp h1
        obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp hp'c
        exact absurd (hX.chanOnce j i n m p p' hn hm h3.symm).1 hj
      · exact hdead _ (hX.tokChan j p s p' h1 h2 h3)
  · -- chanOnce
    rw [echan]
    have hmem : ∀ j p, p ∈ upd S.proposeChan i ((S.proposeChan i).diff batch) j →
        p ∈ S.proposeChan j := by
      intro j p h
      rw [upd_apply] at h
      split at h
      · rename_i e; subst e; exact List.diff_subset _ _ h
      · exact h
    refine chanOnce_of (fun j => ?_) (fun j1 j2 p1 p2 hne h1 h2 hc => ?_)
    · rw [upd_apply]
      split
      · exact (List.Sublist.map (fun p : Proposal WCmd => p.cid)
          (List.diff_sublist (S.proposeChan i) batch)).nodup (chan_nodup hX i)
      · exact chan_nodup hX j
    · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp (hmem _ _ h1)
      obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp (hmem _ _ h2)
      exact hne (hX.chanOnce j1 j2 n m p1 p2 hn hm hc).1
  · -- chanOps
    intro j p h
    rw [eops]
    rw [echan, upd_apply] at h
    split at h
    · rename_i e; subst e; exact hX.chanOps _ p (List.diff_subset _ _ h)
    · exact hX.chanOps j p h
  · -- ownerLb
    intro r x w lb ps h1 h2 h3
    rcases hcp r x w lb ps h1 h2 h3 with h | ⟨hr, hrf, hx, hps⟩
    · obtain ⟨r0, lb0, a, b, c⟩ := h
      obtain ⟨f1, f2⟩ := hX.ownerLb r x r0 lb0 ps a b c
      refine ⟨f1, ?_⟩
      rw [eown]; split
      · exact f2
      · have hx : x ≠ CSys.newInst σ := fun e => by rw [e, hfresh_own] at f2; cases f2
        rw [upd_other _ _ _ _ hx]; exact f2
    · rw [hr, hx, hps, hq]
      refine ⟨rfl, ?_⟩
      rw [eown, if_neg hrf, upd_same]
  · -- ownerName
    intro x ps h
    rw [hrs]
    have hold : S.owner x = some ps → (x.i : Int) ≤ (if x.q = i then (hPropose σ alive batch).1
        else S.core.rs x.q).crtInstance x.q := by
      intro h'
      have := hX.ownerName x ps h'
      split
      · rename_i e; rw [e] at this ⊢; rw [hσ] at this; exact Int.le_trans this (hmono.crt i)
      · exact this
    rw [eown] at h
    split at h
    · exact hold h
    · rw [upd_apply] at h
      split at h
      · rename_i hrf hx
        rw [hx, hq, if_pos rfl]
        have hc := hPropose_crt σ alive batch hrf
        rw [hσi] at hc
        have hl : -1 ≤ σ.crtInstance i := by
          rw [← hσ]; exact (namesInv_reachable S.core h0.reach).low i i
        simp only [CSys.newInst]
        rw [hσi]
        omega
      · exact hold h

end ExecOrd

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
