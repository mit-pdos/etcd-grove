/-
`InvExec` under the handler steps that are not `handlePropose`: a delivery and a recovery's start
(notes/epaxos-optimized-quorum-plan.md §12.4; after `Epaxos/`'s `ExecHS.lean`/`ExecCommit.lean`).
The core moves by one protocol step (`invExec_core`); the handler's sends go to the outbox; its
re-proposals (`Repro.lean`: batches of distinct live instances, each dropped and committed as a
Nop by the step) go to the replica's channel, every slot of their ops now released; its new
pre-accepts are of payloads some owner already had (`OwnInit`, `Unique.lean`'s `IK`); the
proposals a bookkeeping holds it held before (`PropKeep.lean`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.ExecSimple
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.Repro
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Payload

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
variable [EpN]

open github_com.imdea_software.swiftpaxos_epaxos.kvs

namespace ExecOrd

/-! ## The owners' payloads: a handler pre-accepts only payloads some owner had -/

theorem ownInit_hMsg (S : Sys WCmd) (hR : Reachable S) {fr to : Nat} {m : Msg WCmd}
    {rest : List (Msg WCmd)} (hnet : S.net fr to = m :: rest) (alive : Nat → Bool) :
    IO (OwnInit S) (hMsg (S.rs to) alive m).2 := by
  have hI := initInv_reachable S hR
  have hRp := repInv_reachable S hR
  have hB := ballotInv_reachable S hR
  have hmem : (fr, to, m) ∈ S.sent := hB.net fr to m (by rw [hnet]; exact List.mem_cons_self ..)
  have hR' := hI.st to
  have hM := hI.msg fr to m hmem
  suffices h : IK (OwnInit S) (hMsg (S.rs to) alive m) from h.2
  cases m with
  | prepare pm => exact hPrepare_ik hR' pm
  | prepareReply pm =>
    refine hPrepareReply_ik hR' alive pm hM (fun r lb hr hl e he => ?_)
    obtain ⟨hex, -, hprov⟩ := (hRp.st to pm.x r lb hr hl).1 e he
    refine ⟨hex, ?_⟩
    rcases hprov with ⟨-, hev⟩ | hsn
    · exact hI.ev to _ hev
    · exact hI.msg _ _ _ hsn
  | preAccept pm => exact hPreAccept_ik hR' pm hM
  | preAcceptReply pm => exact hPreAcceptReply_ik hR' alive pm
  | accept am => exact hAccept_ik hR' am
  | acceptReply am => exact hAcceptReply_ik hR' alive am
  | commit am => exact hCommit_ik hR' alive am
  | validate am => exact hValidate_ik hR' am hM
  | validateOK vm => exact hValidateOK_ik hR' alive vm
  | waiting w => exact hWaiting_ik hR' alive w

theorem ownInit_hRecover (S : Sys WCmd) (hR : Reachable S) (i : Nat) (alive : Nat → Bool)
    (x : InstId) : IO (OwnInit S) (hRecover (S.rs i) alive x).2 :=
  (hRecover_ik ((initInv_reachable S hR).st i) alive x).2

theorem ownInit_of_apply {S S0 : Sys WCmd} {i : Nat} {σ : RState WCmd} {outs : List (Out WCmd)}
    (hio : IO (OwnInit S) outs) (hevs : S0.evs = S.evs) {x : InstId} {c : List WCmd} {s : Int}
    {d : List Int} (h : OwnInit (S0.apply i σ outs) x c s d) : OwnInit S x c s d := by
  obtain ⟨v, hv⟩ := h
  rw [Sys.apply_evs] at hv
  rcases List.mem_append.mp hv with hv | hv
  · exact ⟨v, hevs ▸ hv⟩
  · obtain ⟨o, ho, he⟩ := List.mem_filterMap.mp hv
    cases o with
    | ev e =>
      simp only [Out.evOf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact hio _ ho
    | send => simp [Out.evOf] at he
    | repropose => simp [Out.evOf] at he

/-! ## A decided value is a Nop or its owner's batch -/

theorem slotsVal_of {S : CSys} (hR : Reachable S.core)
    (hoi : ∀ x c s d, OwnInit S.core x c s d → ∃ ps, S.owner x = some ps ∧ c = ps.map (·.cmd))
    (x : InstId) (v : Val WCmd) (h : S.committedVal x v) :
    v.cmds = noop ∨ ∃ ps, S.owner x = some ps ∧ v.cmds = ps.map (·.cmd) := by
  obtain ⟨b, hb⟩ := h
  rcases pay_reachable S.core hR x b v (Or.inr hb) with h | ⟨s, d, ho⟩
  · exact Or.inl h
  · exact Or.inr (hoi x v.cmds s d ho)

/-! ## Live slots -/

/-- Two slots of live instances with one op are one slot. -/
theorem live_slot {S : CSys} (hX : InvExec S) {y1 y2 : InstId} {a b : Nat}
    {p1 p2 : Proposal WCmd} (h1 : ¬ S.propDead y1) (h2 : ¬ S.propDead y2)
    (hs1 : S.slotOp (y1, a) = some p1) (hs2 : S.slotOp (y2, b) = some p2) (hc : p1.cid = p2.cid) :
    (y1, a) = (y2, b) := by
  by_cases he : (y1, a) = (y2, b)
  · exact he
  · rcases hX.tokSlot (y1, a) (y2, b) p1 p2 he hs1 hs2 hc with h | h
    · exact absurd h h1
    · exact absurd h h2

theorem slotOp_of_owner {S : CSys} {y : InstId} {ps : List (Proposal WCmd)}
    (h : S.owner y = some ps) {j : Nat} (hj : j < ps.length) : S.slotOp (y, j) = some ps[j] := by
  simp [CSys.slotOp, h, List.getElem?_eq_getElem hj]

/-- A bookkeeping holding proposals: its instance is live. -/
theorem not_dead_of_cp {S : CSys} {y : InstId} {ps : List (Proposal WCmd)}
    (h : cpAt (S.core.rs y.q) y ps) : ¬ S.propDead y := by
  rintro ⟨-, hd⟩
  obtain ⟨r, lb, hr, hl, hp⟩ := h
  rw [hd r lb hr hl] at hp; cases hp

/-! ## The handler step -/

/-- **A handler step** (a delivery or a recovery's start) at replica `i`: the core moves by a
protocol step to `S0.apply i σ outs` (`S0` is the core, its streams possibly shortened). -/
theorem invExec_handle {S : CSys} (hP : PHyp) (h0 : PH S) (hX : InvExec S) {S0 : Sys WCmd}
    {i : Nat} {σ : RState WCmd} {outs : List (Out WCmd)}
    (hS0rs : S0.rs = S.core.rs) (hS0evs : S0.evs = S.core.evs)
    (hRc : Reach S.core (S0.apply i σ outs))
    (hnet0 : ∀ fr to, ∃ W, S0.net fr to = W ++ S.outbox fr to)
    (hio : IO (OwnInit S.core) outs) (hcpk : CPK (S.core.rs i) σ) (hmono : Mono (S.core.rs i) σ)
    (hrp : RPro (S.core.rs i) σ outs) :
    InvExec (S.handle (S0.apply i σ outs) i outs) := by
  generalize hS' : S.handle (S0.apply i σ outs) i outs = S'
  have ecore : S'.core = S0.apply i σ outs := by subst hS'; rfl
  have eown : S'.owner = S.owner := by subst hS'; rfl
  have eops : S'.ops = S.ops := by subst hS'; rfl
  have echan : S'.proposeChan = upd S.proposeChan i (S.proposeChan i ++ outs.filterMap Out.repOf) := by
    subst hS'; rfl
  have eob : S'.outbox = upd S.outbox i (fun to => S.outbox i to ++ outs.filterMap (Out.sendTo to)) := by
    subst hS'; rfl
  have hRc' : Reach S.core S'.core := by rw [ecore]; exact hRc
  have hR' : Reachable S'.core := reachable_of_reach h0.reach hRc'
  have h0' : PH S' := PH.of hP hR'
  have hrs : ∀ p, S'.core.rs p = if p = i then σ else S.core.rs p := by
    intro p; rw [ecore, Sys.apply_rs, hS0rs, upd_apply]
  have hso : S'.slotOp = S.slotOp := by funext s; simp only [CSys.slotOp, eown]
  have hcv : ∀ x v, S.committedVal x v → S'.committedVal x v :=
    fun x v h => committedVal_mono hRc' h
  -- every bookkeeping of `S'` holding proposals held them in `S`
  have hcp : ∀ p x w' lb' ps, (S'.core.rs p).inst x = some w' → w'.lb = some lb' →
      lb'.clientProposals = some ps → cpAt (S.core.rs p) x ps := by
    intro p x w' lb' ps h1 h2 h3
    rw [hrs] at h1
    split at h1
    · rename_i he; subst he; exact hcpk x w' lb' ps h1 h2 h3
    · exact ⟨w', lb', h1, h2, h3⟩
  have hdead : ∀ x, S.propDead x → S'.propDead x := propDead_keep hcv (fun x w' lb' ps h1 h2 h3 => by
    obtain ⟨r, lb, a, b, c⟩ := hcp x.q x w' lb' ps h1 h2 h3; exact ⟨r, lb, a, b, c⟩)
  -- the re-proposals
  obtain ⟨L, hL1, hL2, hL3⟩ := hrp
  have hlive : ∀ y ps, (y, ps) ∈ L → S.owner y = some ps ∧ i = y.q ∧ ¬ S.propDead y ∧
      S'.propDead y := by
    intro y ps hy
    obtain ⟨hcp0, hdr, ⟨r, hr, hs, hn⟩⟩ := hL3 y ps hy
    obtain ⟨r0, lb0, h1, h2, h3⟩ := hcp0
    obtain ⟨hiq, hown⟩ := hX.ownerLb i y r0 lb0 ps h1 h2 h3
    refine ⟨hown, hiq, ?_, ?_⟩
    · exact not_dead_of_cp (S := S) (by rw [← hiq]; exact ⟨r0, lb0, h1, h2, h3⟩)
    · have hr' : (S'.core.rs y.q).inst y = some r := by rw [hrs, if_pos hiq.symm]; exact hr
      refine ⟨⟨valOf r, committedVal_of_rec hR' hr' hs, by simpa [valOf] using hn⟩,
        fun w lb hw hl => ?_⟩
      rw [hrs, if_pos hiq.symm] at hw
      exact hdr w lb hw hl
  have hnews : ∀ p, p ∈ outs.filterMap Out.repOf → ∃ y ps j, (y, ps) ∈ L ∧
      ∃ hj : j < ps.length, ps[j] = p := by
    intro p hp
    rw [hL1] at hp
    obtain ⟨l, hl, hpl⟩ := List.mem_flatten.mp hp
    obtain ⟨⟨y, ps⟩, hm, rfl⟩ := List.mem_map.mp hl
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hpl
    exact ⟨y, ps, j, hm, hj, rfl⟩
  -- a new channel entry: every slot of its op is released, it is no old entry
  have hnewDead : ∀ p, p ∈ outs.filterMap Out.repOf → ∀ (s : Slot) p', S.slotOp s = some p' →
      p'.cid = p.cid → S'.propDead s.1 := by
    intro p hp s p' hs hc
    obtain ⟨y, ps, j, hm, hj, rfl⟩ := hnews p hp
    obtain ⟨hown, -, hnd, hd'⟩ := hlive y ps hm
    by_cases he : s = (y, j)
    · subst he; exact hd'
    · rcases hX.tokSlot s (y, j) p' ps[j] he hs (slotOp_of_owner hown hj) hc with h | h
      · exact hdead _ h
      · exact absurd h hnd
  have hnewFresh : ∀ p, p ∈ outs.filterMap Out.repOf → ∀ j q, q ∈ S.proposeChan j →
      q.cid ≠ p.cid := by
    intro p hp j q hq hc
    obtain ⟨y, ps, k, hm, hk, rfl⟩ := hnews p hp
    obtain ⟨hown, -, hnd, -⟩ := hlive y ps hm
    exact hnd (hX.tokChan j q (y, k) ps[k] hq (slotOp_of_owner hown hk) hc.symm)
  have hnewNodup : ((outs.filterMap Out.repOf).map (·.cid)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map, hL1, List.pairwise_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨⟨y, ps⟩, hm, rfl⟩ := List.mem_map.mp hl
      obtain ⟨hown, -, hnd, -⟩ := hlive y ps hm
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab hc
      have := live_slot hX hnd hnd (slotOp_of_owner hown ha) (slotOp_of_owner hown hb) hc
      simp only [Prod.mk.injEq] at this; omega
    · rw [List.pairwise_map]
      have hp := List.pairwise_map.mp hL2
      refine hp.imp_of_mem (fun {a b} ha hb hab => ?_)
      intro p1 hp1 p2 hp2 hc
      obtain ⟨y1, ps1⟩ := a
      obtain ⟨y2, ps2⟩ := b
      obtain ⟨hown1, -, hnd1, -⟩ := hlive y1 ps1 ha
      obtain ⟨hown2, -, hnd2, -⟩ := hlive y2 ps2 hb
      obtain ⟨j1, hj1, rfl⟩ := List.mem_iff_getElem.mp hp1
      obtain ⟨j2, hj2, rfl⟩ := List.mem_iff_getElem.mp hp2
      have := live_slot hX hnd1 hnd2 (slotOp_of_owner hown1 hj1) (slotOp_of_owner hown2 hj2) hc
      simp only [Prod.mk.injEq] at this
      exact hab this.1
  refine invExec_core h0 h0' hX hRc' (by subst hS'; rfl) (by subst hS'; rfl) (by subst hS'; rfl)
    (by subst hS'; rfl) (by subst hS'; rfl) (by subst hS'; rfl) (by subst hS'; rfl) eops
    (fun k e _ => by rw [hso]) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- outboxSuffix
    intro fr to
    rw [ecore, Sys.apply_net, eob]
    obtain ⟨W, hW⟩ := hnet0 fr to
    rw [hW, upd_apply]
    split
    · rename_i he; subst he; exact ⟨W, by simp⟩
    · exact ⟨W, by simp⟩
  · -- slotsVal
    refine slotsVal_of hR' (fun x c s d h => ?_)
    rw [eown]
    rw [ecore] at h
    exact hX.ownerInit x c s d (ownInit_of_apply hio hS0evs h)
  · -- ownerInit
    intro x c s d h
    rw [eown]
    rw [ecore] at h
    exact hX.ownerInit x c s d (ownInit_of_apply hio hS0evs h)
  · -- ownerOps
    intro x ps h; rw [eown] at h; rw [eops]; exact hX.ownerOps x ps h
  · -- tokSlot
    intro s s' p p' hne h1 h2 h3
    rw [hso] at h1 h2
    exact (hX.tokSlot s s' p p' hne h1 h2 h3).imp (hdead _) (hdead _)
  · -- tokChan
    intro j p s p' h1 h2 h3
    rw [hso] at h2
    rw [echan, upd_apply] at h1
    split at h1
    · rename_i hj; subst hj
      rcases List.mem_append.mp h1 with h1 | h1
      · exact hdead _ (hX.tokChan _ p s p' h1 h2 h3)
      · exact hnewDead p h1 s p' h2 h3
    · exact hdead _ (hX.tokChan j p s p' h1 h2 h3)
  · -- chanOnce
    intro j1 j2 n m q q' h1 h2 h3
    rw [echan] at h1 h2
    have hpos : ∀ j n q, (upd S.proposeChan i (S.proposeChan i ++ outs.filterMap Out.repOf) j)[n]? =
        some q → (S.proposeChan j)[n]? = some q ∨
          (j = i ∧ (S.proposeChan i).length ≤ n ∧
            (outs.filterMap Out.repOf)[n - (S.proposeChan i).length]? = some q) := by
      intro j n q h
      rw [upd_apply] at h
      split at h
      · rename_i hj; subst hj
        by_cases hn : n < (S.proposeChan j).length
        · rw [List.getElem?_append_left hn] at h; exact Or.inl h
        · rw [List.getElem?_append_right (by omega)] at h
          exact Or.inr ⟨rfl, by omega, h⟩
      · exact Or.inl h
    rcases hpos j1 n q h1 with g1 | ⟨e1, e2, e3⟩ <;> rcases hpos j2 m q' h2 with g2 | ⟨e1', e2', e3'⟩
    · exact hX.chanOnce j1 j2 n m q q' g1 g2 h3
    · exact absurd h3 (hnewFresh q' (List.mem_of_getElem? e3') j1 q (List.mem_of_getElem? g1))
    · exact absurd h3.symm (hnewFresh q (List.mem_of_getElem? e3) j2 q' (List.mem_of_getElem? g2))
    · refine ⟨by rw [e1, e1'], ?_⟩
      have ha : n - (S.proposeChan i).length < (outs.filterMap Out.repOf).length := by
        have := List.getElem?_eq_some_iff.mp e3; exact this.1
      have hm1 : ((outs.filterMap Out.repOf).map (·.cid))[n - (S.proposeChan i).length]? =
          some q.cid := by rw [List.getElem?_map, e3]; rfl
      have hm2 : ((outs.filterMap Out.repOf).map (·.cid))[m - (S.proposeChan i).length]? =
          some q'.cid := by rw [List.getElem?_map, e3']; rfl
      rw [h3, ← hm2] at hm1
      have := (List.Nodup.getElem?_inj (by simpa using ha) hnewNodup).mp hm1
      omega
  · -- chanOps
    intro j p h
    rw [eops]
    rw [echan, upd_apply] at h
    split at h
    · rename_i hj; subst hj
      rcases List.mem_append.mp h with h | h
      · exact hX.chanOps _ p h
      · obtain ⟨y, ps, k, hm, hk, rfl⟩ := hnews p h
        obtain ⟨hown, hiq, -, -⟩ := hlive y ps hm
        rw [hiq]; exact hX.ownerOps y ps hown _ (List.getElem_mem hk)
    · exact hX.chanOps j p h
  · -- ownerLb
    intro r x w lb ps h1 h2 h3
    rw [eown]
    obtain ⟨r0, lb0, a, b, c⟩ := hcp r x w lb ps h1 h2 h3
    exact hX.ownerLb r x r0 lb0 ps a b c
  · -- ownerName
    intro x ps h
    rw [eown] at h
    have := hX.ownerName x ps h
    rw [hrs]; split
    · rename_i he; subst he; exact Int.le_trans this (hmono.crt _)
    · exact this

/-! ## A delivery, a recovery's start -/

theorem invExec_deliver {S : CSys} (hP : PHyp) (h0 : PH S) (hX : InvExec S) {fr to : Nat}
    {alive : Nat → Bool} {m : Msg WCmd} {rest : List (Msg WCmd)} (hto : to < nR)
    (hnet : S.core.net fr to = m :: rest) (hh : S.handed fr to) :
    InvExec (S.deliver fr to alive m rest) := by
  unfold CSys.deliver
  refine invExec_handle hP h0 hX rfl rfl (reach_one (Step.deliver S.core fr to alive m rest hto hnet))
    (fun f t => ?_) (ownInit_hMsg S.core h0.reach hnet alive) (hMsg_cpk _ alive m)
    (Mono.hMsg (Mono.refl _) alive m) (hMsg_rpro _ alive m)
  obtain ⟨W, hW⟩ := hX.outboxSuffix f t
  dsimp only
  by_cases hf : f = fr
  · subst hf
    by_cases ht : t = to
    · subst ht
      rw [upd_same, upd_same]
      rw [hnet] at hW
      exact suffix_tail hW (by rw [← hnet]; exact hh)
    · rw [upd_same, upd_other _ _ _ _ ht]; exact ⟨W, hW⟩
  · rw [upd_other _ _ _ _ hf]; exact ⟨W, hW⟩

theorem invExec_recover {S : CSys} (hP : PHyp) (h0 : PH S) (hX : InvExec S) {i : Nat}
    {alive : Nat → Bool} {x : InstId} (hi : i < nR) (hq : x.q < nR)
    (hx : (x.i : Int) ≤ (S.core.rs i).crtInstance x.q) :
    InvExec (S.recover i alive x) := by
  unfold CSys.recover
  exact invExec_handle hP h0 hX rfl rfl (reach_one (Step.recover S.core i alive x hi hq hx))
    hX.outboxSuffix (ownInit_hRecover S.core h0.reach i alive x) (hRecover_cpk _ alive x)
    (Mono.hRecover (Mono.refl _) alive x)
    (RPro.noRep (hRecover_rpro _ alive x))

end ExecOrd

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
