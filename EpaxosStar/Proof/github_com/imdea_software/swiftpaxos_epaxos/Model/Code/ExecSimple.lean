/-
`InvExec` under the code-level steps that neither execute a command nor run a handler
(notes/epaxos-optimized-quorum-plan.md §12.4): `hand` (`SendMsg` takes an outbox head), `lose`,
`beLeader`, `clientPropose` (ported from `Epaxos/`'s `invExec_clientPropose`), `execBump` (the scan's
`ExecedUpTo[q]` step) and `execSCC` (a component starts; ported from `Epaxos/`'s `invExec_execSCC`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.ExecFrame

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
variable [EpN]

open github_com.imdea_software.swiftpaxos_epaxos.kvs

namespace ExecOrd

/-! ## `hand`, `lose`, `beLeader` -/

theorem invExec_hand {S : CSys} (hX : InvExec S) {i to : Nat} {m : Msg WCmd} {rest : List (Msg WCmd)}
    (h : S.outbox i to = m :: rest) :
    InvExec { S with outbox := upd S.outbox i (upd (S.outbox i) to rest) } :=
  { hX with
    outboxSuffix := fun fr t => by
      obtain ⟨W, hW⟩ := hX.outboxSuffix fr t
      dsimp only
      by_cases hf : fr = i
      · subst hf
        by_cases ht : t = to
        · subst ht
          rw [upd_same, upd_same]
          rw [h] at hW
          exact ⟨W ++ [m], by rw [hW]; simp⟩
        · rw [upd_same, upd_other _ _ _ _ ht]; exact ⟨W, hW⟩
      · rw [upd_other _ _ _ _ hf]; exact ⟨W, hW⟩ }

/-- The head of a stream, handed over, leaves the outbox a suffix of the rest. -/
theorem suffix_tail {m : Msg WCmd} {rest W o : List (Msg WCmd)} (h : m :: rest = W ++ o)
    (hl : o.length < (m :: rest).length) : ∃ W', rest = W' ++ o := by
  cases W with
  | nil => simp only [List.nil_append] at h; rw [← h] at hl; exact absurd hl (Nat.lt_irrefl _)
  | cons a W' => simp only [List.cons_append, List.cons.injEq] at h; exact ⟨W', h.2⟩

theorem invExec_lose {S : CSys} (hX : InvExec S) {fr to : Nat} {m : Msg WCmd}
    {rest : List (Msg WCmd)} (hnet : S.core.net fr to = m :: rest) (hh : S.handed fr to) :
    InvExec { S with core := { S.core with net := upd S.core.net fr (upd (S.core.net fr) to rest) } } :=
  { hX with
    outboxSuffix := fun f t => by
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
      · rw [upd_other _ _ _ _ hf]; exact ⟨W, hW⟩ }

theorem invExec_beLeader {S : CSys} (hP : PHyp) (h0 : PH S) (hX : InvExec S) {i : Nat}
    (hi : i < nR) :
    InvExec { S with core := { S.core with
      rs := upd S.core.rs i { S.core.rs i with isLeader := true } } } := by
  generalize hS' : ({ S with core := { S.core with
      rs := upd S.core.rs i { S.core.rs i with isLeader := true } } } : CSys) = S'
  have hRc : Reach S.core S'.core := by subst hS'; exact reach_one (Step.beLeader S.core i hi)
  have hinst : ∀ p, (S'.core.rs p).inst = (S.core.rs p).inst := by
    intro p; subst hS'
    by_cases h : p = i
    · subst h; simp
    · simp [upd_other _ _ _ _ h]
  have hcv : ∀ x v, S'.committedVal x v ↔ S.committedVal x v := by
    intro x v; subst hS'; exact Iff.rfl
  have hd : ∀ x, S.propDead x → S'.propDead x := by
    rintro x ⟨⟨v, h1, h2⟩, h3⟩
    exact ⟨⟨v, (hcv x v).mpr h1, h2⟩, fun w lb hw hlb => h3 w lb (by rw [← hinst]; exact hw) hlb⟩
  have hown : S'.owner = S.owner := by subst hS'; rfl
  have hso : S'.slotOp = S.slotOp := by funext s; simp only [CSys.slotOp, hown]
  have hchan : S'.proposeChan = S.proposeChan := by subst hS'; rfl
  have hops : S'.ops = S.ops := by subst hS'; rfl
  refine invExec_core h0 (PH.of hP (reachable_of_reach h0.reach hRc)) hX hRc
    (by subst hS'; rfl) (by subst hS'; rfl) (by subst hS'; rfl) (by subst hS'; rfl)
    (by subst hS'; rfl) (by subst hS'; rfl) (by subst hS'; rfl) hops
    (fun k e _ => by rw [hso]) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fr to; subst hS'; exact hX.outboxSuffix fr to
  · intro x v h; rw [hown]; exact hX.slotsVal x v ((hcv x v).mp h)
  · intro x c s d h; rw [hown]; subst hS'; exact hX.ownerInit x c s d h
  · intro x ps h; rw [hown] at h; rw [hops]; exact hX.ownerOps x ps h
  · intro s s' p p' hne h1 h2 h3
    rw [hso] at h1 h2
    exact (hX.tokSlot s s' p p' hne h1 h2 h3).imp (hd _) (hd _)
  · intro j p s p' h1 h2 h3
    rw [hchan] at h1; rw [hso] at h2
    exact hd _ (hX.tokChan j p s p' h1 h2 h3)
  · intro j1 j2 n m p p' h1 h2 h3; rw [hchan] at h1 h2; exact hX.chanOnce j1 j2 n m p p' h1 h2 h3
  · intro j p h; rw [hchan] at h; rw [hops]; exact hX.chanOps j p h
  · intro r x w lb ps hw hlb hps
    rw [hinst] at hw; rw [hown]; exact hX.ownerLb r x w lb ps hw hlb hps
  · intro x ps h
    rw [hown] at h
    have hc : ∀ p, (S'.core.rs p).crtInstance = (S.core.rs p).crtInstance := by
      intro p; subst hS'
      by_cases hp : p = i
      · subst hp; simp
      · simp [upd_other _ _ _ _ hp]
    rw [hc]; exact hX.ownerName x ps h

/-! ## A client proposal -/

theorem invExec_clientPropose {S : CSys} (hX : InvExec S) {i : Nat} {p : Proposal WCmd}
    (hp : p.cid ∉ S.ops.map (·.2.cid)) (hok : scanOk p.cmd) :
    InvExec { S with ops := S.ops ++ [(i, p)],
                     proposeChan := upd S.proposeChan i (S.proposeChan i ++ [p]) } := by
  have hfresh : ∀ s p', S.slotOp s = some p' → p'.cid ≠ p.cid := by
    intro s p' h e
    unfold CSys.slotOp at h
    cases ho : S.owner s.1 with
    | none => rw [ho] at h; cases h
    | some ps =>
      rw [ho] at h
      have := hX.ownerOps s.1 ps ho p' (List.mem_of_getElem? h)
      exact hp (e ▸ List.mem_map_of_mem (f := (·.2.cid)) this)
  have hchanfresh : ∀ j q, q ∈ S.proposeChan j → q.cid ≠ p.cid := by
    intro j q hq e; exact hp (e ▸ List.mem_map_of_mem (f := (·.2.cid)) (hX.chanOps j q hq))
  refine
    { hX with
      ownerOps := fun x ps h q hq => List.mem_append_left _ (hX.ownerOps x ps h q hq)
      opsOk := fun j q h => ?_
      opsNodup := ?_
      tokChan := fun j q s p' h1 h2 h3 => ?_
      chanOnce := fun j1 j2 n m q q' h1 h2 h3 => ?_
      chanOps := fun j q h => ?_ }
  · rcases List.mem_append.mp h with h | h
    · exact hX.opsOk j q h
    · simp only [List.mem_singleton, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hok
  · dsimp only
    rw [List.map_append, List.nodup_append]
    refine ⟨hX.opsNodup, by simp, fun a ha b hb e => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb; subst e; exact hp ha
  · dsimp only at h1
    rw [upd_apply] at h1
    split at h1
    · rcases List.mem_append.mp h1 with h1 | h1
      · exact hX.tokChan _ q s p' h1 h2 h3
      · simp only [List.mem_singleton] at h1; subst h1; exact absurd h3 (hfresh s p' h2)
    · exact hX.tokChan j q s p' h1 h2 h3
  · dsimp only at h1 h2
    have hpos : ∀ j n q, (upd S.proposeChan i (S.proposeChan i ++ [p]) j)[n]? = some q →
        (S.proposeChan j)[n]? = some q ∨ (j = i ∧ n = (S.proposeChan i).length ∧ q = p) := by
      intro j n q h
      rw [upd_apply] at h
      split at h
      · rename_i hj; subst hj
        by_cases hn : n < (S.proposeChan j).length
        · rw [List.getElem?_append_left hn] at h; exact Or.inl h
        · rw [List.getElem?_append_right (by omega)] at h
          have : n - (S.proposeChan j).length = 0 := by
            cases h' : n - (S.proposeChan j).length with
            | zero => rfl
            | succ k => rw [h'] at h; simp at h
          rw [this] at h; simp at h
          exact Or.inr ⟨rfl, by omega, h.symm⟩
      · exact Or.inl h
    rcases hpos j1 n q h1 with g1 | ⟨e1, e2, e3⟩ <;> rcases hpos j2 m q' h2 with g2 | ⟨e1', e2', e3'⟩
    · exact hX.chanOnce j1 j2 n m q q' g1 g2 h3
    · rw [e3'] at h3; exact absurd h3 (hchanfresh _ _ (List.mem_of_getElem? g1))
    · rw [e3] at h3; exact absurd h3.symm (hchanfresh _ _ (List.mem_of_getElem? g2))
    · rw [e1, e1', e2, e2']; exact ⟨rfl, rfl⟩
  · dsimp only at h ⊢
    rw [upd_apply] at h
    split at h
    · rename_i hj; subst hj
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (hX.chanOps _ q h)
      · simp only [List.mem_singleton] at h; subst h; exact List.mem_append_right _ (by simp)
    · exact List.mem_append_left _ (hX.chanOps j q h)

/-! ## The scan's `ExecedUpTo[q]` step -/

theorem invExec_execBump {S : CSys} (hX : InvExec S) {i q : Nat}
    (he : (⟨q, (S.execedUpTo i q + 1).toNat⟩ : InstId) ∈ S.execLog i) :
    InvExec { S with execedUpTo := upd S.execedUpTo i (upd (S.execedUpTo i) q (S.execedUpTo i q + 1)) } :=
  { hX with
    execLo := fun r hr q' hq' => by
      have := hX.execLo r hr q' hq'
      dsimp only
      rw [upd_apply]; split
      · rename_i h; subst h
        rw [upd_apply]; split
        · rename_i h'; subst h'; omega
        · exact hX.execLo r hr q' hq'
      · exact this
    exeUpTo := fun r hr q' hq' n hn => by
      dsimp only at hn ⊢
      rw [upd_apply] at hn; split at hn
      · rename_i h; subst h
        rw [upd_apply] at hn; split at hn
        · rename_i h'; subst h'
          rcases Int.lt_or_eq_of_le hn with h2 | h2
          · exact hX.exeUpTo r hr q' hq' n (by omega)
          · have : (S.execedUpTo r q' + 1).toNat = n := by omega
            rw [← this]; exact he
        · exact hX.exeUpTo r hr q' hq' n hn
      · exact hX.exeUpTo r hr q' hq' n hn }

/-! ## A component starts -/

theorem mem_sccSort (σ : RState WCmd) (C : List InstId) (x : InstId) : x ∈ sccSort σ C ↔ x ∈ C := by
  simp only [sccSort]; exact List.mem_mergeSort

theorem invExec_execSCC {S : CSys} (h0 : PH S) (hX : InvExec S) {i : Nat} {C : List InstId}
    (hi : i < nR) (hci : S.idle i) (hC : S.sccReady i C) : InvExec (S.startSCC i C) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := hC
  unfold CSys.idle at hci
  have hes : ∀ r, (S.startSCC i C).eseq r =
      if r = i then S.execLog i ++ sccSort (S.core.rs i) C else S.eseq r := by
    intro r
    simp only [CSys.eseq, CSys.startSCC, upd_apply]
    split
    · rename_i h; subst h; rfl
    · rfl
  have hold : S.eseq i = S.execLog i := by simp [CSys.eseq, hci]
  have hdE : (S.startSCC i C).dEdge = S.dEdge := rfl
  -- a ready instance's edges are its decided edges
  have hready : ∀ a ∈ C, ∃ w, (S.core.rs i).inst a = some w ∧ stCOMMITTED ≤ w.status ∧
      S.committedVal a (valOf w) := by
    intro a ha
    obtain ⟨w, hw, hs, -⟩ := c3 a ha
    exact ⟨w, hw, hs, committedVal_of_rec h0.reach hw hs⟩
  have hdep : ∀ a ∈ C, ∀ b, S.dEdge a b → depEdge (S.core.rs i) a b := by
    intro a ha b hab
    obtain ⟨w, hw, -, hcv⟩ := hready a ha
    obtain ⟨v, hv, h1, h2⟩ := hab
    have := h0.uniq hv hcv; subst this
    exact ⟨w, hw, h1, h2⟩
  have hdep' : ∀ a ∈ C, ∀ b, depEdge (S.core.rs i) a b → S.dEdge a b := by
    intro a ha b hab
    obtain ⟨w, hw, -, hcv⟩ := hready a ha
    obtain ⟨w', hw', h1, h2⟩ := hab
    rw [hw] at hw'; cases hw'
    exact ⟨_, hcv, h1, h2⟩
  have hnotlog : ∀ a ∈ C, a ∉ S.execLog i := fun a ha => (c3 a ha).choose_spec.2.2.2
  have hsorted : (sccSort (S.core.rs i) C).Pairwise (fun a b => sccLe (S.core.rs i) a b = true) :=
    List.pairwise_mergeSort (sccLe_trans _) (sccLe_total _) C
  have hsn : (sccSort (S.core.rs i) C).Nodup := (List.mergeSort_perm C _).nodup_iff.mpr c2
  have hmem : ∀ a, a ∈ sccSort (S.core.rs i) C ↔ a ∈ C := fun a => List.mem_mergeSort
  have hlexec : ∀ r k, (S.startSCC i C).lexec r k = S.lexec r k := by
    intro r k
    by_cases h : r = i
    · subst h
      simp only [CSys.lexec, CSys.curSlots, CSys.startSCC, upd_same, hci]
      cases sccSort (S.core.rs r) C <;> simp
    · simp only [CSys.lexec, CSys.curSlots, CSys.startSCC, upd_other _ _ _ _ h]
  refine
    { hX with
      logClosed := fun r hr x hx y hy => ?_
      cursor := fun r hr => ?_
      wPrefix := fun r hr k => by rw [hlexec]; exact hX.wPrefix r hr k
      storeOk := fun r hr k => by rw [hlexec]; exact hX.storeOk r hr k
      inGlobal := fun r hr k pre e post h => by
        rw [hlexec] at h; exact hX.inGlobal r hr k pre e post h
      reach := fun r hr a b ha hab => ?_
      ord := fun r hr l1 l2 a b he h1 h2 ht => ?_
      gloc := fun k e he => ?_ }
  · -- logClosed
    rcases hX.logClosed r hr x hx y hy with g | g
    · exact Or.inl g
    · right
      simp only [CSys.startSCC]
      by_cases h : r = i
      · subst h; rw [hci] at g; cases g
      · rw [upd_other _ _ _ _ h]; exact g
  · -- cursor
    simp only [CSys.startSCC, upd_apply]
    by_cases h : r = i
    · subst h
      simp only [if_pos rfl]
      refine ⟨fun _ => rfl, fun _ => ⟨[], C, by simp, c2, by simp,
        fun x hx => ?_, c4, c5, fun x w _ _ => Nat.zero_le _⟩⟩
      obtain ⟨w, hw, hs, hc, hn⟩ := c3 x ((mem_sccSort _ _ _).mp hx)
      exact ⟨w, hw, hs, hc, hn⟩
    · simp only [if_neg h]; exact hX.cursor r hr
  · -- reach
    rw [hes] at ha ⊢
    split at ha
    · rename_i h; subst h
      simp only [if_pos rfl]
      rcases List.mem_append.mp ha with ha | ha
      · have := hX.reach r hr a b (by rw [hold]; exact ha) hab
        rw [hold] at this; exact List.mem_append_left _ this
      · have haC := (hmem a).mp ha
        rcases c4 a haC b (hdep a haC b hab) with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ ((hmem b).mpr h)
    · rename_i h; simp only [if_neg h]; exact hX.reach r hr a b ha hab
  · -- ord
    rw [hes] at he
    split at he
    · rename_i h; subst h
      have hn : (S.execLog r ++ sccSort (S.core.rs r) C).Nodup := by
        rw [List.nodup_append]
        refine ⟨hX.logNodup r hr, hsn, fun a ha b hb e => ?_⟩
        subst e; exact hnotlog a ((hmem a).mp hb) ha
      have hbef : before (S.execLog r ++ sccSort (S.core.rs r) C) a b := ⟨l1, l2, he, h1, h2⟩
      have ha' := (before_mem hbef).1
      have hb' := (before_mem hbef).2
      rcases List.mem_append.mp hb' with hbl | hbs
      · -- both logged
        have hal : a ∈ S.execLog r := by
          rcases List.mem_append.mp ha' with h | h
          · exact h
          · exact absurd hbef (fun hb => before_asymm hn hb (before_append hbl h))
        obtain ⟨l1', l2', he', h1', h2'⟩ : before (S.execLog r) a b := by
          obtain ⟨m1, m2, hm, hm1, hm2⟩ := hbef
          rcases List.append_eq_append_iff.mp hm with ⟨xs1, e1, e2⟩ | ⟨bs, e1, e2⟩
          · subst e1
            exfalso
            have : b ∈ sccSort (S.core.rs r) C := by rw [e2]; exact List.mem_append_right _ hm2
            exact hnotlog b ((hmem b).mp this) hbl
          · exact ⟨m1, bs, e1, hm1, by
              rw [e2] at hm2
              rcases List.mem_append.mp hm2 with h | h
              · exact h
              · exact absurd hbl (hnotlog b ((hmem b).mp h))⟩
        exact hX.ord r hr l1' l2' a b (by rw [hold]; exact he') h1' h2' ht
      · have hbC := (hmem b).mp hbs
        rcases List.mem_append.mp ha' with hal | has
        · -- from the log into the component: impossible
          exfalso
          have := reach_tg h0 hX hr (by rw [hold]; exact hal) ht
          rw [hold] at this; exact hnotlog b hbC this
        · have haC := (hmem a).mp has
          have hab : a ≠ b := by intro e; subst e; exact before_irrefl hn hbef
          have hba : Relation.TransGen S.dEdge b a := by
            rcases c5 b hbC a haC with e | h
            · exact absurd e.symm hab
            · exact tg_mono' (fun c d h => hdep' c h.2.1 d h.1) h
          refine ⟨hba, ?_⟩
          have hbs' : before (sccSort (S.core.rs r) C) a b := by
            rcases before_or hab has hbs with h | h
            · exact h
            · exact absurd (before_append_right (A := S.execLog r) h)
                (fun hb => before_asymm hn hb hbef)
          have hle := before_pairwise hsorted hbs'
          obtain ⟨wa, hwa, -, hca⟩ := hready a haC
          obtain ⟨wb, hwb, -, hcb⟩ := hready b hbC
          refine ⟨_, _, hca, hcb, ?_⟩
          simp only [sccLe, hwa, hwb, Option.map_some, Option.getD_some, Bool.or_eq_true,
            Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
          simp only [valOf]
          exact hle
    · rename_i h
      exact hX.ord r hr l1 l2 a b he h1 h2 ht
  · -- gloc
    obtain ⟨r, hr, h⟩ := hX.gloc k e he
    exact ⟨r, hr, by rw [hlexec]; exact h⟩

end ExecOrd

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
