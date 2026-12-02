/-
The executor's command step (`CSys.execCmd`; ported from `Epaxos/`'s `Model/Proof/ExecStep.lean`):
the replica's store, its command index, and, at a first execution, the key's global sequence and
the op's output. `InvExec` is kept: the executed writes stay prefixes of the global ones
(`exec_first`/`exec_again`), the new slot's op is a client op owning no other executed slot (the
proposal tokens). The core is unchanged.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.ExecSimple

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
variable [EpN]

open github_com.imdea_software.swiftpaxos_epaxos.kvs

namespace ExecOrd

/-! ## Lists -/

theorem filter_lt_range (m : Nat) :
    ∀ n, m ≤ n → (List.range n).filter (fun j => decide (j < m)) = List.range m
  | 0, h => by simp at h; subst h; rfl
  | n + 1, h => by
    rw [List.range_succ, List.filter_append]
    by_cases hm : m = n + 1
    · subst hm
      rw [show (List.range n).filter (fun j => decide (j < n + 1)) = List.range n by
        rw [List.filter_eq_self]; intro a ha; simp at ha ⊢; omega]
      simp [List.range_succ]
    · rw [filter_lt_range m n (by omega)]
      simp; omega

theorem blk_filter (σ : RState WCmd) (k : w64) (x : InstId) (m : Nat) (hm : m ≤ (cmdsAt σ x).length) :
    (blk σ k x).filter (fun e => decide (e.1.2 < m)) =
      ((List.range m).map (fun idx => ((x, idx), (cmdsAt σ x).getD idx default))).filter
        (fun e => e.2.op ≠ opNONE ∧ CSys.touches e.2 k) := by
  unfold blk
  rw [← filter_lt_range m _ hm]
  simp only [List.filter_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro j _
  simp only [Function.comp, Bool.and_comm]

theorem blk_succ (σ : RState WCmd) (k : w64) (x : InstId) (idx : Nat)
    (h : idx < (cmdsAt σ x).length) :
    (blk σ k x).filter (fun e => decide (e.1.2 < idx + 1)) =
      (blk σ k x).filter (fun e => decide (e.1.2 < idx)) ++
        (if ((cmdsAt σ x).getD idx default).op ≠ opNONE ∧ CSys.touches ((cmdsAt σ x).getD idx default) k
          then [((x, idx), (cmdsAt σ x).getD idx default)] else []) := by
  rw [blk_filter _ _ _ _ h, blk_filter _ _ _ _ (Nat.le_of_lt h), List.range_succ, List.map_append,
    List.filter_append]
  congr 1
  simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil]
  split <;> simp_all

theorem lastPut_snoc (l : List (Slot × WCmd)) (e : Slot × WCmd) :
    CSys.lastPut (l ++ [e]) = if e.2.op = opPUT then some e.2.val else CSys.lastPut l := by
  simp [CSys.lastPut, List.foldl_append]

theorem writes_append (l l' : List (Slot × WCmd)) :
    CSys.writes (l ++ l') = CSys.writes l ++ CSys.writes l' := List.filter_append ..

/-- A decomposition of a list with a last element. -/
theorem decomp_snoc {α : Type} {l pre post : List α} {a b : α}
    (h : l ++ [a] = pre ++ b :: post) :
    (post = [] ∧ pre = l ∧ b = a) ∨ (∃ post', post = post' ++ [a] ∧ l = pre ++ b :: post') := by
  rcases List.eq_nil_or_concat post with rfl | ⟨L, z, rfl⟩
  · left
    have := List.append_inj' (s₁ := l) (s₂ := pre) (t₁ := [a]) (t₂ := [b]) h rfl
    simp only [List.cons.injEq, and_true] at this
    exact ⟨rfl, this.1.symm, this.2.symm⟩
  · right
    have h' : l ++ [a] = (pre ++ b :: L) ++ [z] := by rw [h]; simp [List.concat_eq_append]
    have := List.append_inj' h' rfl
    simp only [List.cons.injEq, and_true] at this
    exact ⟨L, by rw [this.2, List.concat_eq_append], this.1⟩

/-! ## `before`, `outOf`, `touches` -/

theorem before_not_mem {l : List (Slot × WCmd)} {e : Slot × WCmd} (h : e ∉ l) :
    CSys.before l e = l := by
  unfold CSys.before
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : a ≠ e := fun h' => h (h' ▸ List.mem_cons_self ..)
    have := ih (fun h' => h (List.mem_cons_of_mem _ h'))
    simp only [ne_eq, decide_not] at this
    simp [ha, this]

theorem before_append_of_mem {l : List (Slot × WCmd)} {e : Slot × WCmd} (t : List (Slot × WCmd))
    (h : e ∈ l) : CSys.before (l ++ t) e = CSys.before l e := by
  unfold CSys.before
  induction l with
  | nil => cases h
  | cons a l ih =>
    by_cases ha : a = e
    · subst ha; simp
    · have := ih ((List.mem_cons.mp h).resolve_left (Ne.symm ha))
      simp only [ne_eq, decide_not] at this
      simp [ha, this]

/-- `outOf` reads only the sequences of the keys the command touches. -/
theorem outOf_congr {G G' : w64 → List (Slot × WCmd)} (c : WCmd)
    (h : ∀ k, CSys.touches c k → G k = G' k) : CSys.outOf G c = CSys.outOf G' c := by
  unfold CSys.outOf
  by_cases hg : c.op = opGET
  · simp only [hg, if_true, h c.key (Or.inl rfl)]
  · by_cases hs : c.op = opSCAN
    · rw [if_neg hg, if_neg hg, if_pos hs, if_pos hs]
      have key : ∀ l : List w64, (∀ k ∈ l, CSys.touches c k) →
          l.filterMap (fun k => CSys.lastPut (G k)) = l.filterMap (fun k => CSys.lastPut (G' k)) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a l ih =>
          simp only [List.filterMap_cons, h a (hl a (List.mem_cons_self ..)),
            ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))]
      rw [key _ (fun k hk => Or.inr ⟨hs, hk⟩)]
    · simp only [hg, hs, if_false]

theorem touches_iff_of_ne {c : WCmd} {k : w64} (h : c.op ≠ opSCAN) :
    CSys.touches c k ↔ c.key = k := by
  unfold CSys.touches; constructor
  · rintro (h' | ⟨h', -⟩)
    · exact h'
    · exact absurd h' h
  · exact Or.inl

/-! ## The step's shape -/

/-- The store after a command. -/
def newStore (st : w64 → Option (List w8)) (c : WCmd) : w64 → Option (List w8) :=
  if c.op = opPUT then upd st c.key (some c.val) else st

theorem execStoreAt_eq (st : w64 → Option (List w8)) (w : InstRec WCmd) (idx : Nat) :
    execStoreAt st w idx = newStore st ((w.cmds.getD []).getD idx default) := by
  unfold execStoreAt newStore
  dsimp only
  generalize (w.cmds.getD []).getD idx default = c
  have h1 : (execOn st c).1 = if c.op = opPUT then upd st c.key (some c.val) else st := by
    unfold execOn
    by_cases hp : c.op = opPUT
    · simp [hp]
    · simp only [hp, if_false]
      split <;> (try split) <;> rfl
  split
  · rename_i hn
    have : c.op ≠ opPUT := by rw [hn]; decide
    simp [this]
  · split
    · exact h1
    · rw [← h1]
      by_cases hp : c.op = opPUT
      · simp only [hp, if_true]
      · simp only [hp, if_false]; rw [h1, if_neg hp]

section
variable (S : CSys) (i : Nat) (x : InstId) (w : InstRec WCmd) (idx : Nat) (c : WCmd)
  (hidef : S.execIdx i = idx) (hcdef : (w.cmds.getD []).getD idx default = c)
include hidef hcdef

/-- Whether the slot is executed for the first time anywhere. -/
abbrev Fire (S : CSys) (x : InstId) (idx : Nat) (c : WCmd) : Prop :=
  c.op ≠ opNONE ∧ ((x, idx), c) ∉ S.gexec c.key

theorem execCmd_shape :
    (S.execCmd i x w).core = S.core ∧
    (S.execCmd i x w).store = upd S.store i (newStore (S.store i) c) ∧
    (S.execCmd i x w).execIdx = upd S.execIdx i (idx + 1) ∧
    (S.execCmd i x w).gexec =
      (if Fire S x idx c then
        (fun k => if CSys.touches c k then S.gexec k ++ [((x, idx), c)] else S.gexec k)
       else S.gexec) ∧
    (S.execCmd i x w).fired =
      (if Fire S x idx c then
        (match S.slotOp (x, idx) with
          | some p => upd S.fired p.cid (some (CSys.outOf S.gexec c))
          | none => S.fired)
       else S.fired) ∧
    (S.execCmd i x w).outbox = S.outbox ∧
    (S.execCmd i x w).ops = S.ops ∧ (S.execCmd i x w).proposeChan = S.proposeChan ∧
    (S.execCmd i x w).owner = S.owner ∧ (S.execCmd i x w).execLog = S.execLog ∧
    (S.execCmd i x w).execCur = S.execCur ∧ (S.execCmd i x w).execedUpTo = S.execedUpTo := by
  unfold CSys.execCmd
  simp only [hidef, hcdef]
  rw [execStoreAt_eq, hcdef]
  by_cases hn : c.op = opNONE
  · have : ¬ Fire S x idx c := fun h => h.1 hn
    simp only [hn, this, ite_true, ite_false]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial
  · simp only [hn, ite_false, CSys.fire]
    by_cases hg : ((x, idx), c) ∈ S.gexec c.key
    · have : ¬ Fire S x idx c := fun h => h.2 hg
      simp only [hg, this, ite_true, ite_false]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial
    · have : Fire S x idx c := ⟨hn, hg⟩
      simp only [hg, ite_true, ite_false, CSys.slotOp, if_pos this]
      cases (S.owner x).bind (fun ps => ps[idx]?) <;> dsimp only <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial

end

/-! ## Facts about the slot -/

/-- A slot with a non-NONE decided command is in an instance holding its proposals. -/
theorem not_dead {S : CSys} (h0 : PH S) {y : InstId} {v : Val WCmd} {j : Nat} {c' : WCmd}
    (hv : S.committedVal y v) (hj : v.cmds[j]? = some c') (hc : c'.op ≠ opNONE) :
    ¬ S.propDead y := by
  rintro ⟨⟨v', hv', hn⟩, -⟩
  have := h0.uniq hv hv'
  subst this
  rw [isNop_false (List.mem_of_getElem? hj) hc] at hn
  cases hn

section
variable {S : CSys} (h0 : PH S) (hX : InvExec S) {i : Nat} {x : InstId} {rest : List InstId}
  {w : InstRec WCmd} {idx : Nat} {c : WCmd} (hi : i < nR) (hcur : S.execCur i = x :: rest)
  (hw : (S.core.rs i).inst x = some w) (hcdef : (w.cmds.getD []).getD idx default = c)
  (hidx : idx < (w.cmds.getD []).length) (hc : c.op ≠ opNONE)
include h0 hX hi hcur hw hcdef hidx hc

theorem slot_info :
    S.committedVal x (valOf w) ∧ (valOf w).cmds[idx]? = some c ∧
    ∃ p, S.slotOp (x, idx) = some p ∧ p.cmd = c := by
  have hxe : x ∈ S.eseq i := by simp [CSys.eseq, hcur]
  obtain ⟨w', hw', -, -, hcv, -⟩ := eseq_info h0 hX hi hxe
  rw [hw] at hw'; cases hw'
  have hget : (valOf w).cmds[idx]? = some c := by
    simp only [valOf]; rw [← hcdef, List.getElem?_eq_getElem hidx, ← List.getElem_eq_getD]
  refine ⟨hcv, hget, ?_⟩
  rcases hX.slotsVal x _ hcv with hn | ⟨ps, hps, hcm⟩
  · rw [hn] at hget
    cases idx with
    | zero =>
      simp only [noop, List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget; exact (hc rfl).elim
    | succ j => simp [noop] at hget
  · rw [hcm, List.getElem?_map] at hget
    cases hp : ps[idx]? with
    | none => rw [hp] at hget; cases hget
    | some p =>
      rw [hp] at hget
      simp only [Option.map_some, Option.some.injEq] at hget
      exact ⟨p, by simp [CSys.slotOp, hps, hp], hget⟩

end

/-! ## The command step keeps `InvExec` -/

theorem invExec_execCmd {S : CSys} (h0 : PH S) (hX : InvExec S) {i : Nat} {x : InstId}
    {rest : List InstId} {w : InstRec WCmd} (hi : i < nR) (hcur : S.execCur i = x :: rest)
    (hw : (S.core.rs i).inst x = some w) (hidx : S.execIdx i < (w.cmds.getD []).length) :
    InvExec (S.execCmd i x w) := by
  generalize hidef : S.execIdx i = idx at hidx
  generalize hcdef : (w.cmds.getD []).getD idx default = c
  obtain ⟨ecore, est, eidx, egex, efir, eob, eops, echan, eown, elog, ecur, eeu⟩ :=
    execCmd_shape S i x w idx c hidef hcdef
  have hcmdx : cmdsAt (S.core.rs i) x = w.cmds.getD [] := by simp [cmdsAt, hw]
  have hslot := fun (hc : c.op ≠ opNONE) => slot_info h0 hX hi hcur hw hcdef hidx hc
  have hfirst := fun (hc : c.op ≠ opNONE) => exec_first h0 hX hi hcur hw hidef hcdef hidx hc
  have hagain := fun (hc : c.op ≠ opNONE) => exec_again h0 hX hi hcur hw hidef hcdef hidx hc
  generalize S.execCmd i x w = S' at *
  -- the executed sequences
  have hlx : ∀ r k, S'.lexec r k = if r = i ∧ c.op ≠ opNONE ∧ CSys.touches c k then
      S.lexec r k ++ [((x, idx), c)] else S.lexec r k := by
    intro r k
    unfold CSys.lexec CSys.curSlots
    simp only [ecore, elog, ecur, eidx]
    by_cases hr : r = i
    · subst hr
      simp only [hcur, upd_same, slotsOn_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [blk_succ _ k x idx (by rw [hcmdx]; exact hidx), hcmdx, hcdef, hidef]
      by_cases hc : c.op ≠ opNONE ∧ CSys.touches c k
      · rw [if_pos hc, if_pos (by first | exact ⟨rfl, hc⟩ | exact ⟨trivial, hc⟩ | exact hc),
          List.append_assoc]
      · rw [if_neg hc, if_neg (by first | exact (fun h => hc h.2) | exact hc), List.append_nil]
    · simp only [upd_other _ _ _ _ hr, hr, false_and, if_false]
  -- the global sequences
  have hgk : ∀ k, S'.gexec k = if Fire S x idx c ∧ CSys.touches c k then
      S.gexec k ++ [((x, idx), c)] else S.gexec k := by
    intro k; rw [egex]
    by_cases hf : Fire S x idx c
    · rw [if_pos hf]
      by_cases hk : CSys.touches c k
      · rw [if_pos hk, if_pos ⟨hf, hk⟩]
      · rw [if_neg hk, if_neg (fun h => hk h.2)]
    · rw [if_neg hf, if_neg (fun h => hf h.1)]
  have hgpre : ∀ k, S.gexec k <+: S'.gexec k := by
    intro k; rw [hgk]; split
    · exact List.prefix_append _ _
    · exact List.prefix_refl _
  have hgmem : ∀ k e', e' ∈ S'.gexec k ↔
      e' ∈ S.gexec k ∨ (Fire S x idx c ∧ CSys.touches c k ∧ e' = ((x, idx), c)) := by
    intro k e'; rw [hgk]; split
    · rename_i h
      obtain ⟨hf, hk⟩ := h
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro (a | a)
        · exact Or.inl a
        · exact Or.inr ⟨hf, hk, a⟩
      · rintro (a | ⟨-, -, a⟩)
        · exact Or.inl a
        · exact Or.inr a
    · rename_i h
      constructor
      · exact Or.inl
      · rintro (h' | ⟨h1, h2, -⟩)
        · exact h'
        · exact absurd ⟨h1, h2⟩ h
  have hwpre : ∀ {l l' : List (Slot × WCmd)}, l <+: l' → CSys.writes l <+: CSys.writes l' := by
    intro l l' ⟨t, ht⟩; exact ⟨CSys.writes t, by rw [← ht, writes_append]⟩
  have hcvS : ∀ y v, S'.committedVal y v ↔ S.committedVal y v := by
    intro y v; simp only [CSys.committedVal, ecore]
  have hso' : S'.slotOp = S.slotOp := by funext s; simp only [CSys.slotOp, eown]
  have hdE : S'.dEdge = S.dEdge := by funext a b; simp only [CSys.dEdge, hcvS]
  have hsO : S'.sccOrd = S.sccOrd := by funext a b; simp only [CSys.sccOrd, hcvS]
  have hes : S'.eseq = S.eseq := by funext r; simp only [CSys.eseq, elog, ecur]
  have hdead : ∀ y, S'.propDead y ↔ S.propDead y := by
    intro y; simp only [CSys.propDead, hcvS, ecore]
  have hready : S'.ready = S.ready := by funext r y; simp only [CSys.ready, ecore, elog]
  have hsto : ∀ r, S'.store r = if r = i then newStore (S.store i) c else S.store r := by
    intro r; rw [est, upd_apply]
  -- the global sequences' conjuncts
  have hcops :
      (∀ k k' e e' (p p' : Proposal WCmd), e ∈ S'.gexec k → e' ∈ S'.gexec k' →
        S'.slotOp e.1 = some p → S'.slotOp e'.1 = some p' → p.cid = p'.cid → e.1 = e'.1) ∧
      (∀ k, ((S'.gexec k).map (·.1)).Nodup) ∧
      (∀ k e, e ∈ S'.gexec k → CSys.touches e.2 k ∧ e.2.op ≠ opNONE ∧
        (∀ k', CSys.touches e.2 k' → e ∈ S'.gexec k') ∧
        (∃ p, S'.slotOp e.1 = some p ∧ p.cmd = e.2) ∧
        ∃ v, S'.committedVal e.1.1 v ∧ v.cmds[e.1.2]? = some e.2) ∧
      (∀ cid o, S'.fired cid = some o ↔
        ∃ e p, e ∈ S'.gexec e.2.key ∧ S'.slotOp e.1 = some p ∧ p.cid = cid ∧
          o = CSys.outOf (fun k => CSys.before (S'.gexec k) e) e.2) := by
    have c2 := hX.opSlot
    have c3 := hX.gNodup
    have c4 := hX.gEntry
    have c5 := hX.firedOk
    by_cases hf : Fire S x idx c
    case neg =>
      have hg' : S'.gexec = S.gexec := by funext k; rw [hgk, if_neg (fun h => hf h.1)]
      have hf' : S'.fired = S.fired := by rw [efir, if_neg hf]
      simp only [hg', hf', hso', hcvS]
      exact ⟨c2, c3, c4, c5⟩
    case pos =>
      obtain ⟨hcn, hg⟩ := hf
      obtain ⟨hcvx, hcmdi, p, hp, hpc⟩ := hslot hcn
      -- no executed slot is the new one, or another slot of its op
      have hE : ∀ k2 e2, e2 ∈ S.gexec k2 → e2.1 = (x, idx) → False := by
        intro k2 e2 hm2 he
        obtain ⟨-, -, d3, -, v, hv, hvc⟩ := c4 k2 e2 hm2
        rw [he] at hv hvc
        have := h0.uniq hv hcvx
        subst this
        simp only at hvc
        rw [hcmdi] at hvc
        have hc2 : e2.2 = c := (Option.some.inj hvc).symm
        have he' : e2 = ((x, idx), c) := by
          obtain ⟨a, b⟩ := e2; simp only at he hc2; subst he hc2; rfl
        subst he'
        exact hg (d3 c.key (Or.inl rfl))
      have hEn : ∀ k, ((x, idx), c) ∉ S.gexec k := fun k h => hE k _ h rfl
      have hK : ∀ k2 e2 p2, e2 ∈ S.gexec k2 → S.slotOp e2.1 = some p2 → p2.cid = p.cid → False := by
        intro k2 e2 p2 hm2 hs2 hc2
        by_cases he : e2.1 = (x, idx)
        · exact hE k2 e2 hm2 he
        · obtain ⟨-, hn2, -, -, v, hv, hvc⟩ := c4 k2 e2 hm2
          rcases hX.tokSlot (x, idx) e2.1 p p2 (Ne.symm he) hp hs2 hc2.symm with h | h
          · exact not_dead h0 hcvx hcmdi hcn h
          · exact not_dead h0 hv hvc hn2 h
      have hf' : ∀ cid, S'.fired cid =
          if cid = p.cid then some (CSys.outOf S.gexec c) else S.fired cid := by
        intro cid; rw [efir, if_pos ⟨hcn, hg⟩, hp]; simp only [upd_apply]
      have hfire : Fire S x idx c := ⟨hcn, hg⟩
      -- the sequences before the new slot are the old ones
      have hbnew : (fun k => CSys.before (S'.gexec k) ((x, idx), c)) = S.gexec := by
        funext k; rw [hgk]; split
        · exact takeWhile_split _ [] _ (hEn k)
        · exact before_not_mem (hEn k)
      -- the sequences before an old slot are the old ones, at the keys it touches
      have hbold : ∀ e', (∀ k, CSys.touches e'.2 k → e' ∈ S.gexec k) →
          CSys.outOf (fun k => CSys.before (S'.gexec k) e') e'.2 =
            CSys.outOf (fun k => CSys.before (S.gexec k) e') e'.2 := by
        intro e' hall
        refine outOf_congr _ (fun k hk => ?_)
        rw [hgk]; split
        · exact before_append_of_mem _ (hall k hk)
        · rfl
      refine ⟨fun k1 k2 e1 e2 p1 p2 hm1 hm2 hs1 hs2 hc12 => ?_, fun k => ?_, fun k e' he' => ?_,
        fun cid o => ?_⟩
      · rw [hso'] at hs1 hs2
        rcases (hgmem k1 e1).mp hm1 with g1 | ⟨-, -, rfl⟩ <;>
          rcases (hgmem k2 e2).mp hm2 with g2 | ⟨-, -, rfl⟩
        · exact c2 k1 k2 e1 e2 p1 p2 g1 g2 hs1 hs2 hc12
        · rw [hp] at hs2; cases hs2; exact (hK k1 e1 p1 g1 hs1 hc12).elim
        · rw [hp] at hs1; cases hs1; exact (hK k2 e2 p2 g2 hs2 hc12.symm).elim
        · rfl
      · rw [hgk]; split
        · rw [List.map_append, List.nodup_append]
          refine ⟨c3 k, by simp, fun a ha b hb e => ?_⟩
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
          obtain ⟨e2, hm2, rfl⟩ := List.mem_map.mp ha
          exact hE _ e2 hm2 (e.trans hb)
        · exact c3 k
      · rw [hso']
        rcases (hgmem k e').mp he' with g | ⟨-, hk, rfl⟩
        · obtain ⟨d1, d2, d3, d4, v, hv, hvc⟩ := c4 k e' g
          exact ⟨d1, d2, fun k' hk' => (hgpre k').subset (d3 k' hk'), d4, v, (hcvS _ _).mpr hv, hvc⟩
        · refine ⟨hk, hcn, fun k' hk' => ?_, ⟨p, hp, hpc⟩, _, (hcvS _ _).mpr hcvx, hcmdi⟩
          exact (hgmem k' _).mpr (Or.inr ⟨hfire, hk', rfl⟩)
      · rw [hf']
        split
        · rename_i hcid; subst hcid
          constructor
          · intro ho
            refine ⟨((x, idx), c), p, ?_, by rw [hso']; exact hp, rfl, ?_⟩
            · exact (hgmem _ _).mpr (Or.inr ⟨hfire, Or.inl rfl, rfl⟩)
            · rw [← (Option.some.inj ho)]; simp only; rw [hbnew]
          · rintro ⟨e', p', hm', hs', hc', rfl⟩
            rw [hso'] at hs'
            rcases (hgmem _ e').mp hm' with g | ⟨-, -, rfl⟩
            · exact (hK _ e' p' g hs' hc').elim
            · simp only; rw [hbnew]
        · rename_i hcid
          rw [c5 cid o]
          constructor
          · rintro ⟨e', p', hm', hs', hc', ho⟩
            refine ⟨e', p', (hgpre _).subset hm', by rw [hso']; exact hs', hc', ?_⟩
            rw [ho, hbold e' (c4 _ e' hm').2.2.1]
          · rintro ⟨e', p', hm', hs', hc', ho⟩
            rw [hso'] at hs'
            rcases (hgmem _ e').mp hm' with g | ⟨-, -, rfl⟩
            · refine ⟨e', p', g, hs', hc', ?_⟩
              rw [ho, hbold e' (c4 _ e' g).2.2.1]
            · rw [hp] at hs'; cases hs'; exact absurd hc'.symm hcid
  refine
    { outboxSuffix := fun fr to => by rw [ecore, eob]; exact hX.outboxSuffix fr to
      logNodup := fun r hr => by rw [elog]; exact hX.logNodup r hr
      logCommitted := fun r hr y hy => by
        rw [elog] at hy
        obtain ⟨w', h1, h2, h3, h4⟩ := hX.logCommitted r hr y hy
        exact ⟨w', by rw [ecore]; exact h1, h2, h3, (hcvS _ _).mpr h4⟩
      logClosed := fun r hr y hy z hz => by
        rw [elog] at hy; rw [ecore] at hz; rw [elog, ecur]; exact hX.logClosed r hr y hy z hz
      cursor := fun r hr => ?_
      wPrefix := fun r hr k => ?_
      storeOk := fun r hr k => ?_
      inGlobal := fun r hr k pre e post hsp => ?_
      slotsVal := fun y v h => by rw [eown]; exact hX.slotsVal y v ((hcvS y v).mp h)
      ownerInit := fun y c' s d h => by
        rw [ecore] at h; rw [eown]; exact hX.ownerInit y c' s d h
      ownerOps := fun y ps h => by rw [eown] at h; rw [eops]; exact hX.ownerOps y ps h
      opsOk := fun j p h => by rw [eops] at h; exact hX.opsOk j p h
      opsNodup := by rw [eops]; exact hX.opsNodup
      opSlot := hcops.1
      gNodup := hcops.2.1
      gEntry := hcops.2.2.1
      firedOk := hcops.2.2.2
      reach := fun r hr a b => by rw [hes, hdE]; exact hX.reach r hr a b
      ord := fun r hr l1 l2 a b => by rw [hes, hdE, hsO]; exact hX.ord r hr l1 l2 a b
      gloc := fun k e' he' => ?_
      tokSlot := fun s s' p p' => by rw [hso', hdead, hdead]; exact hX.tokSlot s s' p p'
      tokChan := fun j p s p' => by rw [echan, hso', hdead]; exact hX.tokChan j p s p'
      chanOnce := fun j1 j2 n m p p' => by rw [echan]; exact hX.chanOnce j1 j2 n m p p'
      chanOps := fun j p => by rw [echan, eops]; exact hX.chanOps j p
      execLo := fun r hr q hq => by rw [eeu]; exact hX.execLo r hr q hq
      exeUpTo := fun r hr q hq n hn => by
        rw [eeu] at hn; rw [elog]; exact hX.exeUpTo r hr q hq n hn
      ownerLb := fun r y w lb ps h1 h2 h3 => by
        rw [ecore] at h1; rw [eown]; exact hX.ownerLb r y w lb ps h1 h2 h3
      ownerName := fun y ps h => by rw [eown] at h; rw [ecore]; exact hX.ownerName y ps h }
  · -- cursor
    have := hX.cursor r hr
    rw [ecur, eidx, ecore, elog, hready]
    by_cases h : r = i
    · subst h
      rw [upd_same]
      obtain ⟨-, h2⟩ := this
      refine ⟨fun h => (by rw [hcur] at h; cases h), fun hne => ?_⟩
      obtain ⟨done, C, a1, a2, a3, a4, a5, a6, a7⟩ := h2 hne
      refine ⟨done, C, a1, a2, a3, a4, a5, a6, fun y w' hy hw' => ?_⟩
      rw [hcur] at hy; simp only [List.head?_cons, Option.some.injEq] at hy; subst hy
      rw [hw] at hw'; cases hw'; omega
    · rw [upd_other _ _ _ _ h]; exact this
  · -- wPrefix
    rw [hlx]
    split
    · rename_i hc; obtain ⟨rfl, hcn, hk⟩ := hc
      by_cases hg : ((x, idx), c) ∈ S.gexec c.key
      · obtain ⟨pre, post, hgd, hwr⟩ := (hagain hcn hg).1 k hk
        rw [hgk, if_neg (fun h => h.1.2 hg), hgd, writes_append, ← hwr, writes_append]
        exact ⟨CSys.writes post, by
          rw [show ((x, idx), c) :: post = [((x, idx), c)] ++ post from rfl, writes_append]
          simp [List.append_assoc]⟩
      · rw [hgk, if_pos ⟨⟨hcn, hg⟩, hk⟩, writes_append, writes_append, hfirst hcn hg k hk]
        exact List.prefix_refl _
    · exact (hX.wPrefix r hr k).trans (hwpre (hgpre k))
  · -- storeOk
    rw [hlx, hsto]
    by_cases hr' : r = i
    · subst hr'
      simp only [if_true, true_and]
      unfold newStore
      by_cases hc : c.op ≠ opNONE ∧ CSys.touches c k
      · rw [if_pos hc, lastPut_snoc, ← hX.storeOk r hr k]
        by_cases hp : c.op = opPUT
        · have hk := (touches_iff_of_ne (by rw [hp]; decide)).mp hc.2
          simp only [hp, if_true]; rw [← hk, upd_same]
        · simp only [hp, if_false]
      · rw [if_neg hc]
        by_cases hp : c.op = opPUT
        · have : k ≠ c.key := fun e => hc ⟨by rw [hp]; decide, Or.inl e.symm⟩
          simp only [hp, if_true]; rw [upd_other _ _ _ _ this]; exact hX.storeOk r hr k
        · simp only [hp, if_false]; exact hX.storeOk r hr k
    · simp only [hr', if_false, false_and]; exact hX.storeOk r hr k
  · -- inGlobal
    rw [hlx] at hsp
    split at hsp
    · rename_i hc; obtain ⟨rfl, hcn, hk⟩ := hc
      rcases decomp_snoc hsp with ⟨rfl, rfl, rfl⟩ | ⟨post', rfl, hsp'⟩
      · by_cases hg : ((x, idx), c) ∈ S.gexec c.key
        · obtain ⟨gpre, gpost, hgd, hwr⟩ := (hagain hcn hg).1 k hk
          refine ⟨gpre, gpost, ?_, hwr.symm⟩
          rw [hgk, if_neg (fun h => h.1.2 hg)]; exact hgd
        · refine ⟨S.gexec k, [], ?_, (hfirst hcn hg k hk).symm⟩
          rw [hgk, if_pos ⟨⟨hcn, hg⟩, hk⟩]
      · obtain ⟨gpre, gpost, hgd, hwr⟩ := hX.inGlobal r hr _ pre e post' hsp'
        obtain ⟨t, ht⟩ := hgpre k
        exact ⟨gpre, gpost ++ t, by rw [← ht, hgd]; simp, hwr⟩
    · obtain ⟨gpre, gpost, hgd, hwr⟩ := hX.inGlobal r hr k pre e post hsp
      obtain ⟨t, ht⟩ := hgpre k
      exact ⟨gpre, gpost ++ t, by rw [← ht, hgd]; simp, hwr⟩
  · -- gloc
    rcases (hgmem k e').mp he' with g | ⟨⟨hcn, -⟩, hk, rfl⟩
    · obtain ⟨r, hr, h⟩ := hX.gloc k e' g
      refine ⟨r, hr, ?_⟩
      rw [hlx]; split
      · exact List.mem_append_left _ h
      · exact h
    · exact ⟨i, hi, by rw [hlx, if_pos ⟨rfl, hcn, hk⟩]; simp⟩

end ExecOrd

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
