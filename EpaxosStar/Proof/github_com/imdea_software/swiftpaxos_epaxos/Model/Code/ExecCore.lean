/-
The execution-consistency argument of the code-level system (ported from `Epaxos/`'s
`Model/Proof/ExecCore.lean`; notes/epaxos-optimized-quorum-plan.md §12.4).

Two interfering decided instances are executed in the same order at every replica (`transfer`):
by **Visibility** (M2, Inv. 2) one is in the other's deps, so one reaches the other in the decided
graph (`cover`: interference of two executed commands is `state.Conflict` on client commands whose
range does not wrap, `scanOk`); the execution sequences are closed under its edges
(`InvExec.reach`) and ordered by it (`InvExec.ord`). Hence a slot executed first anywhere sees the
global writes of its key (`exec_first`), and a slot executed again sees the writes that preceded
its first execution (`exec_again`). Of the protocol, only Agreement, Visibility and reachability
(`PH`) are used.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.ExecList
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.Facts
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Status

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
variable [EpN]

open github_com.imdea_software.swiftpaxos_epaxos.kvs

namespace ExecOrd

/-! ## What the execution proofs use of the protocol -/

/-- The protocol facts the execution proofs use: the core is reachable, with Agreement and
Visibility (M2's theorems, taken as hypotheses). -/
structure PH (S : CSys) : Prop where
  reach : Reachable S.core
  agr : agreement S.core
  vis : visibility S.core

theorem PH.uniq {S : CSys} (h0 : PH S) {x : InstId} {v v' : Val WCmd} (h1 : S.committedVal x v)
    (h2 : S.committedVal x v') : v = v' := committedVal_unique h0.agr h1 h2

/-- An instance a replica holds is of a replica's row. -/
theorem inst_q_lt {S : Sys WCmd} (hR : Reachable S) {p : Nat} {x : InstId} {r : InstRec WCmd}
    (h : (S.rs p).inst x = some r) : x.q < nR :=
  okName_lt (rs_high_reachable S hR) (((namesInv_reachable S hR).st p).1 x r h)

/-! ## Interference and `state.Conflict` -/

/-- Interference of two executed commands (two commands on one key, neither NONE, one of them a
PUT; or a SCAN and a PUT of a key of its range): what execution consistency needs. -/
def interfere1 (c c' : WCmd) : Prop :=
  (c.key = c'.key ∧ (c.op = opPUT ∨ c'.op = opPUT) ∧ c.op ≠ opNONE ∧ c'.op ≠ opNONE) ∨
    (c.op = opSCAN ∧ c'.op = opPUT ∧ c'.key ∈ rangeKeys c) ∨
    (c.op = opPUT ∧ c'.op = opSCAN ∧ c.key ∈ rangeKeys c')

/-- Interference of two batches. -/
def interfere (a b : List WCmd) : Prop := ∃ c ∈ a, ∃ c' ∈ b, interfere1 c c'

theorem opSCAN_ne_NONE : opSCAN ≠ opNONE := by decide
theorem opPUT_ne_NONE : opPUT ≠ opNONE := by decide

theorem interfere1_left {c c' : WCmd} (h : interfere1 c c') : c.op ≠ opNONE := by
  rcases h with ⟨-, -, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · rw [h]; exact opSCAN_ne_NONE
  · rw [h]; exact opPUT_ne_NONE

theorem interfere1_right {c c' : WCmd} (h : interfere1 c c') : c'.op ≠ opNONE := by
  rcases h with ⟨-, -, -, h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
  · exact h
  · rw [h]; exact opPUT_ne_NONE
  · rw [h]; exact opSCAN_ne_NONE

/-- A key of a SCAN's range lies between its first and last key (signed). -/
theorem rangeKeys_bounds {c : WCmd} {k : w64} (hk : k ∈ rangeKeys c) :
    sint.Z c.key ≤ sint.Z k ∧ sint.Z k ≤ sint.Z (c.key + leToU64 (c.val.take 8)) := by
  unfold rangeKeys at hk
  dsimp only at hk
  split at hk
  · rename_i hle
    obtain ⟨j, hj, hjk⟩ := List.mem_map.mp hk
    have hj := List.mem_range.mp hj
    have hlo : -2^63 ≤ c.key.toInt := BitVec.le_toInt c.key
    have hhi : (c.key + leToU64 (c.val.take 8)).toInt < 2^63 := BitVec.toInt_lt
    simp only [sint.Z] at hle hj ⊢
    have e : k.toInt = c.key.toInt + j := by
      rw [← hjk]
      simp only [W64, BitVec.toInt_add, BitVec.toInt_ofInt, Int.add_bmod_bmod]
      rw [Int.bmod_eq_of_le] <;> omega
    constructor <;> omega
  · simp at hk

theorem wConflict_scan_put {s p : WCmd} (hs : s.op = opSCAN) (hp : p.op = opPUT)
    (h1 : sint.Z s.key ≤ sint.Z p.key) (h2 : sint.Z p.key ≤ sint.Z (s.key + leToU64 (s.val.take 8))) :
    wConflict s p = true := by
  have hp' : p.op ≠ opSCAN := by rw [hp]; exact opPUT_ne_SCAN
  unfold wConflict
  rw [if_neg (fun h => hp' h.2), if_pos hs]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  exact ⟨⟨h1, h2⟩, Or.inr hp⟩

theorem wConflict_key {g d : WCmd} (hg : g.op ≠ opSCAN) (hd : d.op ≠ opSCAN) (hk : g.key = d.key)
    (hp : g.op = opPUT ∨ d.op = opPUT) : wConflict g d = true := by
  unfold wConflict
  simpa [hg, hd, hk] using hp

/-- On commands whose range does not wrap, interference is `state.Conflict`. -/
theorem interfere1_conflict {c c' : WCmd} (hok : scanOk c) (hok' : scanOk c')
    (h : interfere1 c c') : wConflict c c' = true := by
  rcases h with ⟨hk, hp, -, -⟩ | ⟨hs, hp, hr⟩ | ⟨hp, hs, hr⟩
  · by_cases hc : c.op = opSCAN
    · have hp' : c'.op = opPUT := hp.resolve_left (by rw [hc]; exact opPUT_ne_SCAN.symm)
      exact wConflict_scan_put hc hp' (by rw [hk]; exact Int.le_refl _) (by rw [← hk]; exact hok hc)
    · by_cases hc' : c'.op = opSCAN
      · have hp' : c.op = opPUT := hp.resolve_right (by rw [hc']; exact opPUT_ne_SCAN.symm)
        rw [wConflict_symm]
        exact wConflict_scan_put hc' hp' (by rw [hk]; exact Int.le_refl _) (by rw [hk]; exact hok' hc')
      · exact wConflict_key hc hc' hk hp
  · have hb := rangeKeys_bounds hr
    exact wConflict_scan_put hs hp hb.1 hb.2
  · have hb := rangeKeys_bounds hr
    rw [wConflict_symm]
    exact wConflict_scan_put hs hp hb.1 hb.2

theorem isNop_false {l : List WCmd} {c : WCmd} (h : c ∈ l) (hc : c.op ≠ opNONE) :
    isNop l = false := by
  cases l with
  | nil => simp at h
  | cons d t =>
    cases t with
    | nil =>
      have e : c = d := List.mem_singleton.mp h
      subst e
      show (c.op == opNONE) = false
      simp [hc]
    | cons d' t' => rfl

section
variable {S : CSys} (h0 : PH S) (hX : InvExec S)
include h0 hX

/-- A non-NONE command of a decided value is a client command, whose range does not wrap. -/
theorem cmd_scanOk {x : InstId} {v : Val WCmd} (hv : S.committedVal x v) {c : WCmd}
    (hc : c ∈ v.cmds) (hn : c.op ≠ opNONE) : scanOk c := by
  rcases hX.slotsVal x v hv with h | ⟨ps, hps, h⟩
  · rw [h] at hc
    simp only [noop, List.mem_singleton] at hc
    subst hc
    exact (hn rfl).elim
  · rw [h] at hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    exact hX.opsOk x.q p (hX.ownerOps x ps hps p hp)

/-- **Visibility on executed commands.** Two interfering decided instances: one is in the other's
deps. -/
theorem cover {a b : InstId} (hab : a ≠ b) {va vb : Val WCmd} (hva : S.committedVal a va)
    (hvb : S.committedVal b vb) (hi : interfere va.cmds vb.cmds) :
    inDeps va.deps b = true ∨ inDeps vb.deps a = true := by
  obtain ⟨c, hc, c', hc', h1⟩ := hi
  have hn := interfere1_left h1
  have hn' := interfere1_right h1
  have hcf := interfere1_conflict (cmd_scanOk h0 hX hva hc hn) (cmd_scanOk h0 hX hvb hc' hn') h1
  obtain ⟨ba, hba⟩ := hva
  obtain ⟨bb, hbb⟩ := hvb
  refine h0.vis a b ba bb va vb hab hba hbb (isNop_false hc hn) (isNop_false hc' hn') ?_
  unfold conflictBatch
  exact List.any_eq_true.mpr ⟨c, hc, List.any_eq_true.mpr ⟨c', hc', hcf⟩⟩

end

/-! ## The execution sequence -/

section
variable {S : CSys} (h0 : PH S) (hX : InvExec S)
include h0 hX

/-- A member of an execution sequence is committed at its replica, with the decided value. -/
theorem eseq_info {r : Nat} (hr : r < nR) {a : InstId} (ha : a ∈ S.eseq r) :
    ∃ w, (S.core.rs r).inst a = some w ∧ stCOMMITTED ≤ w.status ∧ w.cmds ≠ none ∧
      S.committedVal a (valOf w) ∧ a.q < nR := by
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨w, hw, hs, hc, hv⟩ := hX.logCommitted r hr a h
    exact ⟨w, hw, hs, hc, hv, inst_q_lt h0.reach hw⟩
  · have hne : S.execCur r ≠ [] := List.ne_nil_of_mem h
    obtain ⟨-, -, -, -, -, hrd, -⟩ := (hX.cursor r hr).2 hne
    obtain ⟨w, hw, hs, hc, -⟩ := hrd a h
    exact ⟨w, hw, hs, hc, committedVal_of_rec h0.reach hw hs, inst_q_lt h0.reach hw⟩

theorem eseq_nodup {r : Nat} (hr : r < nR) : (S.eseq r).Nodup := by
  unfold CSys.eseq
  rw [List.nodup_append]
  refine ⟨hX.logNodup r hr, ?_, ?_⟩
  · by_cases hne : S.execCur r = []
    · rw [hne]; exact List.nodup_nil
    · obtain ⟨done, C, h1, h2, -⟩ := (hX.cursor r hr).2 hne
      have : (sccSort (S.core.rs r) C).Nodup := (List.mergeSort_perm C _).nodup_iff.mpr h2
      rw [h1] at this
      exact (List.nodup_append.mp this).2.1
  · intro a ha b hb e
    subst e
    have hne : S.execCur r ≠ [] := List.ne_nil_of_mem hb
    obtain ⟨-, -, -, -, -, hrd, -⟩ := (hX.cursor r hr).2 hne
    obtain ⟨w', -, -, -, hn⟩ := hrd a hb
    exact hn ha

/-- The commands a replica holds for a member of its execution sequence are the decided ones. -/
theorem cmdsAt_eseq {r : Nat} (hr : r < nR) {a : InstId} (ha : a ∈ S.eseq r) {v : Val WCmd}
    (hv : S.committedVal a v) : cmdsAt (S.core.rs r) a = v.cmds := by
  obtain ⟨w, hw, -, -, hc, -⟩ := eseq_info h0 hX hr ha
  have := h0.uniq hc hv
  subst this
  simp [cmdsAt, hw, valOf]

theorem cmdsAt_eseq2 {r s : Nat} (hr : r < nR) (hs : s < nR) {a : InstId} (ha : a ∈ S.eseq r)
    (ha' : a ∈ S.eseq s) : cmdsAt (S.core.rs r) a = cmdsAt (S.core.rs s) a := by
  obtain ⟨w, -, -, -, hc, -⟩ := eseq_info h0 hX hr ha
  rw [cmdsAt_eseq h0 hX hr ha hc, cmdsAt_eseq h0 hX hs ha' hc]

/-- What comes before the head of the component (or a logged instance) is logged. -/
theorem before_head {r : Nat} (hr : r < nR) {u v : InstId}
    (hv : v ∈ S.execLog r ∨ (S.execCur r).head? = some v) (h : before (S.eseq r) u v) :
    u ∈ S.execLog r := by
  have hn := eseq_nodup h0 hX hr
  have hu := (before_mem h).1
  rcases List.mem_append.mp hu with h1 | h1
  · exact h1
  · exfalso
    rcases hv with hv | hv
    · exact before_asymm hn h (before_append hv h1)
    · cases hc : S.execCur r with
      | nil => rw [hc] at h1; cases h1
      | cons y rest =>
        rw [hc] at hv h1; simp only [List.head?_cons, Option.some.injEq] at hv; subst hv
        rcases List.mem_cons.mp h1 with h2 | h2
        · subst h2; exact before_irrefl hn h
        · refine before_asymm hn h ⟨S.execLog r ++ [y], rest, ?_, by simp, h2⟩
          simp [CSys.eseq, hc]

theorem lexec_eseq {r : Nat} {e : Slot × WCmd} {k : w64} (he : e ∈ S.lexec r k) :
    e.1.1 ∈ S.eseq r := by
  obtain ⟨-, h | ⟨h, -⟩⟩ := (mem_lexec S r k e).mp he
  · exact List.mem_append_left _ h
  · refine List.mem_append_right _ ?_
    cases hc : S.execCur r with
    | nil => rw [hc] at h; cases h
    | cons y rest => rw [hc] at h; simp only [List.head?_cons, Option.some.injEq] at h; simp [h]

theorem lexec_nodup {r : Nat} (hr : r < nR) (k : w64) : (S.lexec r k).Nodup := by
  refine List.Nodup.sublist (lexec_sublist S r k) (slotsOn_nodup _ k _ ?_)
  refine List.Nodup.sublist ?_ (eseq_nodup h0 hX hr)
  exact List.Sublist.append_left (List.take_sublist _ _) _

theorem before_lexec {r : Nat} {k : w64} {u v : Slot × WCmd} (h : before (S.lexec r k) u v) :
    (u.1.1 = v.1.1 ∧ u.1.2 < v.1.2) ∨ before (S.eseq r) u.1.1 v.1.1 := by
  rcases before_slotsOn _ _ k u v (before_sublist (lexec_sublist S r k) h) with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (before_sublist (List.Sublist.append_left (List.take_sublist _ _) _) h1)

end

/-! ## Order transfer -/

section
variable {S : CSys} (h0 : PH S) (hX : InvExec S)
include h0 hX

theorem reach_tg {r : Nat} (hr : r < nR) {a b : InstId} (ha : a ∈ S.eseq r)
    (h : Relation.TransGen S.dEdge a b) : b ∈ S.eseq r := by
  induction h with
  | single h => exact hX.reach r hr _ _ ha h
  | tail _ h ih => exact hX.reach r hr _ _ ih h

theorem ord_before {r : Nat} (hr : r < nR) {a b : InstId} (h : before (S.eseq r) a b)
    (ht : Relation.TransGen S.dEdge a b) : Relation.TransGen S.dEdge b a ∧ S.sccOrd a b := by
  obtain ⟨l1, l2, he, h1, h2⟩ := h
  exact hX.ord r hr l1 l2 a b he h1 h2 ht

omit hX in
theorem sccOrd_antisymm {a b : InstId} (h1 : S.sccOrd a b) (h2 : S.sccOrd b a) : a = b := by
  obtain ⟨va, vb, ha, hb, h1⟩ := h1
  obtain ⟨vb', va', hb', ha', h2⟩ := h2
  have e1 := h0.uniq ha ha'
  have e2 := h0.uniq hb hb'
  subst e1 e2
  obtain ⟨q1, i1⟩ := a
  obtain ⟨q2, i2⟩ := b
  simp only [InstId.mk.injEq] at *
  rcases h1 with h1 | ⟨e, h1⟩ <;> rcases h2 with h2 | ⟨e', h2⟩
  · omega
  · rw [e'] at h1; omega
  · rw [e] at h2; omega
  · omega

/-- **Order transfer.** Two interfering decided instances: if `a` is in `r`'s execution sequence,
before `b` or without `b`, then wherever `b` is executed, `a` comes before it. -/
theorem transfer {r s : Nat} (hr : r < nR) (hs : s < nR) {a b : InstId} (hab : a ≠ b)
    (hint : ∃ va vb, S.committedVal a va ∧ S.committedVal b vb ∧ interfere va.cmds vb.cmds)
    (ha : a ∈ S.eseq r) (hrb : b ∉ S.eseq r ∨ before (S.eseq r) a b) (hb : b ∈ S.eseq s) :
    before (S.eseq s) a b := by
  obtain ⟨va, vb, hva, hvb, hi⟩ := hint
  have haq := (eseq_info h0 hX hr ha).choose_spec.2.2.2.2
  have hbq := (eseq_info h0 hX hs hb).choose_spec.2.2.2.2
  have hns := eseq_nodup h0 hX hs
  rcases cover h0 hX hab hva hvb hi with hc | hc
  · -- `a → b`
    have hE : S.dEdge a b := ⟨va, hva, hbq, hc⟩
    have hbr : b ∈ S.eseq r := hX.reach r hr a b ha hE
    have hbef : before (S.eseq r) a b := hrb.resolve_left (fun h => h hbr)
    obtain ⟨hba, ho⟩ := ord_before h0 hX hr hbef (.single hE)
    have has : a ∈ S.eseq s := reach_tg h0 hX hs hb hba
    rcases before_or hab has hb with h | h
    · exact h
    · exact absurd (sccOrd_antisymm h0 ho (ord_before h0 hX hs h hba).2) hab
  · -- `b → a`
    have hE : S.dEdge b a := ⟨vb, hvb, haq, hc⟩
    have has : a ∈ S.eseq s := hX.reach s hs b a hb hE
    rcases before_or hab has hb with h | h
    · exact h
    · obtain ⟨hab', ho⟩ := ord_before h0 hX hs h (.single hE)
      have hbr : b ∈ S.eseq r := reach_tg h0 hX hr ha hab'
      have hbef : before (S.eseq r) a b := hrb.resolve_left (fun h => h hbr)
      exact absurd (sccOrd_antisymm h0 (ord_before h0 hX hr hbef hab').2 ho) hab

end

/-! ## The executor's slot -/

theorem mem_writes {l : List (Slot × WCmd)} {z : Slot × WCmd} :
    z ∈ CSys.writes l ↔ z ∈ l ∧ z.2.op = opPUT := by
  simp [CSys.writes]

theorem nodup_of_map {α β : Type} (f : α → β) {l : List α} (h : (l.map f).Nodup) : l.Nodup := by
  unfold List.Nodup at *; rw [List.pairwise_map] at h; exact h.imp (fun h e => h (congrArg f e))

theorem gexec_nodup {S : CSys} (hX : InvExec S) (k : w64) : (S.gexec k).Nodup :=
  nodup_of_map _ (hX.gNodup k)

section
variable {S : CSys} (h0 : PH S) (hX : InvExec S) {i : Nat} {x : InstId} {rest : List InstId}
  {w : InstRec WCmd} {idx : Nat} {c : WCmd} (hi : i < nR) (hcur : S.execCur i = x :: rest)
  (hw : (S.core.rs i).inst x = some w) (hidef : S.execIdx i = idx)
  (hcdef : (w.cmds.getD []).getD idx default = c)
  (hidx : idx < (w.cmds.getD []).length) (hc : c.op ≠ opNONE)
include h0 hX hi hcur hw hidef hcdef hidx hc

omit h0 hX hw hidef hcdef hidx hc in
theorem x_eseq : x ∈ S.eseq i := by simp [CSys.eseq, hcur]

omit h0 hX hcur hidef in
/-- The slot being executed, as a slot of the decided commands. -/
theorem e_slotAt (k : w64) (hk : CSys.touches c k) : slotAt (cmdsAt (S.core.rs i) x) k ((x, idx), c) := by
  simp only [cmdsAt, hw, Option.bind_some]
  exact ⟨hidx, hcdef.symm, hc, hk⟩

omit hi hcur hw hidef hcdef hidx hc in
/-- A slot of a member of two execution sequences is a slot at both. -/
theorem slotAt_move {r s : Nat} (hr : r < nR) (hs : s < nR) {y : InstId} (hy : y ∈ S.eseq r)
    (hy' : y ∈ S.eseq s) {k : w64} {z : Slot × WCmd} (h : slotAt (cmdsAt (S.core.rs r) y) k z) :
    slotAt (cmdsAt (S.core.rs s) y) k z := by
  rw [← cmdsAt_eseq2 h0 hX hr hs hy hy']; exact h

omit hidef in
/-- The interference of the executed slot with a PUT of a key it touches (stage 2: a SCAN's range
key by `interfere`'s range clause). -/
theorem slot_interfere (k : w64) (hk : CSys.touches c k) (r : Nat) (hr : r < nR) (z : Slot × WCmd)
    (hy : z.1.1 ∈ S.eseq r)
    (hzs : slotAt (cmdsAt (S.core.rs r) z.1.1) k z) (hput : z.2.op = opPUT) :
    ∃ va vb, S.committedVal z.1.1 va ∧ S.committedVal x vb ∧ interfere va.cmds vb.cmds := by
  have hxi := x_eseq hi hcur
  obtain ⟨wy, -, -, -, hcy, -⟩ := eseq_info h0 hX hr hy
  obtain ⟨wx, -, -, -, hcx, -⟩ := eseq_info h0 hX hi hxi
  refine ⟨_, _, hcy, hcx, ?_⟩
  have hcy' := cmdsAt_eseq h0 hX hr hy hcy
  have hcx' := cmdsAt_eseq h0 hX hi hxi hcx
  obtain ⟨z1, z2, z3, z4⟩ := hzs
  obtain ⟨f1, f2, f3, -⟩ := e_slotAt hi hw hcdef hidx hc k hk
  rw [hcy'] at z1 z2
  rw [hcx'] at f1 f2
  simp only at f1 f2
  have hzk : z.2.key = k := by
    rcases z4 with h | ⟨h, -⟩
    · exact h
    · rw [hput] at h; exact absurd h (by decide)
  have m1 : z.2 ∈ (valOf wy).cmds := by
    rw [z2, ← List.getElem_eq_getD (h := z1) default]; exact List.getElem_mem _
  have m2 : c ∈ (valOf wx).cmds := by
    rw [f2, ← List.getElem_eq_getD (h := f1) default]; exact List.getElem_mem _
  rcases hk with hk | ⟨hsc, hk⟩
  · exact ⟨z.2, m1, c, m2, Or.inl ⟨hzk.trans hk.symm, Or.inl hput, z3, f3⟩⟩
  · exact ⟨z.2, m1, c, m2, Or.inr (Or.inr ⟨hput, hsc, hzk ▸ hk⟩)⟩

omit hidef in
/-- The slot is in the global sequence once some replica executed it: its instance is logged
there, or is the head there with the slot below the index. -/
theorem e_at_gexec {r : Nat} (hr : r < nR)
    (hx : x ∈ S.execLog r ∨ ((S.execCur r).head? = some x ∧ idx < S.execIdx r)) :
    ((x, idx), c) ∈ S.gexec c.key := by
  have hxr : x ∈ S.eseq r := by
    rcases hx with h | ⟨h, -⟩
    · exact List.mem_append_left _ h
    · refine List.mem_append_right _ ?_
      cases hc' : S.execCur r with
      | nil => rw [hc'] at h; cases h
      | cons y rest => rw [hc'] at h; simp only [List.head?_cons, Option.some.injEq] at h; simp [h]
  have hm : ((x, idx), c) ∈ S.lexec r c.key :=
    (mem_lexec S r _ _).mpr ⟨slotAt_move h0 hX hi hr (x_eseq hi hcur) hxr
      (e_slotAt hi hw hcdef hidx hc c.key (Or.inl rfl)), hx⟩
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hm
  obtain ⟨gpre, gpost, hg, -⟩ := hX.inGlobal r hr _ pre _ post hsp
  rw [hg]; simp

/-- **First execution.** For every key the slot's command touches, the replica's executed writes
of the key are the global ones (stage 2: per touched key; the stage-1 proof, for `c.key`, is
below). -/
theorem exec_first (hnew : ((x, idx), c) ∉ S.gexec c.key) (k : w64) (hk : CSys.touches c k) :
    CSys.writes (S.gexec k) = CSys.writes (S.lexec i k) := by
  have hxi := x_eseq hi hcur
  refine (prefix_eq_of_mem (hX.wPrefix i hi k) (List.prefix_refl _)
    ((gexec_nodup hX k).filter _) (fun z => ⟨fun hz => ?_, fun hz => ?_⟩)).symm
  · exact (hX.wPrefix i hi k).subset hz
  · obtain ⟨hzg, hput⟩ := mem_writes.mp hz
    refine mem_writes.mpr ⟨?_, hput⟩
    obtain ⟨r, hr, hzr⟩ := hX.gloc _ z hzg
    obtain ⟨hzs, hzw⟩ := (mem_lexec S r _ z).mp hzr
    have hyr := lexec_eseq h0 hX hzr
    have hnot : ¬ (x ∈ S.execLog r ∨ ((S.execCur r).head? = some x ∧ idx < S.execIdx r)) :=
      fun h => hnew (e_at_gexec h0 hX hi hcur hw hcdef hidx hc hr h)
    by_cases hyx : z.1.1 = x
    · -- a slot of the same instance
      rw [hyx] at hzs hzw hyr
      rcases hzw with h | ⟨h1, h2⟩
      · exact absurd (Or.inl h) hnot
      · have hlt : z.1.2 < idx := by
          by_cases hh : idx < S.execIdx r
          · exact absurd (Or.inr ⟨h1, hh⟩) hnot
          · omega
        refine (mem_lexec S i _ z).mpr ⟨?_, Or.inr ⟨by rw [hcur, hyx]; rfl, by rw [hidef]; exact hlt⟩⟩
        rw [hyx]; exact slotAt_move h0 hX hr hi hyr hxi hzs
    · -- another instance: it comes first at `i`
      have hint := slot_interfere h0 hX hi hcur hw hcdef hidx hc k hk r hr z hyr hzs hput
      have hrb : x ∉ S.eseq r ∨ before (S.eseq r) z.1.1 x := by
        by_cases hxr : x ∈ S.eseq r
        · rcases before_or hyx hyr hxr with h | h
          · exact Or.inr h
          · exact absurd (Or.inl (before_head h0 hX hr (hzw.imp id (fun h => h.1)) h)) hnot
        · exact Or.inl hxr
      have hb := transfer h0 hX hr hi hyx hint hyr hrb hxi
      have hlog := before_head h0 hX hi (Or.inr (by rw [hcur]; rfl)) hb
      exact (mem_lexec S i _ z).mpr ⟨slotAt_move h0 hX hr hi hyr
        (List.mem_append_left _ hlog) hzs, Or.inl hlog⟩

/-- **Later execution.** For every key the command touches, the slot is in its global sequence
and the writes before it there are the replica's executed writes of the key; its op fired with
the output against the sequences before it (stage 2). -/
theorem exec_again (hold : ((x, idx), c) ∈ S.gexec c.key) :
    (∀ k, CSys.touches c k → ∃ pre post, S.gexec k = pre ++ ((x, idx), c) :: post ∧
      CSys.writes pre = CSys.writes (S.lexec i k)) ∧
      ∀ p, S.slotOp (x, idx) = some p →
        S.fired p.cid = some (CSys.outOf (fun k => CSys.before (S.gexec k) ((x, idx), c)) c) := by
  refine ⟨fun k hk => ?_, fun p hp =>
    (hX.firedOk p.cid _).mpr ⟨((x, idx), c), p, hold, hp, rfl, rfl⟩⟩
  have hint0 := slot_interfere h0 hX hi hcur hw hcdef hidx hc k hk
  have hxi := x_eseq hi hcur
  have holdk : ((x, idx), c) ∈ S.gexec k := (hX.gEntry _ _ hold).2.2.1 k hk
  obtain ⟨r, hr, her⟩ := hX.gloc _ _ holdk
  obtain ⟨pr, po, hsp⟩ := List.append_of_mem her
  obtain ⟨gpre, gpost, hg, hwr⟩ := hX.inGlobal r hr _ pr _ po hsp
  have hxr := lexec_eseq h0 hX her
  obtain ⟨-, hew⟩ := (mem_lexec S r _ _).mp her
  have hnr := lexec_nodup h0 hX hr k
  have hni := eseq_nodup h0 hX hi
  have hnr' := eseq_nodup h0 hX hr
  refine ⟨gpre, gpost, hg, ?_⟩
  rw [← hwr]
  have hpre1 : CSys.writes pr <+: CSys.writes (S.gexec k) := by
    rw [hwr, hg]; simp [CSys.writes, List.filter_append]
  refine prefix_eq_of_mem hpre1 (hX.wPrefix i hi k) ((gexec_nodup hX k).filter _)
    (fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
  · obtain ⟨hzp, hput⟩ := mem_writes.mp hz
    refine mem_writes.mpr ⟨?_, hput⟩
    have hzr : z ∈ S.lexec r k := by rw [hsp]; exact List.mem_append_left _ hzp
    have hbef : before (S.lexec r k) z ((x, idx), c) := by
      rw [hsp]; exact before_append hzp (by simp)
    obtain ⟨hzs, -⟩ := (mem_lexec S r _ z).mp hzr
    have hyr := lexec_eseq h0 hX hzr
    rcases before_lexec h0 hX hbef with ⟨h1, h2⟩ | h1
    · simp only at h1 h2
      refine (mem_lexec S i _ z).mpr ⟨?_, Or.inr ⟨by rw [hcur, h1]; rfl, by rw [hidef]; exact h2⟩⟩
      rw [h1] at hzs hyr ⊢; exact slotAt_move h0 hX hr hi hyr hxi hzs
    · simp only at h1
      have hyx : z.1.1 ≠ x := by intro e; rw [e] at h1; exact before_irrefl hnr' h1
      have hb := transfer h0 hX hr hi hyx (hint0 r hr z hyr hzs hput) hyr (Or.inr h1) hxi
      have hlog := before_head h0 hX hi (Or.inr (by rw [hcur]; rfl)) hb
      exact (mem_lexec S i _ z).mpr ⟨slotAt_move h0 hX hr hi hyr
        (List.mem_append_left _ hlog) hzs, Or.inl hlog⟩
  · obtain ⟨hzi, hput⟩ := mem_writes.mp hz
    refine mem_writes.mpr ⟨?_, hput⟩
    obtain ⟨hzs, hzw⟩ := (mem_lexec S i _ z).mp hzi
    have hyi := lexec_eseq h0 hX hzi
    -- `z` is executed at `r` before the slot
    suffices hsuf : z ∈ S.lexec r k ∧ before (S.lexec r k) z ((x, idx), c) from
      before_pre hnr hsp hsuf.2
    by_cases hyx : z.1.1 = x
    · have hlt : z.1.2 < idx := by
        rcases hzw with h | ⟨-, h⟩
        · exfalso
          rw [hyx] at h
          exact before_irrefl hni (before_append h (by simp [hcur]))
        · rw [← hidef]; exact h
      have hzr : z ∈ S.lexec r k := by
        refine (mem_lexec S r _ z).mpr ⟨?_, ?_⟩
        · rw [hyx] at hzs hyi ⊢; exact slotAt_move h0 hX hi hr hyi hxr hzs
        · rw [hyx]
          rcases hew with h | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, by simp only at h2; omega⟩
      refine ⟨hzr, ?_⟩
      have hne : z ≠ ((x, idx), c) := by
        intro e; rw [e] at hlt; simp at hlt
      rcases before_or hne hzr her with h | h
      · exact h
      · exfalso
        rcases before_lexec h0 hX h with ⟨-, h2⟩ | h2
        · simp only at h2; omega
        · simp only at h2; rw [hyx] at h2; exact before_irrefl hnr' h2
    · have hlogi : z.1.1 ∈ S.execLog i := by
        rcases hzw with h | ⟨h, -⟩
        · exact h
        · rw [hcur] at h; simp only [List.head?_cons, Option.some.injEq] at h; exact absurd h.symm hyx
      have hbi : before (S.eseq i) z.1.1 x := before_append hlogi (by simp [hcur])
      have hb := transfer h0 hX hi hr hyx (hint0 i hi z hyi hzs hput) hyi (Or.inr hbi) hxr
      have hlog := before_head h0 hX hr (hew.imp id (fun h => h.1)) hb
      have hzr : z ∈ S.lexec r k :=
        (mem_lexec S r _ z).mpr ⟨slotAt_move h0 hX hi hr hyi
          (List.mem_append_left _ hlog) hzs, Or.inl hlog⟩
      refine ⟨hzr, ?_⟩
      have hne : z ≠ ((x, idx), c) := by intro e; rw [e] at hyx; exact hyx rfl
      rcases before_or hne hzr her with h | h
      · exact h
      · exfalso
        rcases before_lexec h0 hX h with ⟨h1, -⟩ | h2
        · exact hyx h1.symm
        · exact before_asymm hnr' hb h2

end

/-! ## `before` and `lastPut` (the laws `before_eq`, `lastPut_eq_of_writes`) -/

theorem takeWhile_split {α : Type} [DecidableEq α] (pre post : List α) (e : α) (hn : e ∉ pre) :
    (pre ++ e :: post).takeWhile (· ≠ e) = pre := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
    have ha : a ≠ e := fun h => hn (h ▸ List.mem_cons_self ..)
    have hn' : e ∉ pre := fun h => hn (List.mem_cons_of_mem _ h)
    have := ih hn'
    simp only [ne_eq, decide_not] at this
    simp [ha, this]

theorem before_split {S : CSys} (hX : InvExec S) (k : w64) (pre post : List (Slot × WCmd))
    (e : Slot × WCmd) (h : S.gexec k = pre ++ e :: post) : CSys.before (S.gexec k) e = pre := by
  have hn := gexec_nodup hX k
  rw [h] at hn ⊢
  exact takeWhile_split pre post e (fun hm => (List.nodup_append.mp hn).2.2 e hm e (by simp) rfl)

theorem lastPut_foldl_filter (l : List (Slot × WCmd)) (v : Option (List w8)) :
    l.foldl (fun v e => if e.2.op = opPUT then some e.2.val else v) v =
      (CSys.writes l).foldl (fun v e => if e.2.op = opPUT then some e.2.val else v) v := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a.2.op = opPUT
    · simp [CSys.writes, ha, ih] at ih ⊢
    · simp [CSys.writes, ha] at ih ⊢
      exact ih _

theorem lastPut_writes (l : List (Slot × WCmd)) : CSys.lastPut l = CSys.lastPut (CSys.writes l) := by
  unfold CSys.lastPut
  rw [lastPut_foldl_filter l none]


end ExecOrd

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
