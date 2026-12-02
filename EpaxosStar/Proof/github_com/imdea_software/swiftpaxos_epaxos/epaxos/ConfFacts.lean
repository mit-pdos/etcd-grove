/-
The conflicts map as the registrations (plan §12.13's reading, `Interface/EpaxosRep.lean`'s
`ownConflictRow`/`confOk`, `repMsk`, `lastScan`/`lastPut`): pure facts about `lastOf`, `keyCand`,
`maxSeqKey` over the commands `WCmd`, for `updateConflicts` (one registration appended: what the
Go writes keeps the reading) and `updateAttributes` (what the Go reads is the model's).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Interface.EpaxosRep

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open model

/-- One registration appended. -/
def addReg (σ : RS) (r : Reg WCmd) : RS := { σ with regs := σ.regs ++ [r] }

/-- The registrations of key `k` (the map entry's `last`). -/
def kp (k : w64) : WCmd → Bool := fun c => c.key == k
/-- The non-GET registrations of key `k` (the entry's `lastWrite`). -/
def kwp (k : w64) : WCmd → Bool := fun c => c.key == k && !(c.op == opGET)
/-- Some registration of row `q` has key `k` (the entry is present). -/
def keyHas (σ : RS) (q : Nat) (k : w64) : Bool :=
  σ.regs.any (fun r => decide (r.x.q = q) && r.c.key == k)

theorem updateConflicts_take_succ (σ : RS) (cmds : List WCmd) (x : InstId) (s : Int) (j : Nat)
    (c : WCmd) (hc : cmds[j]? = some c) :
    updateConflicts σ (cmds.take (j + 1)) x s = addReg (updateConflicts σ (cmds.take j) x s) ⟨x, c, s⟩ := by
  unfold updateConflicts addReg
  rw [List.take_succ, hc]
  simp [List.map_append, List.append_assoc]

/-! ## `lastOf` -/

theorem foldl_last_ge (q : Nat) (p : WCmd → Bool) (l : List (Reg WCmd)) (m : Int) (hm : -1 ≤ m) :
    -1 ≤ l.foldl (fun m r => if r.x.q = q ∧ p r.c = true then max m (r.x.i : Int) else m) m := by
  induction l generalizing m with
  | nil => exact hm
  | cons a l ih =>
    simp only [List.foldl_cons]
    apply ih
    split <;> omega

theorem lastOf_ge (σ : RS) (q : Nat) (p : WCmd → Bool) : -1 ≤ lastOf σ q p :=
  foldl_last_ge q p _ _ (le_refl _)

theorem foldl_last_none (q : Nat) (p : WCmd → Bool) (l : List (Reg WCmd)) (m : Int)
    (h : ∀ r ∈ l, ¬(r.x.q = q ∧ p r.c = true)) :
    l.foldl (fun m r => if r.x.q = q ∧ p r.c = true then max m (r.x.i : Int) else m) m = m := by
  induction l generalizing m with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [if_neg (h a List.mem_cons_self)]
    exact ih m (fun r hr => h r (List.mem_cons_of_mem _ hr))

theorem foldl_last_mem (q : Nat) (p : WCmd → Bool) (l : List (Reg WCmd)) (m : Int) :
    l.foldl (fun m r => if r.x.q = q ∧ p r.c = true then max m (r.x.i : Int) else m) m = m ∨
    ∃ r ∈ l, r.x.q = q ∧ p r.c = true ∧
      l.foldl (fun m r => if r.x.q = q ∧ p r.c = true then max m (r.x.i : Int) else m) m = r.x.i := by
  induction l generalizing m with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rcases ih (if a.x.q = q ∧ p a.c = true then max m (a.x.i : Int) else m) with h | ⟨r, hr, h⟩
    · rw [h]
      by_cases ha : a.x.q = q ∧ p a.c = true
      · rw [if_pos ha]
        by_cases hm : m ≤ (a.x.i : Int)
        · exact Or.inr ⟨a, List.mem_cons_self, ha.1, ha.2, by omega⟩
        · exact Or.inl (by omega)
      · exact Or.inl (if_neg ha)
    · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, h⟩

/-- `lastOf` is `-1` or a registration's instance. -/
theorem lastOf_mem (σ : RS) (q : Nat) (p : WCmd → Bool) :
    lastOf σ q p = -1 ∨ ∃ r ∈ σ.regs, r.x.q = q ∧ p r.c = true ∧ lastOf σ q p = r.x.i :=
  foldl_last_mem q p _ _

theorem lastOf_addReg (σ : RS) (r : Reg WCmd) (q : Nat) (p : WCmd → Bool) :
    lastOf (addReg σ r) q p =
      if r.x.q = q ∧ p r.c = true then max (lastOf σ q p) (r.x.i : Int) else lastOf σ q p := by
  unfold lastOf addReg
  rw [List.foldl_append]
  rfl

theorem lastOf_append_other (σ : RS) (l : List (Reg WCmd)) (q : Nat) (p : WCmd → Bool)
    (h : ∀ r ∈ l, r.x.q ≠ q) : lastOf { σ with regs := σ.regs ++ l } q p = lastOf σ q p := by
  unfold lastOf
  rw [List.foldl_append]
  exact foldl_last_none q p l _ (fun r hr hh => h r hr hh.1)

/-! ## `keyCand` -/

theorem keyCand_eq (σ : RS) (q : Nat) (c : WCmd) :
    keyCand σ q c = if keyHas σ q c.key then
      some (if EpCmd.isGet c = true then lastOf σ q (kwp c.key) else lastOf σ q (kp c.key))
    else none := by
  unfold keyCand keyHas
  have h1 : (fun r : Reg WCmd => decide (r.x.q = q ∧ EpCmd.sameKey r.c c = true)) =
      (fun r => decide (r.x.q = q) && r.c.key == c.key) := by
    funext r; simp only [EpCmd.sameKey]
    cases (r.c.key == c.key) <;> by_cases hq : r.x.q = q <;> simp [hq]
  have h2 : (fun c' : WCmd => decide (EpCmd.sameKey c' c = true ∧ (!EpCmd.isGet c') = true)) =
      kwp c.key := by
    funext c'; simp only [EpCmd.sameKey, EpCmd.isGet, kwp]
    cases (c'.key == c.key) <;> cases (c'.op == opGET) <;> rfl
  have h3 : (fun c' : WCmd => EpCmd.sameKey c' c) = kp c.key := by
    funext c'; rfl
  simp only [h1, h2, h3]

theorem keyCand_isSome (σ : RS) (q : Nat) (c : WCmd) :
    (keyCand σ q c).isSome = keyHas σ q c.key := by
  rw [keyCand_eq]; split <;> simp_all

theorem keyHas_addReg (σ : RS) (r : Reg WCmd) (q : Nat) (k : w64) :
    keyHas (addReg σ r) q k = (keyHas σ q k || (decide (r.x.q = q) && r.c.key == k)) := by
  unfold keyHas addReg
  simp [List.any_append]

theorem keyHas_append_other (σ : RS) (l : List (Reg WCmd)) (q : Nat) (k : w64)
    (h : ∀ r ∈ l, r.x.q ≠ q) : keyHas { σ with regs := σ.regs ++ l } q k = keyHas σ q k := by
  unfold keyHas
  rw [List.any_append]
  have : l.any (fun r => decide (r.x.q = q) && r.c.key == k) = false := by
    rw [List.any_eq_false]; intro r hr; simp [h r hr]
  rw [this, Bool.or_false]

/-- Registrations of other rows leave a row's candidates. -/
theorem keyCand_append_other (σ : RS) (l : List (Reg WCmd)) (q : Nat) (c : WCmd)
    (h : ∀ r ∈ l, r.x.q ≠ q) : keyCand { σ with regs := σ.regs ++ l } q c = keyCand σ q c := by
  rw [keyCand_eq, keyCand_eq, keyHas_append_other _ _ _ _ h, lastOf_append_other _ _ _ _ h,
    lastOf_append_other _ _ _ _ h]

theorem updateConflicts_other_row (σ : RS) (cmds : List WCmd) (x : InstId) (s : Int) (q : Nat)
    (hq : x.q ≠ q) (c : WCmd) : keyCand (updateConflicts σ cmds x s) q c = keyCand σ q c := by
  unfold updateConflicts
  exact keyCand_append_other σ _ q c (fun r hr => by
    obtain ⟨c', -, rfl⟩ := List.mem_map.mp hr; exact hq)

/-- A registration of another key leaves a key's candidates. -/
theorem keyCand_addReg_other (σ : RS) (r : Reg WCmd) (q : Nat) (c : WCmd)
    (h : r.x.q ≠ q ∨ r.c.key ≠ c.key) : keyCand (addReg σ r) q c = keyCand σ q c := by
  have hn : ¬(r.x.q = q ∧ r.c.key = c.key) := fun hh => by rcases h with h | h <;> simp_all
  rw [keyCand_eq, keyCand_eq, keyHas_addReg, lastOf_addReg, lastOf_addReg]
  have e1 : (decide (r.x.q = q) && r.c.key == c.key) = false := by
    by_cases h1 : r.x.q = q
    · have : r.c.key ≠ c.key := fun e => hn ⟨h1, e⟩
      simp [h1, this]
    · simp [h1]
  have e2 : ¬(r.x.q = q ∧ kwp c.key r.c = true) := fun hh => hn ⟨hh.1, by
    have := hh.2; simp only [kwp, Bool.and_eq_true, beq_iff_eq] at this; exact this.1⟩
  have e3 : ¬(r.x.q = q ∧ kp c.key r.c = true) := fun hh => hn ⟨hh.1, by
    have := hh.2; simp only [kp, beq_iff_eq] at this; exact this⟩
  rw [e1, Bool.or_false, if_neg e2, if_neg e3]

/-! ## `confOk` -/

/-- The entry of a present key, as the two `lastOf`s. -/
theorem confOk_last (σ : RS) (q : Nat) (k : w64) (a b : w32) (h : confOk σ q k a b) :
    keyHas σ q k = true ∧ lastOf σ q (kp k) = sint.Z a ∧ lastOf σ q (kwp k) = sint.Z b := by
  have hp := h ⟨opPUT, k, []⟩ rfl
  have hg := h ⟨opGET, k, []⟩ rfl
  rw [keyCand_eq] at hp hg
  simp only at hp hg
  by_cases hk : keyHas σ q k = true
  · rw [if_pos hk] at hp hg
    have e1 : EpCmd.isGet (⟨opPUT, k, []⟩ : WCmd) = false := by
      simp only [EpCmd.isGet]; decide
    have e2 : EpCmd.isGet (⟨opGET, k, []⟩ : WCmd) = true := by
      simp only [EpCmd.isGet]; decide
    rw [e1] at hp; rw [e2] at hg
    simp only [Bool.false_eq_true, ite_false, ite_true, Option.some.injEq] at hp hg
    exact ⟨hk, hp, hg⟩
  · rw [if_neg hk] at hp; cases hp

theorem confOk_of_last (σ : RS) (q : Nat) (k : w64) (a b : w32) (hk : keyHas σ q k = true)
    (ha : lastOf σ q (kp k) = sint.Z a) (hb : lastOf σ q (kwp k) = sint.Z b) : confOk σ q k a b := by
  intro c hc
  subst hc
  rw [keyCand_eq, if_pos hk]
  by_cases hg : EpCmd.isGet c = true
  · simp only [hg, ite_true, hb]
  · simp only [hg, Bool.false_eq_true, ite_false, ha]

/-- A key's entry after `updateConflicts` registers command `c` (key `k`) of instance `x` (row
`q`, `sint.Z n = x.i`) over a present entry `(a, b)`: the Go's `last`/`lastWrite` updates. -/
theorem confOk_present (σ : RS) (x : InstId) (c : WCmd) (s : Int) (n a b : w32)
    (hn : sint.Z n = (x.i : Int)) (h : confOk σ x.q c.key a b) :
    confOk (addReg σ ⟨x, c, s⟩) x.q c.key (if a.slt n then n else a)
      (if b.slt n ∧ c.op ≠ opGET then n else b) := by
  obtain ⟨hk, ha, hb⟩ := confOk_last _ _ _ _ _ h
  apply confOk_of_last
  · rw [keyHas_addReg, hk, Bool.true_or]
  · rw [lastOf_addReg, if_pos ⟨rfl, by simp [kp]⟩, ha, ← hn]
    by_cases hs : a.slt n = true
    · have := (BitVec.slt_iff_toInt_lt).mp hs
      rw [if_pos hs]; simp only [sint.Z] at *; omega
    · have : ¬ a.toInt < n.toInt := fun e => hs ((BitVec.slt_iff_toInt_lt).mpr e)
      rw [if_neg hs]; simp only [sint.Z] at *; omega
  · rw [lastOf_addReg, hb]
    by_cases hg : c.op = opGET
    · have : ¬(x.q = x.q ∧ kwp c.key c = true) := by simp [kwp, hg]
      rw [if_neg this, if_neg (fun hh => hh.2 hg)]
    · have : x.q = x.q ∧ kwp c.key c = true := ⟨rfl, by simp [kwp, hg]⟩
      rw [if_pos this, ← hn]
      by_cases hs : b.slt n = true
      · have := (BitVec.slt_iff_toInt_lt).mp hs
        rw [if_pos ⟨hs, hg⟩]; simp only [sint.Z] at *; omega
      · have : ¬ b.toInt < n.toInt := fun e => hs ((BitVec.slt_iff_toInt_lt).mpr e)
        rw [if_neg (fun hh => hs hh.1)]; simp only [sint.Z] at *; omega

/-- A key's entry created by `updateConflicts` registering command `c` (key `k`, absent before) of
instance `x` (`sint.Z n = x.i ≥ 0`): `(n, n)` for a write, `(n, -1)` for a GET. -/
theorem confOk_absent (σ : RS) (x : InstId) (c : WCmd) (s : Int) (n : w32)
    (hn : sint.Z n = (x.i : Int)) (h : keyHas σ x.q c.key = false) :
    confOk (addReg σ ⟨x, c, s⟩) x.q c.key n (if c.op ≠ opGET then n else W32 (-1)) := by
  have hnone : ∀ p : WCmd → Bool, (∀ c', p c' = true → c'.key = c.key) → lastOf σ x.q p = -1 := by
    intro p hp
    unfold lastOf
    apply foldl_last_none
    intro r hr ⟨hq, hpr⟩
    have : keyHas σ x.q c.key = true := by
      unfold keyHas; rw [List.any_eq_true]
      exact ⟨r, hr, by simp [hq, hp _ hpr]⟩
    rw [h] at this; cases this
  apply confOk_of_last
  · rw [keyHas_addReg]; simp
  · rw [lastOf_addReg, if_pos ⟨rfl, by simp [kp]⟩,
      hnone _ (fun c' h' => by simpa [kp] using h'), hn]
    omega
  · rw [lastOf_addReg, hnone _ (fun c' h' => by
      simp only [kwp, Bool.and_eq_true, beq_iff_eq] at h'; exact h'.1)]
    by_cases hg : c.op = opGET
    · have : ¬(x.q = x.q ∧ kwp c.key c = true) := by simp [kwp, hg]
      rw [if_neg this, if_neg (fun hh => hh hg)]; rfl
    · have : x.q = x.q ∧ kwp c.key c = true := ⟨rfl, by simp [kwp, hg]⟩
      rw [if_pos this, if_pos hg, hn]; omega

/-! ## `maxSeqKey` -/

theorem maxSeqKey_addReg (σ : RS) (r : Reg WCmd) (c : WCmd) :
    maxSeqKey (addReg σ r) c = if r.c.key = c.key then some (match maxSeqKey σ c with
      | some s => max s r.seq | none => r.seq) else maxSeqKey σ c := by
  unfold maxSeqKey addReg
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, EpCmd.sameKey, beq_iff_eq]

/-- `maxSeqKey` reads the key only. -/
theorem maxSeqKey_key (σ : RS) (c c' : WCmd) (h : c.key = c'.key) : maxSeqKey σ c = maxSeqKey σ c' := by
  unfold maxSeqKey
  simp only [EpCmd.sameKey, h]

/-! ## The rows' last SCAN / PUT -/

theorem lastOf_take_succ (σ : RS) (cmds : List WCmd) (x : InstId) (s : Int) (j : Nat) (c : WCmd)
    (hc : cmds[j]? = some c) (q : Nat) (p : WCmd → Bool) :
    lastOf (updateConflicts σ (cmds.take (j + 1)) x s) q p =
      if x.q = q ∧ p c = true then max (lastOf (updateConflicts σ (cmds.take j) x s) q p) (x.i : Int)
      else lastOf (updateConflicts σ (cmds.take j) x s) q p := by
  rw [updateConflicts_take_succ _ _ _ _ _ _ hc, lastOf_addReg]

end Perennial.github_com.imdea_software.swiftpaxos_epaxos
