/-
Pure facts of the executor's command step over the code-level system (the part `EpaxosStar/`'s own;
`Epaxos/`'s `ExecFacts.lean` ported to `CSys`, plan §12.12): what `Command.Execute` returns on the
replica's store when the store is the replay of the replica's executed sequences (`InvExec.storeOk`,
read off the fragments as `lastPut (lexecAt …)`): the reply the executor sends is the output
`ep_execCmd`'s `slotFired` names (`reply_ok`), and fits `Value.Marshal`'s 16-bit length
(`reply_lt`). (`Epaxos/`'s `exec_outcome` is `GhostExec.exec_out`.)

What the stored values rest on: every PUT the replica executed is a client op's (`gEntry`,
`ownerOps`), whose input meets the run's premise (`opsPre`, what `epInv` keeps of the ops through
their connections): its value is non-empty and below `2^15` bytes.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.ExecModel

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open github_com.imdea_software.swiftpaxos_epaxos.kvs model

/-- Every op's command is a client input's meeting the run's premise. -/
def opsPre (S : CSys) : Prop :=
  ∀ o ∈ S.ops, ∃ inp : KvI, inPre inp ∧ o.2.cmd = cmdOf inp

/-! ## `lastPut` -/

theorem lastPut_mem_foldl (s : List (Slot × WCmd)) (v0 : Option (List w8)) (val : List w8)
    (h : s.foldl (fun v e => if e.2.op = opPUT then some e.2.val else v) v0 = some val) :
    v0 = some val ∨ ∃ e ∈ s, e.2.op = opPUT ∧ e.2.val = val := by
  induction s generalizing v0 with
  | nil => exact Or.inl h
  | cons e s ih =>
    simp only [List.foldl_cons] at h
    rcases ih _ h with h' | ⟨e', he', h1, h2⟩
    · by_cases hp : e.2.op = opPUT
      · simp only [hp, ite_true] at h'
        exact Or.inr ⟨e, by simp, hp, Option.some.inj h'⟩
      · simp only [hp, ite_false] at h'; exact Or.inl h'
    · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩

theorem lastPut_mem {s : List (Slot × WCmd)} {val : List w8} (h : CSys.lastPut s = some val) :
    ∃ e ∈ s, e.2.op = opPUT ∧ e.2.val = val := by
  rcases lastPut_mem_foldl s none val h with h | h
  · cases h
  · exact h

theorem filterMap_congr' {α β : Type} {l : List α} {f g : α → Option β}
    (h : ∀ a ∈ l, f a = g a) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

/-! ## The executed PUTs are client ops' -/

/-- A slot's op is one of the ops. -/
theorem slotOp_ops {S : CSys} (hX : InvExec S) {s : Slot} {p : Proposal WCmd}
    (h : S.slotOp s = some p) : (s.1.q, p) ∈ S.ops := by
  unfold CSys.slotOp at h
  cases ho : S.owner s.1 with
  | none => rw [ho] at h; cases h
  | some ps =>
    rw [ho] at h
    exact hX.ownerOps s.1 ps ho p (List.mem_of_getElem? (by simpa using h))

/-- An entry of a global sequence is a client input's command. -/
theorem gexec_pre {S : CSys} (hX : InvExec S) (hops : opsPre S) {k : w64} {e : Slot × WCmd}
    (he : e ∈ S.gexec k) : ∃ inp : KvI, inPre inp ∧ e.2 = cmdOf inp := by
  obtain ⟨-, -, -, ⟨p, hp, hpc⟩, -⟩ := hX.gEntry k e he
  obtain ⟨inp, hpre, hinp⟩ := hops _ (slotOp_ops hX hp)
  exact ⟨inp, hpre, by rw [← hpc]; exact hinp⟩

/-- An entry of a replica's executed sequence is a client input's command. -/
theorem lexec_pre {S : CSys} (hX : InvExec S) (hops : opsPre S) {i : Nat} (hi : i < nR) {k : w64}
    {e : Slot × WCmd} (he : e ∈ S.lexec i k) : ∃ inp : KvI, inPre inp ∧ e.2 = cmdOf inp := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem he
  obtain ⟨gpre, gpost, hg, -⟩ := hX.inGlobal i hi k pre e post hsplit
  exact gexec_pre hX hops (k := k) (by rw [hg]; simp)

/-- The values the replica's executed PUTs store: non-empty, below `2^15` bytes. -/
theorem lexec_put_val {S : CSys} (hX : InvExec S) (hops : opsPre S) {i : Nat} (hi : i < nR)
    {k : w64} {e : Slot × WCmd} (he : e ∈ S.lexec i k) (hp : e.2.op = opPUT) :
    e.2.val ≠ [] ∧ e.2.val.length < 2 ^ 15 := by
  obtain ⟨inp, hpre, hc⟩ := lexec_pre hX hops hi he
  rw [hc] at hp ⊢
  cases inp with
  | get k' => simp [cmdOf, opGET, opPUT] at hp
  | put k' v => simp only [cmdOf]; exact ⟨hpre.2.1, hpre.2.2⟩
  | scan k' n => simp [cmdOf, opSCAN, opPUT] at hp

/-- The replay of the replica's executed sequence of a key: absent, or a non-empty value below
`2^15` bytes. -/
theorem lexec_lastPut {S : CSys} (hX : InvExec S) (hops : opsPre S) {i : Nat} (hi : i < nR)
    (k : w64) {v : List w8} (h : CSys.lastPut (S.lexec i k) = some v) :
    v ≠ [] ∧ v.length < 2 ^ 15 := by
  obtain ⟨e, he, hp, hv⟩ := lastPut_mem h
  rw [← hv]; exact lexec_put_val hX hops hi he hp

/-! ## The reply -/

/-- **The reply the executor computes is the slot's output**: `Execute` on a store that agrees,
on every key the command touches, with the replay of replica `i`'s executed sequences returns a
reply value `Op` reads as the output against those sequences (`ep_execCmd`'s `slotFired`). -/
theorem reply_ok {S : CSys} (hX : InvExec S) (hops : opsPre S) {i : Nat} (hi : i < nR)
    (st : w64 → Option (List w8)) (c : WCmd)
    (hst : ∀ k, CSys.touches c k → st k = CSys.lastPut (S.lexec i k)) :
    replyValOk (CSys.outOf (S.lexec i) c) (execOn st c).2 := by
  unfold CSys.outOf
  by_cases hg : c.op = opGET
  · simp only [hg, execOn, ↓reduceIte]
    rw [hst c.key (Or.inl rfl)]
    cases h : CSys.lastPut (S.lexec i c.key) with
    | none => rfl
    | some val => exact ⟨rfl, (lexec_lastPut hX hops hi c.key h).1⟩
  · by_cases hs : c.op = opSCAN
    · simp only [hs, execOn, ↓reduceIte]
      exact congrArg List.flatten (filterMap_congr' (fun k hk => hst k (Or.inr ⟨hs, hk⟩)))
    · simp only [hg, hs, ite_false]; trivial

/-- `reply_ok` read off the fragments: the executor's view `(σ, log, cur, idx)` is replica `i`'s. -/
theorem reply_okAt {S : CSys} (hX : InvExec S) (hops : opsPre S) {i : Nat} (hi : i < nR)
    {σ : RS} {log cur : List InstId} {idx : Nat} (hσ : S.core.rs i = σ) (hlog : S.execLog i = log)
    (hcur : S.execCur i = cur) (hidx : S.execIdx i = idx)
    (st : w64 → Option (List w8)) (c : WCmd)
    (hst : ∀ k, CSys.touches c k → st k = CSys.lastPut (lexecAt σ log cur idx k)) :
    replyValOk (CSys.outOf (lexecAt σ log cur idx) c) (execOn st c).2 := by
  have e : lexecAt σ log cur idx = S.lexec i := by
    rw [← hσ, ← hlog, ← hcur, ← hidx]; exact lexecAt_eq S i
  rw [e] at hst ⊢
  exact reply_ok hX hops hi st c hst

/-! ## The reply's length -/

/-- A client SCAN reads at most two keys (the premise: key and count below 2). -/
theorem rangeKeys_length_le (k n : w64) (hk : k.toNat < 2) (hn : n.toNat < 2) :
    (rangeKeys (cmdOf (.scan k n))).length ≤ 2 := by
  have htake : leToU64 ((u64Le n).take 8) = n := by
    rw [List.take_of_length_le (by simp [u64Le_length])]; exact u64Le_to_word n
  unfold rangeKeys
  simp only [cmdOf, htake]
  have hk' : k = 0 ∨ k = 1 := by bv_omega
  have hn' : n = 0 ∨ n = 1 := by bv_omega
  split
  · simp only [List.length_map, List.length_range]
    rcases hk' with e | e <;> rcases hn' with e' | e' <;> rw [e, e'] <;> decide
  · simp

theorem filterMap_flatten_len (st : w64 → Option (List w8)) (l : List w64)
    (hb : ∀ k v, st k = some v → v.length < 2 ^ 15) :
    ((l.filterMap st).flatten).length ≤ l.length * 32767 := by
  induction l with
  | nil => simp
  | cons k l ih =>
    rw [List.filterMap_cons]
    have e : (k :: l).length * 32767 = l.length * 32767 + 32767 := by
      simp only [List.length_cons]; rw [Nat.succ_mul]
    rw [e]
    rcases hk : st k with _ | v
    · exact Nat.le_trans ih (Nat.le_add_right _ _)
    · simp only [List.flatten_cons, List.length_append]
      have h1 : v.length ≤ 32767 := Nat.le_of_lt_succ (hb k v hk)
      rw [Nat.add_comm (l.length * 32767)]
      exact Nat.add_le_add h1 ih

/-- **The reply fits `Value.Marshal`'s 16-bit length**: a client command's `Execute` result on a
store of values below `2^15` bytes (a GET's value, or a SCAN's concatenation of at most two). -/
theorem execOn_reply_lt (st : w64 → Option (List w8)) (hb : ∀ k v, st k = some v → v.length < 2 ^ 15)
    (inp : KvI) (hpre : inPre inp) : (execOn st (cmdOf inp)).2.length < 2 ^ 16 := by
  cases inp with
  | put k v => simp [execOn, cmdOf]
  | get k =>
    have h1 : (opGET : w8) ≠ opPUT := by decide
    simp only [execOn, cmdOf, h1, ↓reduceIte]
    rcases hv : st k with _ | v
    · simp
    · simp only [Option.getD_some]; have := hb _ _ hv; omega
  | scan k n =>
    have hlen := rangeKeys_length_le k n hpre.1 hpre.2
    have hbd := filterMap_flatten_len st (rangeKeys (cmdOf (.scan k n))) hb
    have : (rangeKeys (cmdOf (.scan k n))).length * 32767 ≤ 2 * 32767 := Nat.mul_le_mul_right _ hlen
    have h1 : (opSCAN : w8) ≠ opPUT := by decide
    have h2 : (opSCAN : w8) ≠ opGET := by decide
    simp only [execOn, cmdOf, h1, h2, ↓reduceIte] at hbd this ⊢
    omega

/-- The replica's store as the replay of its executed sequences holds values below `2^15` bytes. -/
theorem replay_bound {S : CSys} (hX : InvExec S) (hops : opsPre S) {i : Nat} (hi : i < nR) :
    ∀ k v, CSys.lastPut (S.lexec i k) = some v → v.length < 2 ^ 15 :=
  fun k _ h => (lexec_lastPut hX hops hi k h).2

end Perennial.github_com.imdea_software.swiftpaxos_epaxos
