/-
**Transfers between accounts, over a committed STM attempt** (pure; #102 item 13). Lean-first (no Rocq counterpart).

Accounts are the keys `ks`: each holds a balance (a natural number, encoded by `dec`; an absent key holds `init`).
`AcctOk`: only accounts are present, and the balances add up to what they were at the start. A transfer
(`AcctTransfer`: read two accounts, take `x ≤` the first's balance, write both) committed at any level but
`ReadCommitted` keeps it (`acctOk_transfer`), and adds the number of its puts to the sum of the keys' versions
(`acctPuts`), which counts the puts since no account is ever deleted. `AcctOk.audit` is what a read of all accounts sees.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvSTMAtomic
public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvSTMCommit

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI go_etcd_io.etcd.client.v3.concurrency

/-! ## Sums over a sorted state -/

theorem kvAt_of_mem {s : List EtcdKv} (hs : (s.map EtcdKv.key).Pairwise go.GoStringLt) {v : EtcdKv}
    (hv : v ∈ s) : kvAt s v.key = some v := by
  induction s with
  | nil => simp at hv
  | cons w ws ih =>
    rw [List.map_cons, List.pairwise_cons] at hs
    rw [kvAt_cons]
    rcases List.mem_cons.1 hv with rfl | hv
    · simp
    · have hlt := hs.1 v.key (List.mem_map_of_mem hv)
      have hne : w.key ≠ v.key := by
        intro h; rw [h] at hlt; exact go.goStringLt_irrefl _ hlt
      rw [ite_eq_right hne]
      exact ih hs.2 hv

theorem le_sum_of_mem : ∀ {l : List Nat} {n : Nat}, n ∈ l → n ≤ l.sum
  | [], _, h => by cases h
  | m :: l, n, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := le_sum_of_mem h; omega

/-- Two functions that differ at one key of a list without repetition. -/
theorem sum_map_update {ks : List GoString} (hnd : ks.Nodup) (f g : GoString → Nat) {k0 : GoString}
    (hk : k0 ∈ ks) (h : ∀ k, k ≠ k0 → f k = g k) :
    (ks.map f).sum + g k0 = (ks.map g).sum + f k0 := by
  induction ks with
  | nil => simp at hk
  | cons k ks ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hkk : k = k0
    · subst hkk
      have : ks.map f = ks.map g := List.map_congr_left fun x hx => h x fun hx' => hnd.1 (hx' ▸ hx)
      rw [this]; omega
    · have := ih hnd.2 ((List.mem_cons.1 hk).resolve_left (Ne.symm hkk))
      have := h k hkk
      omega

/-- **A sum over the key-values of a sorted state whose keys are among `ks` is a sum over `ks`.** -/
theorem sum_kvs_eq {ks : List GoString} (hnd : ks.Nodup) (g : EtcdKv → Nat) :
    ∀ {s : List EtcdKv}, (s.map EtcdKv.key).Pairwise go.GoStringLt → (∀ v ∈ s, v.key ∈ ks) →
      (s.map g).sum = (ks.map fun k => ((kvAt s k).map g).getD 0).sum
  | [], _, _ => by
    have : ks.map (fun k => ((kvAt [] k).map g).getD 0) = ks.map fun _ => 0 := rfl
    rw [this, List.map_const', List.sum_replicate_nat]; simp
  | w :: ws, hs, hk => by
    rw [List.map_cons, List.pairwise_cons] at hs
    have ih := sum_kvs_eq hnd g hs.2 fun v hv => hk v (List.mem_cons_of_mem _ hv)
    have hw : kvAt ws w.key = none := by
      cases h : kvAt ws w.key with
      | none => rfl
      | some v =>
        obtain ⟨h1, h2⟩ := kvAt_some h
        have := hs.1 v.key (List.mem_map_of_mem h1)
        rw [h2] at this
        exact absurd this (go.goStringLt_irrefl _)
    have hu := sum_map_update hnd (fun k => ((kvAt (w :: ws) k).map g).getD 0)
      (fun k => ((kvAt ws k).map g).getD 0) (hk w List.mem_cons_self) (by
        intro k hkw
        simp only [kvAt_cons, ite_eq_right (Ne.symm hkw)])
    simp only [kvAt_cons, hw, ↓reduceIte, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, Nat.add_zero] at hu
    simp only [List.map_cons, List.sum_cons, kvAt_cons]
    omega

/-! ## The accounts -/

/-- The key-value `v` of an account (`none`: absent) says that it holds `n`. -/
def AcctHolds (init : Nat) (dec : Nat → GoString) (v : Option EtcdKv) (n : Nat) : Prop :=
  match v with
  | none => n = init
  | some v => v.value = dec n

/-- **The accounts `ks` of the state `s`**: only they are present, each put at least once, and they hold balances that
add up to `init` each. -/
def AcctOk (ks : List GoString) (init : Nat) (dec : Nat → GoString) (s : List EtcdKv) : Prop :=
  (s.map EtcdKv.key).Pairwise go.GoStringLt ∧ (∀ v ∈ s, v.key ∈ ks ∧ 0 < sint.Z v.version) ∧
    ∃ b : GoString → Nat, (∀ k ∈ ks, AcctHolds init dec (kvAt s k) (b k)) ∧ (ks.map b).sum = init * ks.length

/-- **The puts of the accounts**: the sum of their keys' versions. -/
def acctPuts (s : List EtcdKv) : Nat := (s.map fun v => sint.nat v.version).sum

theorem AcctOk.nil (ks : List GoString) (init : Nat) (dec : Nat → GoString) : AcctOk ks init dec [] := by
  refine ⟨by simp, by simp, fun _ => init, fun k _ => rfl, ?_⟩
  rw [List.map_const', List.sum_replicate_nat, Nat.mul_comm]

theorem acctPuts_nil : acctPuts [] = 0 := rfl

/-- **What a read of all accounts sees**: the present ones' balances `ns`, in order, none above the total; with `init`
for each absent one they add up to the total. -/
theorem AcctOk.audit {ks : List GoString} (hnd : ks.Nodup) {init : Nat} {dec : Nat → GoString} {s : List EtcdKv}
    (h : AcctOk ks init dec s) :
    s.length ≤ ks.length ∧ ∃ ns : List Nat, ns.length = s.length ∧
      (∀ (i : Nat) (v : EtcdKv) (n : Nat), s[i]? = some v → ns[i]? = some n →
        v.value = dec n ∧ n ≤ init * ks.length) ∧
      ns.sum + init * (ks.length - s.length) = init * ks.length := by
  obtain ⟨hs, hk, b, hb, hsum⟩ := h
  have hk' : ∀ v ∈ s, v.key ∈ ks := fun v hv => (hk v hv).1
  have e1 := sum_kvs_eq hnd (fun v => b v.key) hs hk'
  have e2 := sum_kvs_eq hnd (fun _ => 1) hs hk'
  -- over `ks`: a balance is the present key's, or `init`
  have key : ∀ l : List GoString, (∀ k ∈ l, k ∈ ks) →
      (l.map b).sum + init * (l.map fun k => ((kvAt s k).map fun _ => 1).getD 0).sum =
        (l.map fun k => ((kvAt s k).map fun v => b v.key).getD 0).sum + init * l.length ∧
      (l.map fun k => ((kvAt s k).map fun _ => 1).getD 0).sum ≤ l.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons k l ih =>
      intro hl
      obtain ⟨ih1, ih2⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have hbk := hb k (hl k List.mem_cons_self)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      cases hkv : kvAt s k with
      | none =>
        rw [hkv] at hbk
        simp only [AcctHolds] at hbk
        simp only [Option.map_none, Option.getD_none, Nat.mul_zero]
        omega
      | some v =>
        have := (kvAt_some hkv).2
        simp only [Option.map_some, Option.getD_some, this, Nat.mul_one]
        omega
  obtain ⟨k1, k2⟩ := key ks fun _ h => h
  rw [← e1, ← e2, hsum] at k1
  rw [← e2] at k2
  have hl : (s.map fun _ => 1).sum = s.length := by
    rw [List.map_const', List.sum_replicate_nat]; simp
  rw [hl] at k1 k2
  have hm : init * (ks.length - s.length) + init * s.length = init * ks.length := by
    rw [← Nat.mul_add, Nat.sub_add_cancel k2]
  refine ⟨k2, s.map fun v => b v.key, by simp, ?_, by omega⟩
  intro i v n hv hn
  rw [List.getElem?_map, hv] at hn
  simp only [Option.map_some, Option.some.injEq] at hn
  subst hn
  have hv := List.mem_of_getElem? hv
  have h1 := hb v.key (hk' v hv)
  rw [kvAt_of_mem hs hv] at h1
  refine ⟨h1, ?_⟩
  rw [← hsum]
  exact le_sum_of_mem (List.mem_map_of_mem (hk' v hv))

/-! ## A transfer -/

/-- **The attempt `st` is a transfer from the account `f` to the account `t`** (perhaps the same): it read `f` as holding
`a` (`rd`: what the program takes a value to say, `[]` an absent key's), takes `x ≤ a` from it and gives it to `t`. When
`t = f`, the second read is of the attempt's own write, and `f` is written once, with `a`. -/
def AcctTransfer (dec : Nat → GoString) (rd : GoString → Nat → Prop) (f t : GoString) (st : STMSt) : Prop :=
  ∃ (ef : ReadM) (a x : Nat), st.reads !! f = some ef ∧ rd ef.value a ∧ x ≤ a ∧
    ((f = t ∧ ∀ k, st.writes !! k = if k = f then some (.put (dec a) (W64 0)) else none) ∨
     (f ≠ t ∧ ∃ (et : ReadM) (b : Nat), st.reads !! t = some et ∧ rd et.value b ∧
        ∀ k, st.writes !! k = if k = f then some (.put (dec (a - x)) (W64 0))
          else if k = t then some (.put (dec (b + x)) (W64 0)) else none))

/-- A write set's operations keep a state sorted. -/
theorem runOps_writeOps_sorted (R : w64) (s : List EtcdKv) (writes : GMap GoString WriteM) (ops : List TxnOp)
    (hs : (s.map EtcdKv.key).Pairwise go.GoStringLt) (h : WriteOpsOk writes ops) :
    ((runOps R s ops).1.map EtcdKv.key).Pairwise go.GoStringLt := by
  obtain ⟨ks, hks, rfl⟩ := h
  rw [writeOps_list]
  rw [List.pairwise_map] at hs ⊢
  exact (runOps_writes R _ s (writes_list_nodup writes ks hks) hs).1

/-- The version of an account's key, `0` if absent. -/
def acctVer (v : Option EtcdKv) : Nat := (v.map fun v => sint.nat v.version).getD 0

/-- A put adds one to the version (a positive one, or an absent key's `0`). -/
theorem acctVer_put (R : w64) (k : GoString) (old : Option EtcdKv) (v : GoString) (l : w64)
    (h0 : ∀ o, old = some o → 0 < sint.Z o.version) (h : acctVer old + 1 < 2 ^ 63) :
    ∃ nv, applyWriteKv R k old (some (.put v l)) = some nv ∧ nv.value = v ∧ 0 < sint.Z nv.version ∧
      acctVer (some nv) = acctVer old + 1 := by
  cases old with
  | none => exact ⟨_, rfl, rfl, (by decide : 0 < sint.Z (W64 1)), by simp only [acctVer, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none]; word⟩
  | some o =>
    have := h0 o rfl
    simp only [acctVer, Option.map_some, Option.getD_some] at h ⊢
    exact ⟨_, rfl, rfl, by word, by word⟩

/-- **A committed transfer keeps the accounts and counts its puts** (every level but `ReadCommitted`). `rd` reads the
encoding of a balance back, and an absent account's value (`[]`) as `init`. The versions must not wrap (`hroom`). -/
theorem acctOk_transfer {ks : List GoString} (hnd : ks.Nodup) {init : Nat} {dec : Nat → GoString}
    {rd : GoString → Nat → Prop} (hrd0 : ∀ n, rd [] n → n = init)
    (hrd : ∀ m n, m ≤ init * ks.length → rd (dec m) n → n = m)
    {f t : GoString} (hf : f ∈ ks) (ht : t ∈ ks) {st : STMSt} (hst : AcctTransfer dec rd f t st)
    {pfx : GoString} {lvl lo R : w64} {s s' : List EtcdKv} {ops : List TxnOp}
    (hc : STMCommitted pfx lvl lo st R s s' ops) (hl : lvl ≠ isoRC)
    (hs : AcctOk ks init dec s) (hroom : acctPuts s + 2 < 2 ^ 63) :
    AcctOk ks init dec s' ∧ acctPuts s' = acctPuts s + (if f = t then 1 else 2) := by
  have hw := stmCommitted_writes pfx lvl lo st R s s' ops hc
  obtain ⟨-, rfl, hops, -, -, -, hagree, -⟩ := hc
  have hagree := hagree hl
  obtain ⟨hsort, hkeys, b, hb, hsum⟩ := hs
  have hsort' := runOps_writeOps_sorted R s st.writes ops hsort hops
  generalize (runOps R s ops).1 = s' at hw hsort' ⊢
  have hP : acctPuts s = (ks.map fun k => acctVer (kvAt s k)).sum :=
    sum_kvs_eq hnd _ hsort fun v hv => (hkeys v hv).1
  have hle : ∀ k ∈ ks, acctVer (kvAt s k) ≤ acctPuts s := fun k hk => by
    rw [hP]
    exact le_sum_of_mem (List.mem_map_of_mem hk)
  have hble : ∀ k ∈ ks, b k ≤ init * ks.length := fun k hk => by
    rw [← hsum]
    exact le_sum_of_mem (List.mem_map_of_mem hk)
  have hpos : ∀ k o, kvAt s k = some o → 0 < sint.Z o.version := fun k o h => (hkeys o (kvAt_some h).1).2
  -- what the program read is what the state holds
  have hread : ∀ k ∈ ks, ∀ e n, st.reads !! k = some e → rd e.value n → n = b k := by
    intro k hk e n he hn
    have h1 := hagree k e he
    have h2 := hb k hk
    rw [h1] at h2
    unfold ReadM.value at hn
    cases hv : e.kv with
    | none => rw [hv] at h2 hn; exact (hrd0 n hn).trans h2.symm
    | some v =>
      rw [hv] at h2 hn
      simp only [AcctHolds] at h2
      simp only [h2] at hn
      exact hrd _ _ (hble k hk) hn
  have hput : ∀ k ∈ ks, ∀ v, st.writes !! k = some (.put v (W64 0)) →
      ∃ nv, kvAt s' k = some nv ∧ nv.value = v ∧ 0 < sint.Z nv.version ∧
        acctVer (kvAt s' k) = acctVer (kvAt s k) + 1 := by
    intro k hk v hv
    have := hle k hk
    obtain ⟨nv, h1, h2, h3, h4⟩ := acctVer_put R k (kvAt s k) v (W64 0) (hpos k) (by omega)
    have h5 : kvAt s' k = some nv := by rw [hw k, hv, h1]
    exact ⟨nv, h5, h2, h3, by rw [h5, h4]⟩
  have hkeep : ∀ k, st.writes !! k = none → kvAt s' k = kvAt s k := by
    intro k hk; rw [hw k, hk]; rfl
  obtain ⟨ef, a, x, hef, hrf, hx, hcase⟩ := hst
  have ha := hread f hf ef a hef hrf
  subst ha
  -- the keys, their versions and `acctPuts` after it, from the written keys
  have hfin : (∀ k v, st.writes !! k = some v → k ∈ ks ∧ ∃ u, v = .put u (W64 0)) →
      (∀ v ∈ s', v.key ∈ ks ∧ 0 < sint.Z v.version) ∧
        acctPuts s' = (ks.map fun k => acctVer (kvAt s' k)).sum := by
    intro hwr
    have h1 : ∀ v ∈ s', v.key ∈ ks ∧ 0 < sint.Z v.version := by
      intro v hv
      have hv' := kvAt_of_mem hsort' hv
      cases hwk : st.writes !! v.key with
      | none =>
        rw [hkeep _ hwk] at hv'
        exact hkeys v (kvAt_some hv').1
      | some w =>
        obtain ⟨hk, u, rfl⟩ := hwr _ _ hwk
        obtain ⟨nv, h1, -, h3, -⟩ := hput _ hk u hwk
        rw [hv'] at h1
        cases h1
        exact ⟨hk, h3⟩
    exact ⟨h1, sum_kvs_eq hnd _ hsort' fun v hv => (h1 v hv).1⟩
  rcases hcase with ⟨rfl, hwr⟩ | ⟨hne, et, bt, het, hrt, hwr⟩
  · -- the same account: its balance rewritten
    have hwf : st.writes !! f = some (.put (dec (b f)) (W64 0)) := by rw [hwr f, ite_eq_left rfl]
    have hwo : ∀ k, k ≠ f → st.writes !! k = none := fun k hk => by rw [hwr k, ite_eq_right hk]
    obtain ⟨hk', hP'⟩ := hfin fun k v hv => by
      by_cases hkf : k = f
      · subst hkf; rw [hwf] at hv; cases hv; exact ⟨hf, _, rfl⟩
      · rw [hwo k hkf] at hv; cases hv
    obtain ⟨nv, h1, h2, -, h4⟩ := hput f hf _ hwf
    refine ⟨⟨hsort', hk', b, fun k hk => ?_, hsum⟩, ?_⟩
    · by_cases hkf : k = f
      · subst hkf; rw [h1]; exact h2
      · rw [hkeep k (hwo k hkf)]; exact hb k hk
    · have := sum_map_update hnd (fun k => acctVer (kvAt s' k)) (fun k => acctVer (kvAt s k)) hf
        fun k hk => by simp only [hkeep k (hwo k hk)]
      simp only [↓reduceIte]
      omega
  · have hbt := hread t ht et bt het hrt
    subst hbt
    have hwf : st.writes !! f = some (.put (dec (b f - x)) (W64 0)) := by rw [hwr f, ite_eq_left rfl]
    have hwt : st.writes !! t = some (.put (dec (b t + x)) (W64 0)) := by
      rw [hwr t, ite_eq_right (Ne.symm hne), ite_eq_left rfl]
    have hwo : ∀ k, k ≠ f → k ≠ t → st.writes !! k = none := fun k hk hk' => by
      rw [hwr k, ite_eq_right hk, ite_eq_right hk']
    obtain ⟨hk', hP'⟩ := hfin fun k v hv => by
      by_cases hkf : k = f
      · subst hkf; rw [hwf] at hv; cases hv; exact ⟨hf, _, rfl⟩
      by_cases hkt : k = t
      · subst hkt; rw [hwt] at hv; cases hv; exact ⟨ht, _, rfl⟩
      · rw [hwo k hkf hkt] at hv; cases hv
    obtain ⟨nf, f1, f2, -, f4⟩ := hput f hf _ hwf
    obtain ⟨nt, t1, t2, -, t4⟩ := hput t ht _ hwt
    -- one key at a time
    let b1 : GoString → Nat := fun k => if k = f then b f - x else b k
    let b2 : GoString → Nat := fun k => if k = t then b t + x else b1 k
    have hb1 := sum_map_update hnd b1 b hf fun k hk => ite_eq_right hk
    have hb2 := sum_map_update hnd b2 b1 ht fun k hk => ite_eq_right hk
    have e1 : b1 f = b f - x := ite_eq_left rfl
    have e2 : b1 t = b t := ite_eq_right (Ne.symm hne)
    have e3 : b2 t = b t + x := ite_eq_left rfl
    refine ⟨⟨hsort', hk', b2, fun k hk => ?_, by omega⟩, ?_⟩
    · by_cases hkt : k = t
      · subst hkt; rw [t1, e3]; exact t2
      by_cases hkf : k = f
      · subst hkf
        rw [f1, show b2 k = b1 k from ite_eq_right hne, e1]; exact f2
      · rw [hkeep k (hwo k hkf hkt), show b2 k = b1 k from ite_eq_right hkt, show b1 k = b k from ite_eq_right hkf]
        exact hb k hk
    · let v1 : GoString → Nat := fun k => if k = f then acctVer (kvAt s f) + 1 else acctVer (kvAt s k)
      have hv1 := sum_map_update hnd v1 (fun k => acctVer (kvAt s k)) hf fun k hk => ite_eq_right hk
      have hv2 := sum_map_update hnd (fun k => acctVer (kvAt s' k)) v1 ht fun k hk => by
        by_cases hkf : k = f
        · subst hkf; simp only [f4, v1, ↓reduceIte]
        · simp only [hkeep k (hwo k hkf hk), v1, ite_eq_right hkf]
      have g1 : v1 f = acctVer (kvAt s f) + 1 := ite_eq_left rfl
      have g2 : v1 t = acctVer (kvAt s t) := ite_eq_right (Ne.symm hne)
      simp only [ite_eq_right hne]
      omega

end concurrency
end EtcdGrove
end Perennial
