/-
**Transfers between accounts, over a committed STM attempt** (pure; #102 item 13). Lean-first (no Rocq counterpart).

Accounts are the keys `ks`: each holds a balance, which `rd` reads from its value (an absent key's value is `[]`, which
says `init`) and `enc` writes. `AcctOk`: only accounts are present, each with a balance, and the balances add up to
`init` for each account. A transfer (`AcctTransfer`: read two accounts, take a part of the first's balance, write both)
committed at any level but `ReadCommitted` keeps it (`acctOk_transfer`), and adds the number of its puts to the sum of
the keys' versions (`acctPuts`), which counts the puts since no account is ever deleted.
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

theorem sum_map_nonneg {ks : List GoString} {f : GoString → Int} (h : ∀ k ∈ ks, 0 ≤ f k) : 0 ≤ (ks.map f).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have := h k List.mem_cons_self
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons]; omega

/-- Two functions that differ at one key of a list without repetition. -/
theorem sum_map_update {ks : List GoString} (hnd : ks.Nodup) (f g : GoString → Int) {k0 : GoString}
    (hk : k0 ∈ ks) (h : ∀ k ∈ ks, k ≠ k0 → f k = g k) :
    (ks.map f).sum + g k0 = (ks.map g).sum + f k0 := by
  induction ks with
  | nil => simp at hk
  | cons k ks ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hkk : k = k0
    · subst hkk
      have : ks.map f = ks.map g :=
        List.map_congr_left fun x hx => h x (List.mem_cons_of_mem _ hx) fun hx' => hnd.1 (hx' ▸ hx)
      rw [this]; omega
    · have := ih hnd.2 ((List.mem_cons.1 hk).resolve_left (Ne.symm hkk))
        fun x hx => h x (List.mem_cons_of_mem _ hx)
      have := h k List.mem_cons_self hkk
      omega

/-- **A sum over the key-values of a sorted state whose keys are among `ks` is a sum over `ks`.** -/
theorem sum_kvs_eq {ks : List GoString} (hnd : ks.Nodup) (g : EtcdKv → Int) :
    ∀ {s : List EtcdKv}, (s.map EtcdKv.key).Pairwise go.GoStringLt → (∀ v ∈ s, v.key ∈ ks) →
      (s.map g).sum = (ks.map fun k => ((kvAt s k).map g).getD 0).sum
  | [], _, _ => by
    have h : ∀ l : List GoString, (l.map fun k => ((kvAt [] k).map g).getD 0).sum = 0 := fun l => by
      induction l with
      | nil => rfl
      | cons k l ih => rw [List.map_cons, List.sum_cons, ih]; rfl
    rw [h]; rfl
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
        intro k _ hkw
        simp only [kvAt_cons, ite_eq_right (Ne.symm hkw)])
    simp only [kvAt_cons, hw, ↓reduceIte, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, Int.add_zero] at hu
    simp only [List.map_cons, List.sum_cons, kvAt_cons]
    omega

/-! ## The accounts -/

/-- **The accounts `ks` of the state `s`**: only they are present, each with a balance, and the balances, with `init` for
each absent account, add up to `init` for each account. -/
def AcctOk (ks : List GoString) (init : Int) (rd : GoString → Option Int) (s : List EtcdKv) : Prop :=
  (s.map EtcdKv.key).Pairwise go.GoStringLt ∧ (∀ v ∈ s, v.key ∈ ks) ∧ (∀ v ∈ s, (rd v.value).isSome) ∧
    (s.map fun v => (rd v.value).getD 0).sum + init * ((ks.length : Int) - s.length) = init * ks.length

/-- **The puts of the accounts**: the sum of their keys' versions. -/
def acctPuts (s : List EtcdKv) : Nat := (s.map fun v => uint.nat v.version).sum

/-- The value of the key `k` (`[]` if absent), as a get answers it. -/
def valAt (s : List EtcdKv) (k : GoString) : GoString := ((kvAt s k).map EtcdKv.value).getD []

/-- The version of the key `k`, `0` if absent. -/
def verAt (s : List EtcdKv) (k : GoString) : Int := ((kvAt s k).map fun v => (uint.nat v.version : Int)).getD 0

theorem acctPuts_eq {ks : List GoString} (hnd : ks.Nodup) {s : List EtcdKv}
    (hs : (s.map EtcdKv.key).Pairwise go.GoStringLt) (hk : ∀ v ∈ s, v.key ∈ ks) :
    (acctPuts s : Int) = (ks.map (verAt s)).sum := by
  have h : ∀ l : List EtcdKv, (acctPuts l : Int) = (l.map fun v => (uint.nat v.version : Int)).sum := fun l => by
    induction l with
    | nil => rfl
    | cons v l ih =>
      simp only [acctPuts, List.map_cons, List.sum_cons] at ih ⊢
      omega
  rw [h, sum_kvs_eq hnd _ hs hk]; rfl

/-- The balances of all accounts, absent ones' too. -/
theorem acct_total {ks : List GoString} (hnd : ks.Nodup) {init : Int} {rd : GoString → Option Int}
    (h0 : rd [] = some init) {s : List EtcdKv} (hs : (s.map EtcdKv.key).Pairwise go.GoStringLt)
    (hk : ∀ v ∈ s, v.key ∈ ks) :
    (ks.map fun k => (rd (valAt s k)).getD 0).sum =
      (s.map fun v => (rd v.value).getD 0).sum + init * ((ks.length : Int) - s.length) := by
  have e := sum_kvs_eq hnd (fun v => (rd v.value).getD 0 - init) hs hk
  have h1 : ∀ l : List EtcdKv, (l.map fun v => (rd v.value).getD 0 - init).sum =
      (l.map fun v => (rd v.value).getD 0).sum - init * l.length := fun l => by
    induction l with
    | nil => simp
    | cons v l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Int.natCast_add, Int.mul_add]
      omega
  have h2 : ∀ l : List GoString, (l.map fun k => (rd (valAt s k)).getD 0).sum =
      (l.map fun k => ((kvAt s k).map fun v => (rd v.value).getD 0 - init).getD 0).sum + init * l.length := fun l => by
    induction l with
    | nil => simp
    | cons k l ih =>
      rw [List.map_cons, List.sum_cons, ih]
      simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add, Int.mul_add, valAt]
      cases kvAt s k with
      | none => simp only [Option.map_none, Option.getD_none, h0, Option.getD_some]; omega
      | some v => simp only [Option.map_some, Option.getD_some]; omega
  rw [h2, ← e, h1, Int.mul_sub]
  omega

/-! ## A transfer -/

/-- **The attempt `st` moves a part `x` of the balance of the account `f` to the account `t`** (perhaps the same: then it
writes back the balance it read). -/
def AcctTransfer (rd : GoString → Option Int) (enc : Int → GoString) (f t : GoString) (st : STMSt) : Prop :=
  ∃ (ef : ReadM) (a x : Int), st.reads !! f = some ef ∧ rd ef.value = some a ∧ 0 ≤ x ∧ x ≤ a ∧
    ((f = t ∧ ∀ k, st.writes !! k = if k = f then some (.put (enc a) (W64 0)) else none) ∨
     (f ≠ t ∧ ∃ (et : ReadM) (b : Int), st.reads !! t = some et ∧ rd et.value = some b ∧
        ∀ k, st.writes !! k = if k = f then some (.put (enc (a - x)) (W64 0))
          else if k = t then some (.put (enc (b + x)) (W64 0)) else none))

/-- A write set's operations keep a state sorted. -/
theorem runOps_writeOps_sorted (R : w64) (s : List EtcdKv) (writes : GMap GoString WriteM) (ops : List TxnOp)
    (hs : (s.map EtcdKv.key).Pairwise go.GoStringLt) (h : WriteOpsOk writes ops) :
    ((runOps R s ops).1.map EtcdKv.key).Pairwise go.GoStringLt := by
  obtain ⟨ks, hks, rfl⟩ := h
  rw [writeOps_list]
  rw [List.pairwise_map] at hs ⊢
  exact (runOps_writes R _ s (writes_list_nodup writes ks hks) hs).1

/-- **A committed transfer keeps the accounts and counts its puts** (every level but `ReadCommitted`): `rd` reads back
what `enc` writes of a balance up to the total, and no value says a negative balance. The versions must not wrap
(`hroom`). -/
theorem acctOk_transfer {ks : List GoString} (hnd : ks.Nodup) {init : Int} {rd : GoString → Option Int}
    {enc : Int → GoString} (h0 : rd [] = some init) (hpos : ∀ v n, rd v = some n → 0 ≤ n)
    (henc : ∀ n, 0 ≤ n → n ≤ init * ks.length → rd (enc n) = some n)
    {f t : GoString} (hf : f ∈ ks) (ht : t ∈ ks) {st : STMSt} (hst : AcctTransfer rd enc f t st)
    {pfx : GoString} {lvl lo R : w64} {s s' : List EtcdKv} {ops : List TxnOp}
    (hc : STMCommitted pfx lvl lo st R s s' ops) (hl : lvl ≠ isoRC)
    (hs : AcctOk ks init rd s) (hroom : acctPuts s + 2 < 2 ^ 63) :
    AcctOk ks init rd s' ∧ acctPuts s' = acctPuts s + (if f = t then 1 else 2) := by
  have hw := stmCommitted_writes pfx lvl lo st R s s' ops hc
  obtain ⟨-, rfl, hops, -, -, -, hagree, -⟩ := hc
  have hagree := hagree hl
  obtain ⟨hsort, hkeys, hsome, hsum⟩ := hs
  have hsort' := runOps_writeOps_sorted R s st.writes ops hsort hops
  generalize (runOps R s ops).1 = s' at hw hsort' ⊢
  rw [← acct_total hnd h0 hsort hkeys] at hsum
  have hP := acctPuts_eq hnd hsort hkeys
  -- what the program read is what the state holds
  have hread : ∀ k e, st.reads !! k = some e → e.value = valAt s k := by
    intro k e he
    unfold valAt ReadM.value
    rw [hagree k e he]
    cases e.kv <;> rfl
  have hnn : ∀ k, 0 ≤ (rd (valAt s k)).getD 0 := fun k => by
    cases h : rd (valAt s k) with
    | none => simp
    | some n => exact hpos _ _ h
  have hver : ∀ k v, kvAt s k = some v → uint.nat v.version ≤ acctPuts s := fun k v h =>
    le_sum_of_mem (List.mem_map_of_mem (f := fun v : EtcdKv => uint.nat v.version) (kvAt_some h).1)
  -- a key the transfer put, or left
  have hput : ∀ k v, st.writes !! k = some (.put v (W64 0)) → valAt s' k = v ∧ verAt s' k = verAt s k + 1 := by
    intro k v hv
    have h := hw k
    rw [hv] at h
    unfold valAt verAt
    rw [h]
    cases ho : kvAt s k with
    | none => refine ⟨rfl, ?_⟩; simp only [applyWriteKv, Option.map_some, Option.getD_some, Option.map_none,
        Option.getD_none]; word
    | some o =>
      have := hver k o ho
      refine ⟨rfl, ?_⟩
      simp only [applyWriteKv, Option.map_some, Option.getD_some]; word
  have hkeep : ∀ k, st.writes !! k = none → kvAt s' k = kvAt s k := by
    intro k hk; rw [hw k, hk]; rfl
  -- the state after, from the written keys
  have hfin : (∀ k w, st.writes !! k = some w → k ∈ ks ∧ ∃ u, w = .put u (W64 0) ∧ (rd u).isSome) →
      (ks.map fun k => (rd (valAt s' k)).getD 0).sum = init * ks.length →
      AcctOk ks init rd s' ∧ (acctPuts s' : Int) = (ks.map (verAt s')).sum := by
    intro hwr hsum'
    have h1 : ∀ v ∈ s', v.key ∈ ks ∧ (rd v.value).isSome := by
      intro v hv
      have hv' := kvAt_of_mem hsort' hv
      cases hwk : st.writes !! v.key with
      | none =>
        rw [hkeep _ hwk] at hv'
        have := (kvAt_some hv').1
        exact ⟨hkeys v this, hsome v this⟩
      | some w =>
        obtain ⟨hk, u, rfl, hu⟩ := hwr _ _ hwk
        have h2 := (hput _ u hwk).1
        unfold valAt at h2
        rw [hv'] at h2
        simp only [Option.map_some, Option.getD_some] at h2
        exact ⟨hk, h2 ▸ hu⟩
    have hk' := fun v hv => (h1 v hv).1
    rw [acct_total hnd h0 hsort' hk'] at hsum'
    exact ⟨⟨hsort', hk', fun v hv => (h1 v hv).2, hsum'⟩, acctPuts_eq hnd hsort' hk'⟩
  obtain ⟨ef, a, x, hef, hrf, hx0, hx, hcase⟩ := hst
  rw [hread f ef hef] at hrf
  let bal : GoString → Int := fun k => (rd (valAt s k)).getD 0
  have hsumb : (ks.map bal).sum = init * ks.length := hsum
  have ef0 : bal f = a := by simp only [bal, hrf, Option.getD_some]
  rcases hcase with ⟨rfl, hwr⟩ | ⟨hne, et, bt, het, hrt, hwr⟩
  · -- the same account: its balance rewritten
    have hwf : st.writes !! f = some (.put (enc a) (W64 0)) := by rw [hwr f, ite_eq_left rfl]
    have hwo : ∀ k, k ≠ f → st.writes !! k = none := fun k hk => by rw [hwr k, ite_eq_right hk]
    let z : GoString → Int := fun k => if k = f then 0 else bal k
    have hz := sum_map_update hnd z bal hf fun k _ hk => ite_eq_right hk
    have hz0 : z f = 0 := ite_eq_left rfl
    have hzn : 0 ≤ (ks.map z).sum := sum_map_nonneg fun k _ => by
      simp only [z]; split
      · omega
      · exact hnn k
    have hea := henc a (hpos _ _ hrf) (by omega)
    obtain ⟨h1, h2⟩ := hput f _ hwf
    obtain ⟨hA, hP'⟩ := hfin (fun k v hv => by
      by_cases hkf : k = f
      · subst hkf; rw [hwf] at hv; cases hv; exact ⟨hf, _, rfl, by rw [hea]; rfl⟩
      · rw [hwo k hkf] at hv; cases hv) (by
      rw [← hsum]
      refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
      by_cases hkf : k = f
      · subst hkf; rw [h1, hea, hrf]
      · simp only [valAt, hkeep k (hwo k hkf)])
    refine ⟨hA, ?_⟩
    have := sum_map_update hnd (verAt s') (verAt s) hf fun k _ hk => by simp only [verAt, hkeep k (hwo k hk)]
    simp only [↓reduceIte]
    omega
  · rw [hread t et het] at hrt
    have et0 : bal t = bt := by simp only [bal, hrt, Option.getD_some]
    have hwf : st.writes !! f = some (.put (enc (a - x)) (W64 0)) := by rw [hwr f, ite_eq_left rfl]
    have hwt : st.writes !! t = some (.put (enc (bt + x)) (W64 0)) := by
      rw [hwr t, ite_eq_right (Ne.symm hne), ite_eq_left rfl]
    have hwo : ∀ k, k ≠ f → k ≠ t → st.writes !! k = none := fun k hk hk' => by
      rw [hwr k, ite_eq_right hk, ite_eq_right hk']
    -- the other accounts' balances, and so both balances within the total
    let z1 : GoString → Int := fun k => if k = f then 0 else bal k
    let z2 : GoString → Int := fun k => if k = t then 0 else z1 k
    have hz1 := sum_map_update hnd z1 bal hf fun k _ hk => ite_eq_right hk
    have hz2 := sum_map_update hnd z2 z1 ht fun k _ hk => ite_eq_right hk
    have z1f : z1 f = 0 := ite_eq_left rfl
    have z1t : z1 t = bal t := ite_eq_right (Ne.symm hne)
    have z2t : z2 t = 0 := ite_eq_left rfl
    have hzn : 0 ≤ (ks.map z2).sum := sum_map_nonneg fun k _ => by
      simp only [z2, z1]; split
      · omega
      split
      · omega
      · exact hnn k
    have hbt := hpos _ _ hrt
    have hef' := henc (a - x) (by omega) (by omega)
    have het' := henc (bt + x) (by omega) (by omega)
    obtain ⟨f1, f2⟩ := hput f _ hwf
    obtain ⟨t1, t2⟩ := hput t _ hwt
    let bal' : GoString → Int := fun k => (rd (valAt s' k)).getD 0
    let m : GoString → Int := fun k => if k = f then a - x else bal k
    have hm1 := sum_map_update hnd m bal hf fun k _ hk => ite_eq_right hk
    have hm2 := sum_map_update hnd bal' m ht fun k _ hk => by
      by_cases hkf : k = f
      · subst hkf; simp only [bal', m, ↓reduceIte, f1, hef', Option.getD_some]
      · simp only [bal', m, bal, ite_eq_right hkf, valAt, hkeep k (hwo k hkf hk)]
    have mf : m f = a - x := ite_eq_left rfl
    have mt : m t = bal t := ite_eq_right (Ne.symm hne)
    have bt' : bal' t = bt + x := by simp only [bal', t1, het', Option.getD_some]
    obtain ⟨hA, hP'⟩ := hfin (fun k v hv => by
      by_cases hkf : k = f
      · subst hkf; rw [hwf] at hv; cases hv; exact ⟨hf, _, rfl, by rw [hef']; rfl⟩
      by_cases hkt : k = t
      · subst hkt; rw [hwt] at hv; cases hv; exact ⟨ht, _, rfl, by rw [het']; rfl⟩
      · rw [hwo k hkf hkt] at hv; cases hv) (show (ks.map bal').sum = _ by omega)
    refine ⟨hA, ?_⟩
    let v1 : GoString → Int := fun k => if k = f then verAt s f + 1 else verAt s k
    have hv1 := sum_map_update hnd v1 (verAt s) hf fun k _ hk => ite_eq_right hk
    have hv2 := sum_map_update hnd (verAt s') v1 ht fun k _ hk => by
      by_cases hkf : k = f
      · subst hkf; simp only [f2, v1, ↓reduceIte]
      · simp only [v1, ite_eq_right hkf, verAt, hkeep k (hwo k hkf hk)]
    have g1 : v1 f = verAt s f + 1 := ite_eq_left rfl
    have g2 : v1 t = verAt s t := ite_eq_right (Ne.symm hne)
    simp only [ite_eq_right hne]
    omega

end concurrency
end EtcdGrove
end Perennial
