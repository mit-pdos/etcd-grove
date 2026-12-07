/-
**A watcher's events, amortized: their values and previous values** (#81, option (B) of the Watch reply bound, step
B1, 2026-12-06; plan `grpc/s14p/B-PLAN.md` §2, §4). Lean-first (no Rocq counterpart). Pure.

A catch-up response's events `s` are a suffix of a watcher's events (`pre ++ s = watchEvents L rg lo hi`: item 2 of
`wsRecvOk` under `onceUpTo`, which a log changing no key twice in a revision gives at every `lo`, `c`:
`onceUpTo_of_noDup`). Then (`watchEvs_amort`), over a well-formed log within (`ks`, `vm`) that changes no key twice
in a revision (`txn.NoDupKeysPerRev`) and puts at most `R` value bytes per revision (`LogValsLe`):

- **their new values total at most `m * R`** at `m` revisions (`evRevs`): a revision's events carry its puts' values
  (`evsOfRevM_vals_le`), at most `R`;
- **their previous values (`prevValLen`: the key's value at the revision before, as the send loop reads it with
  `findKey` at `modRev - 1`) total at most their new values plus `ks.length * vm`**: a key's events chain
  (`ChainFrom`: each event's previous value is the value of the key's event before it, since every change of the
  key in the log is one of the watcher's events and none is doubled within a revision), so per key only the first
  event's previous value is not a value of `s` (at most `vm`, `stateAt_in`), and the keys are those of `ks`.

The two hypotheses that are not facts of every log (`LogValsLe R`, `txn.NoDupKeysPerRev`) are the plan's B3-B5
(the cluster's request budget, the workload plan's no-duplicate law); this module only takes them.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.WatchRevCount
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.HistoryLaws

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc

/-! ## The vocabulary -/

/-- The length of `k`'s value in the state `s` (`0` if absent). -/
def keyValLen (k : GoString) (s : List EtcdKv) : Nat := (((findKey k s).map EtcdKv.value).getD []).length

/-- **The previous value's length** as the send loop reads it (`pkWritten`: `findKey` at `modRev - 1`). -/
def prevValLen (L : Log) (ev : EvM) : Nat := keyValLen ev.kv.key (stateAt L (sint.nat ev.kv.modRev - 1))

namespace api

/-- **A log changing no key twice in a revision changes each key at most once in any revisions.** -/
theorem onceUpTo_of_noDup {L : Log} (h : txn.NoDupKeysPerRev L) (lo : Nat) (c : Int) : onceUpTo L lo c := by
  intro r _ _
  rw [List.getD_eq_getElem?_getD]
  cases hr : L[r]? with
  | none => exact List.nodup_nil
  | some cs => exact h cs (List.mem_of_getElem? hr)

/-- The events a stream received for `x`'s watcher, `x` last. -/
theorem recvEvs_append_single (pre : List WResp) (x : WResp) :
    recvEvs (pre ++ [x]) x.id = recvEvs pre x.id ++ x.evs := by
  unfold recvEvs
  simp [List.filter_append, List.flatten_append]

end api

/-! ## Sums over lists -/

theorem sum_map_filter_add {α : Type} (p : α → Bool) (f : α → Nat) :
    ∀ l : List α, (l.map f).sum = ((l.filter p).map f).sum + ((l.filter fun x => !p x).map f).sum
  | [] => rfl
  | a :: l => by
    have ih := sum_map_filter_add p f l
    cases h : p a
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, h, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true]
      omega
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, h, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true]
      omega

theorem sum_map_zero {α : Type} (l : List α) : (l.map fun _ => (0 : Nat)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]

theorem sum_map_le_of_sublist {α : Type} (f : α → Nat) {l l' : List α} (h : l.Sublist l') :
    (l.map f).sum ≤ (l'.map f).sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega

/-- **Summing by classes**: elements all of a class of `D`, each class's `f` at most `B` plus its `h`: the whole
`f` is at most `D.length * B` plus the whole `h`. -/
theorem sum_le_of_classes {α β : Type} [DecidableEq β] (g : α → β) (f h : α → Nat) (B : Nat) :
    ∀ (D : List β) (s : List α), (∀ x ∈ s, g x ∈ D) →
      (∀ b, ((s.filter fun x => decide (g x = b)).map f).sum ≤
        B + ((s.filter fun x => decide (g x = b)).map h).sum) →
      (s.map f).sum ≤ D.length * B + (s.map h).sum
  | [], s, hD, _ => by
    cases s with
    | nil => simp
    | cons x _ => exact absurd (hD x (List.mem_cons_self ..)) List.not_mem_nil
  | b :: D, s, hD, hc => by
    have hsf := sum_map_filter_add (fun x => decide (g x = b)) f s
    have hsh := sum_map_filter_add (fun x => decide (g x = b)) h s
    have h1 := hc b
    have h2 := sum_le_of_classes g f h B D (s.filter fun x => !decide (g x = b))
      (by
        intro x hx
        rw [List.mem_filter] at hx
        obtain ⟨hx, hne⟩ := hx
        rcases List.mem_cons.1 (hD x hx) with e | e
        · simp [e] at hne
        · exact e)
      (by
        intro b'
        by_cases hb : b' = b
        · subst hb
          have he : ((s.filter fun x => !decide (g x = b')).filter fun x => decide (g x = b')) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx
            rw [List.mem_filter] at hx
            simpa using hx.2
          rw [he]
          simp
        · have he : ((s.filter fun x => !decide (g x = b)).filter fun x => decide (g x = b')) =
              s.filter fun x => decide (g x = b') := by
            rw [List.filter_filter]
            apply List.filter_congr
            intro x _
            by_cases hx : g x = b'
            · simp [hx, hb]
            · simp [hx]
          rw [he]
          exact hc b')
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-! ## Chains of previous values -/

section Chain

variable (pv vl : EvM → Nat)

/-- **A chain from `a`**: the first event's previous value is `a`, each next one's the value of the one before. -/
def ChainFrom : Nat → List EvM → Prop
  | _, [] => True
  | a, e :: t => pv e = a ∧ ChainFrom (vl e) t

/-- The value a chain from `a` ends at: the last event's value (`a` if none). -/
def lastVal : Nat → List EvM → Nat
  | a, [] => a
  | _, e :: t => lastVal (vl e) t

theorem chainFrom_append : ∀ (a : Nat) (l m : List EvM),
    ChainFrom pv vl a (l ++ m) ↔ ChainFrom pv vl a l ∧ ChainFrom pv vl (lastVal vl a l) m
  | a, [], m => by simp [ChainFrom, lastVal]
  | a, e :: l, m => by
    simp only [List.cons_append, ChainFrom, lastVal]
    rw [chainFrom_append (vl e) l m]
    exact and_assoc.symm

theorem lastVal_append : ∀ (a : Nat) (l m : List EvM), lastVal vl a (l ++ m) = lastVal vl (lastVal vl a l) m
  | a, [], m => rfl
  | a, e :: l, m => by simp only [List.cons_append, lastVal]; exact lastVal_append (vl e) l m

/-- A chain's previous values: at most its start and its values. -/
theorem chainFrom_sum : ∀ (a : Nat) (t : List EvM), ChainFrom pv vl a t → (t.map pv).sum ≤ a + (t.map vl).sum
  | a, [], _ => by simp
  | a, e :: t, ⟨h1, h2⟩ => by
    have := chainFrom_sum (vl e) t h2
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **A chain's previous values, each at most `vm`**: at most `vm` and its values. -/
theorem chainFrom_sum_le (vm : Nat) (a : Nat) (t : List EvM) (hc : ChainFrom pv vl a t)
    (hb : ∀ e ∈ t, pv e ≤ vm) : (t.map pv).sum ≤ vm + (t.map vl).sum := by
  cases t with
  | nil => simp
  | cons e t =>
    obtain ⟨_, h2⟩ := hc
    have h3 := chainFrom_sum pv vl (vl e) t h2
    have h4 := hb e (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons]
    omega

end Chain

/-! ## A revision's events -/

theorem changeKv_cons_succ (r : w64) (b : List EtcdKv) (c : Change) (cs : List Change) (i : Nat) :
    changeKv r b (c :: cs) (i + 1) = changeKv r (applyChange r b c) cs i := by
  unfold changeKv
  rw [List.getElem?_cons_succ]
  cases cs[i]? with
  | none => rfl
  | some c' =>
    cases c' with
    | put k v l => rw [List.take_succ_cons]; rfl
    | del k => rfl

theorem evsOfRevM_cons (r : Nat) (b : List EtcdKv) (c : Change) (cs : List Change) :
    evsOfRevM r b (c :: cs) =
      ((changeKv (W64 r) b (c :: cs) 0).map (evOfKv r)).toList ++ evsOfRevM r (applyChange (W64 r) b c) cs := by
  unfold evsOfRevM
  rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
  have hf : ((fun i => (changeKv (W64 r) b (c :: cs) i).map (evOfKv r)) ∘ Nat.succ) =
      fun i => (changeKv (W64 r) (applyChange (W64 r) b c) cs i).map (evOfKv r) := by
    funext i
    simp only [Function.comp, changeKv_cons_succ]
  rw [hf]
  cases (changeKv (W64 r) b (c :: cs) 0).map (evOfKv r) <;> rfl

theorem changeKv_zero_put (r : w64) (b : List EtcdKv) (k v : GoString) (l : w64) (cs : List Change) :
    changeKv r b (.put k v l :: cs) 0 = findKey k (putKv r k v l b) := rfl

theorem changeKv_zero_del (r : w64) (b : List EtcdKv) (k : GoString) (cs : List Change) :
    changeKv r b (.del k :: cs) 0 = some (zeroKv k) := rfl

/-- A put's key-value carries its value. -/
theorem findKey_putKv_value {s : List EtcdKv} (hs : s.Pairwise etcdKvLess) (r : w64) (k v : GoString) (l : w64) :
    (findKey k (putKv r k v l s)).map EtcdKv.value = some v := by
  unfold putKv
  simp only
  rw [findKey_btInsert _ s hs]
  cases h : findKey k s with
  | none => unfold findKey at h; simp [h]
  | some kv =>
    unfold findKey at h
    have hk : kv.key = k := by simpa using List.find?_some h
    simp [h, hk]

/-- The first change's event is of its key. -/
theorem changeKv_zero_key (r : w64) (b : List EtcdKv) (c : Change) (cs : List Change) (kv : EtcdKv)
    (h : changeKv r b (c :: cs) 0 = some kv) : kv.key = c.key := by
  cases c with
  | put k v l => rw [changeKv_zero_put] at h; exact findKey_key h
  | del k => rw [changeKv_zero_del] at h; cases h; rfl

theorem findKey_applyChange_ne {s : List EtcdKv} (hs : s.Pairwise etcdKvLess) (r : w64) (c : Change) (k : GoString)
    (h : c.key ≠ k) : findKey k (applyChange r s c) = findKey k s := by
  cases c with
  | put k' v l => exact findKey_putKv_other hs r k k' v l h
  | del k' =>
    simp only [applyChange]
    rw [findKey_filter_ne k k' s]
    simp [show k' ≠ k from h]

/-- The head event of a change of another key is not `k`'s. -/
theorem head_filter_ne (r : Nat) (b : List EtcdKv) (c : Change) (cs : List Change) (k : GoString) (h : c.key ≠ k) :
    (((changeKv (W64 r) b (c :: cs) 0).map (evOfKv r)).toList.filter fun ev => decide (ev.kv.key = k)) = [] := by
  cases hc : changeKv (W64 r) b (c :: cs) 0 with
  | none => rfl
  | some kv =>
    have := changeKv_zero_key _ b c cs kv hc
    simp [evOfKv_key, this, h]

/-- **No change of `k` in a revision**: none of its events is `k`'s, and `k`'s key-value is unchanged. -/
theorem evsOfRevM_key_none (r : Nat) (k : GoString) : ∀ (cs : List Change) (b : List EtcdKv),
    b.Pairwise etcdKvLess → k ∉ cs.map Change.key →
    (evsOfRevM r b cs).filter (fun ev => decide (ev.kv.key = k)) = [] ∧
      findKey k (applyChanges (W64 r) b cs) = findKey k b
  | [], b, _, _ => ⟨rfl, rfl⟩
  | c :: cs, b, hb, hk => by
    rw [List.map_cons, List.mem_cons, not_or] at hk
    have hck : c.key ≠ k := fun e => hk.1 e.symm
    obtain ⟨ih1, ih2⟩ := evsOfRevM_key_none r k cs (applyChange (W64 r) b c) (applyChange_sorted hb _ c) hk.2
    refine ⟨?_, ?_⟩
    · rw [evsOfRevM_cons, List.filter_append, head_filter_ne r b c cs k hck, ih1]; rfl
    · show findKey k (applyChanges (W64 r) (applyChange (W64 r) b c) cs) = _
      rw [ih2, findKey_applyChange_ne hb _ c k hck]

/-- **A revision changing each key at most once**: `k`'s events in it are none (and `k` unchanged) or one, whose
value is `k`'s after the revision. -/
theorem evsOfRevM_key_nodup (r : Nat) (k : GoString) : ∀ (cs : List Change) (b : List EtcdKv),
    b.Pairwise etcdKvLess → (cs.map Change.key).Nodup →
    ((evsOfRevM r b cs).filter (fun ev => decide (ev.kv.key = k)) = [] ∧
      findKey k (applyChanges (W64 r) b cs) = findKey k b) ∨
    (∃ ev, (evsOfRevM r b cs).filter (fun ev => decide (ev.kv.key = k)) = [ev] ∧
      ev.kv.value = ((findKey k (applyChanges (W64 r) b cs)).map EtcdKv.value).getD [])
  | [], b, _, _ => Or.inl ⟨rfl, rfl⟩
  | c :: cs, b, hb, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hb' := applyChange_sorted hb (W64 r) c
    have happ : applyChanges (W64 r) b (c :: cs) = applyChanges (W64 r) (applyChange (W64 r) b c) cs := rfl
    by_cases hck : c.key = k
    · subst hck
      obtain ⟨h1, h2⟩ := evsOfRevM_key_none r c.key cs (applyChange (W64 r) b c) hb' hnd.1
      right
      rw [evsOfRevM_cons, List.filter_append, h1, List.append_nil, happ, h2]
      cases c with
      | put k v l =>
        obtain ⟨nv, hnv, hkey, -⟩ := findKey_putKv_self hb (W64 r) k v l
        have hval := findKey_putKv_value hb (W64 r) k v l
        refine ⟨evOfKv r nv, ?_, ?_⟩
        · rw [changeKv_zero_put, hnv]
          simp [evOfKv_key, hkey, Change.key]
        · show (evOfKv r nv).kv.value = ((findKey k (putKv (W64 r) k v l b)).map EtcdKv.value).getD []
          rw [evOfKv_value, hnv]; rfl
      | del k =>
        refine ⟨evOfKv r (zeroKv k), ?_, ?_⟩
        · rw [changeKv_zero_del]
          simp [evOfKv_key, zeroKv, Change.key]
        · show (evOfKv r (zeroKv k)).kv.value =
            ((findKey k (b.filter fun x => !decide (x.key = k))).map EtcdKv.value).getD []
          rw [findKey_filter_ne k k b, evOfKv_value]
          simp [zeroKv]
    · rcases evsOfRevM_key_nodup r k cs (applyChange (W64 r) b c) hb' hnd.2 with ⟨h1, h2⟩ | ⟨ev, h1, h2⟩
      · left
        refine ⟨?_, ?_⟩
        · rw [evsOfRevM_cons, List.filter_append, head_filter_ne r b c cs k hck, h1]; rfl
        · rw [happ, h2, findKey_applyChange_ne hb _ c k hck]
      · right
        refine ⟨ev, ?_, ?_⟩
        · rw [evsOfRevM_cons, List.filter_append, head_filter_ne r b c cs k hck, h1]; rfl
        · rw [happ]; exact h2

/-- **A revision's events' values are at most its puts' values.** -/
theorem evsOfRevM_vals_le (r : Nat) : ∀ (cs : List Change) (b : List EtcdKv), b.Pairwise etcdKvLess →
    ((evsOfRevM r b cs).map fun ev => ev.kv.value.length).sum ≤ (cs.map Change.putLen).sum
  | [], _, _ => by simp [evsOfRevM_nil]
  | c :: cs, b, hb => by
    have ih := evsOfRevM_vals_le r cs (applyChange (W64 r) b c) (applyChange_sorted hb _ c)
    rw [evsOfRevM_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have hhead : (((changeKv (W64 r) b (c :: cs) 0).map (evOfKv r)).toList.map
        fun ev => ev.kv.value.length).sum ≤ c.putLen := by
      cases c with
      | put k v l =>
        rw [changeKv_zero_put]
        have hval := findKey_putKv_value hb (W64 r) k v l
        cases h : findKey k (putKv (W64 r) k v l b) with
        | none => rw [h] at hval; cases hval
        | some kv =>
          rw [h] at hval
          simp only [Option.map_some, Option.some.injEq] at hval
          simp [evOfKv_value, hval, Change.putLen]
      | del k =>
        rw [changeKv_zero_del]
        simp [evOfKv_value, zeroKv, Change.putLen]
    omega

/-! ## A log's events -/

theorem LogValsLe.getD {R : Nat} {L : Log} (h : LogValsLe R L) (j : Nat) : ((L.getD j []).map Change.putLen).sum ≤ R := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : L[j]? with
  | none => simp
  | some cs => exact h cs (List.mem_of_getElem? hj)

theorem noDup_getD {L : Log} (h : txn.NoDupKeysPerRev L) (j : Nat) : ((L.getD j []).map Change.key).Nodup := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : L[j]? with
  | none => exact List.nodup_nil
  | some cs => exact h cs (List.mem_of_getElem? hj)

/-- **The state after a revision** is the state before it with its changes (revision `0` empty). -/
theorem stateAt_step {L : Log} (hwf : LogWf' L) (j : Nat) :
    stateAt L j = applyChanges (W64 j) (stateAt L (j - 1)) (L.getD j []) := by
  cases j with
  | zero =>
    have h0 : L.getD 0 [] = [] := by
      rw [List.getD_eq_getElem?_getD]
      cases L with
      | nil => rfl
      | cons c t => rw [hwf.1 (List.cons_ne_nil _ _)]; rfl
    rw [h0]; rfl
  | succ j =>
    rw [Nat.add_sub_cancel]
    by_cases h : j + 1 < L.length
    · rw [txn.stateAt_succ L j h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      unfold stateAt
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rfl

/-- **A log's revisions' values, at one revision `x`**: at most `R`. -/
theorem logEvents_revVals_le {R : Nat} {L : Log} (hv : LogValsLe R L) (hlen : L.length < 2 ^ 63) (lo : Nat)
    (x : w64) : ∀ hi, (((logEvents L lo hi).filter fun ev => decide (ev.kv.modRev = x)).map
      fun ev => ev.kv.value.length).sum ≤ R := by
  intro hi
  induction hi with
  | zero => rw [logEvents_empty L (Nat.zero_le lo)]; simp
  | succ h ih =>
    by_cases hlo : h + 1 ≤ lo
    · rw [logEvents_empty L hlo]; simp
    · rw [logEvents_append L (show lo ≤ h by omega) (Nat.le_succ h), logEvents_succ, List.filter_append,
        List.map_append, List.sum_append]
      generalize hB : evsOfRevM h (stateAt L (h - 1)) (L.getD h []) = B
      have hBm : ((B.filter fun ev => decide (ev.kv.modRev = x)).map fun ev => ev.kv.value.length).sum ≤ R := by
        rw [← hB]
        exact Nat.le_trans (sum_map_le_of_sublist _ List.filter_sublist)
          (Nat.le_trans (evsOfRevM_vals_le h _ _ (stateAt_sorted _ _)) (hv.getD h))
      by_cases hne : (B.filter fun ev => decide (ev.kv.modRev = x)) = []
      · rw [hne]; simp only [List.map_nil, List.sum_nil]; omega
      · obtain ⟨ev, hev⟩ := List.exists_mem_of_ne_nil _ hne
        rw [List.mem_filter, decide_eq_true_eq] at hev
        obtain ⟨hevB, hx⟩ := hev
        rw [← hB] at hevB
        obtain ⟨hhL, hmod⟩ := evsOfRevM_getD_rev L h ev hevB
        have hfirst : ((logEvents L lo h).filter fun ev => decide (ev.kv.modRev = x)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro ev' hev' hx'
          rw [decide_eq_true_eq] at hx'
          obtain ⟨j, -, hjh, hjL, hmod'⟩ := logEvents_rev L lo h ev' hev'
          have heq : (W64 (j : Int) : w64) = W64 (h : Int) := by rw [← hmod', hx', ← hx]; exact hmod
          have h1 : sint.Z (W64 (j : Int) : w64) = j := by word
          have h2 : sint.Z (W64 (h : Int) : w64) = h := by word
          rw [heq] at h1
          omega
        rw [hfirst]; simp only [List.map_nil, List.sum_nil]; omega

/-- A state of a log within (`ks`, `vm`): a key's value is at most `vm`. -/
theorem keyValLen_le {ks : List GoString} {vm : Nat} {L : Log} (hin : LogIn ks vm L) (k : GoString) (r : Nat) :
    keyValLen k (stateAt L r) ≤ vm := by
  unfold keyValLen
  cases h : findKey k (stateAt L r) with
  | none => simp
  | some kv => exact (stateAt_in hin r kv (findKey_mem h)).2

/-- **One revision's events of `k` chain** from `k`'s value before it to its value after it. -/
theorem revEvs_key_chain {L : Log} (hwf : LogWf' L) (hlen : L.length < 2 ^ 63) (hnd : txn.NoDupKeysPerRev L)
    (k : GoString) (j : Nat) :
    ChainFrom (prevValLen L) (fun ev => ev.kv.value.length) (keyValLen k (stateAt L (j - 1)))
        ((evsOfRevM j (stateAt L (j - 1)) (L.getD j [])).filter fun ev => decide (ev.kv.key = k)) ∧
      lastVal (fun ev => ev.kv.value.length) (keyValLen k (stateAt L (j - 1)))
        ((evsOfRevM j (stateAt L (j - 1)) (L.getD j [])).filter fun ev => decide (ev.kv.key = k)) =
        keyValLen k (stateAt L j) := by
  have hstep := stateAt_step hwf j
  rcases evsOfRevM_key_nodup j k (L.getD j []) (stateAt L (j - 1)) (stateAt_sorted _ _) (noDup_getD hnd j) with
    ⟨hF, hfk⟩ | ⟨ev, hF, hval⟩
  · rw [hF]
    refine ⟨trivial, ?_⟩
    show keyValLen k (stateAt L (j - 1)) = keyValLen k (stateAt L j)
    rw [hstep]; unfold keyValLen; rw [hfk]
  · rw [hF]
    have hmem : ev ∈ (evsOfRevM j (stateAt L (j - 1)) (L.getD j [])).filter fun ev => decide (ev.kv.key = k) := by
      rw [hF]; exact List.mem_singleton_self _
    rw [List.mem_filter, decide_eq_true_eq] at hmem
    obtain ⟨hevB, hkey⟩ := hmem
    obtain ⟨hjL, hmod⟩ := evsOfRevM_getD_rev L j ev hevB
    have hj : sint.nat (W64 (j : Int) : w64) = j := by word
    refine ⟨⟨?_, trivial⟩, ?_⟩
    · unfold prevValLen; rw [hkey, hmod, hj]
    · show ev.kv.value.length = keyValLen k (stateAt L j)
      rw [hstep, hval]; rfl

/-- **A log's events of `k` chain** from `k`'s value before `lo` to its value at the last revision. -/
theorem logEvents_key_chain {L : Log} (hwf : LogWf' L) (hlen : L.length < 2 ^ 63) (hnd : txn.NoDupKeysPerRev L)
    (k : GoString) (lo : Nat) : ∀ n,
    ChainFrom (prevValLen L) (fun ev => ev.kv.value.length) (keyValLen k (stateAt L (lo - 1)))
        ((logEvents L lo (lo + n)).filter fun ev => decide (ev.kv.key = k)) ∧
      lastVal (fun ev => ev.kv.value.length) (keyValLen k (stateAt L (lo - 1)))
        ((logEvents L lo (lo + n)).filter fun ev => decide (ev.kv.key = k)) = keyValLen k (stateAt L (lo + n - 1))
  | 0 => by
    rw [Nat.add_zero, logEvents_empty L (Nat.le_refl lo)]
    exact ⟨trivial, rfl⟩
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := logEvents_key_chain hwf hlen hnd k lo n
    obtain ⟨h1, h2⟩ := revEvs_key_chain hwf hlen hnd k (lo + n)
    rw [show lo + (n + 1) = lo + n + 1 by omega, logEvents_append L (show lo ≤ lo + n by omega) (Nat.le_succ _),
      logEvents_succ, List.filter_append, chainFrom_append, lastVal_append, ih2, Nat.add_sub_cancel]
    exact ⟨⟨ih1, h1⟩, h2⟩

/-- **A watcher's events of `k` chain** (from some value). -/
theorem watchEvents_key_chain {L : Log} (hwf : LogWf' L) (hlen : L.length < 2 ^ 63) (hnd : txn.NoDupKeysPerRev L)
    (rg : WatchRange) (lo hi : Nat) (k : GoString) :
    ∃ a, ChainFrom (prevValLen L) (fun ev => ev.kv.value.length) a
      ((watchEvents L rg lo hi).filter fun ev => decide (ev.kv.key = k)) := by
  by_cases hc : rg.covers k = true
  · refine ⟨keyValLen k (stateAt L (lo - 1)), ?_⟩
    have he : ((watchEvents L rg lo hi).filter fun ev => decide (ev.kv.key = k)) =
        (logEvents L lo hi).filter fun ev => decide (ev.kv.key = k) := by
      unfold watchEvents
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases hx : x.kv.key = k
      · simp [hx, hc]
      · simp [hx]
    rw [he]
    by_cases hhl : hi ≤ lo
    · rw [logEvents_empty L hhl]; trivial
    · have := (logEvents_key_chain hwf hlen hnd k lo (hi - lo)).1
      rwa [show lo + (hi - lo) = hi by omega] at this
  · refine ⟨0, ?_⟩
    have he : ((watchEvents L rg lo hi).filter fun ev => decide (ev.kv.key = k)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx hxk
      unfold watchEvents at hx
      rw [List.mem_filter] at hx
      rw [decide_eq_true_eq] at hxk
      rw [hxk] at hx
      exact hc hx.2
    rw [he]; trivial

/-- **A watcher's suffix of events, amortized** (#81 (B)): its new values at most `m * R` at `m` revisions, its
previous values at most its new ones plus one stored value per key of `ks`. -/
theorem watchEvs_amort {L : Log} {ks : List GoString} {vm R m : Nat} (hwf : LogWf' L) (hlen : L.length < 2 ^ 63)
    (hin : LogIn ks vm L) (hv : LogValsLe R L) (hnd : txn.NoDupKeysPerRev L)
    (rg : WatchRange) (lo hi : Nat) (pre s : List EvM)
    (hs : pre ++ s = watchEvents L rg lo hi) (hr : (api.evRevs s).length ≤ m) :
    (s.map fun ev => ev.kv.value.length).sum ≤ m * R ∧
    (s.map (prevValLen L)).sum ≤ (s.map fun ev => ev.kv.value.length).sum + ks.length * vm := by
  have hsub : s.Sublist (logEvents L lo hi) := by
    have h1 : s.Sublist (pre ++ s) := List.sublist_append_right pre s
    rw [hs] at h1
    exact h1.trans List.filter_sublist
  refine ⟨?_, ?_⟩
  · have h := sum_le_of_classes (fun ev : EvM => ev.kv.modRev) (fun ev => ev.kv.value.length) (fun _ => 0) R
      (api.evRevs s) s (fun ev hev => api.mem_evRevs s ev hev)
      (by
        intro x
        have h1 := sum_map_le_of_sublist (fun ev : EvM => ev.kv.value.length) (hsub.filter
          (fun ev => decide (ev.kv.modRev = x)))
        have h2 := logEvents_revVals_le hv hlen lo x hi
        rw [sum_map_zero]
        omega)
    rw [sum_map_zero, Nat.add_zero] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right R hr)
  · have h := sum_le_of_classes (fun ev : EvM => ev.kv.key) (prevValLen L) (fun ev => ev.kv.value.length) vm
      ks s
      (by
        intro ev hev
        exact (logEvents_in hin hwf lo hi ev (hsub.subset hev)).1)
      (by
        intro k
        obtain ⟨a, ha⟩ := watchEvents_key_chain hwf hlen hnd rg lo hi k
        rw [← hs, List.filter_append, chainFrom_append] at ha
        exact chainFrom_sum_le _ _ vm _ _ ha.2 (fun e _ => keyValLen_le hin _ _))
    omega

end mvcc
end EtcdGrove
end Perennial
