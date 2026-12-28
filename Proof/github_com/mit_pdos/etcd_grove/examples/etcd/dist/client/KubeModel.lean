/- Lean-first (no Rocq counterpart).

# The kube workload of `examples/etcd/dist/client`: its pure part (#102 item 15, 2026-12-24)

- **A counter between two states of one history** (`findKey_later`): it is as it was, or was changed at a later
  revision; so, from a start without key-values, its mod revision is one the state has reached (`findKey_rev`).
- **The two transactions** (`kvOpStep_optPut`, `kvOpStep_optDel`): on the counter still at the revision named they
  commit its one change, else nothing.
- **The counters' sum** (`kubeSum`): what each of the two changes adds to it (`kubeSum_put`, `kubeSum_del`).
- **The tally** (`sumN`, `tally_bounds`): the sum of the logged requests' changes, between the acknowledged ones'
  and those with the failed ones'.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVPfxHist
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxnModelKV
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.Defs
public import Perennial.Proof.internal.strconv.AtoiBasics

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open go_etcd_io.etcd.server.v3.etcdserver etcd_dist
open mvcc (findKey)

section kv
variable [GooseExts]

/-- The kube workload's prefix (`kubePrefix`). -/
abbrev kubePfx : GoString := go!"op/"

/-! ## A counter between two states of one history -/

theorem findKey_applyChange_later (r : w64) (k : GoString) (c : mvcc.Change) (s : List EtcdKv)
    (hs : s.Pairwise etcdKvLess) :
    findKey k (mvcc.applyChange r s c) = findKey k s ∨
      ∀ v, findKey k (mvcc.applyChange r s c) = some v → v.modRev = r := by
  cases c with
  | put k' v l =>
    simp only [mvcc.applyChange]
    by_cases hk : k' = k
    · subst hk
      right
      intro w hw
      obtain ⟨nv, h1, -, h2, -⟩ := mvcc.findKey_putKv_self hs r k' v l
      rw [h1] at hw; cases hw; exact h2
    · left; exact mvcc.findKey_putKv_other hs r k k' v l hk
  | del k' =>
    simp only [mvcc.applyChange]
    rw [mvcc.findKey_filter_ne]
    by_cases hk : k' = k
    · right; intro v hv; simp [hk] at hv
    · left; simp [hk]

theorem findKey_applyChanges_later (r : w64) (k : GoString) : ∀ (cs : List mvcc.Change) (s : List EtcdKv),
    s.Pairwise etcdKvLess →
    findKey k (mvcc.applyChanges r s cs) = findKey k s ∨
      ∀ v, findKey k (mvcc.applyChanges r s cs) = some v → v.modRev = r
  | [], _, _ => Or.inl rfl
  | c :: cs, s, hs => by
    show findKey k (mvcc.applyChanges r (mvcc.applyChange r s c) cs) = _ ∨
      ∀ v, findKey k (mvcc.applyChanges r (mvcc.applyChange r s c) cs) = some v → _
    rcases findKey_applyChanges_later r k cs _ (mvcc.applyChange_sorted hs r c) with h | h
    · rw [h]; exact findKey_applyChange_later r k c s hs
    · exact Or.inr h

theorem findKey_runFrom_later (k : GoString) : ∀ (l : List (List mvcc.Change)) (r0 : Nat) (s : List EtcdKv),
    s.Pairwise etcdKvLess →
    findKey k (runFrom r0 s l) = findKey k s ∨
      ∀ v, findKey k (runFrom r0 s l) = some v → ∃ r : Nat, r0 < r ∧ r ≤ r0 + l.length ∧ v.modRev = W64 (r : Int)
  | [], _, _, _ => Or.inl rfl
  | cs :: l, r0, s, hs => by
    simp only [runFrom, List.length_cons]
    rcases findKey_runFrom_later k l (r0 + 1) _ (mvcc.applyChanges_sorted _ cs hs) with h | h
    · rw [h]
      rcases findKey_applyChanges_later (W64 ((r0 + 1 : Nat) : Int)) k cs s hs with h' | h'
      · exact Or.inl h'
      · exact Or.inr fun v hv => ⟨r0 + 1, by omega, by omega, h' v hv⟩
    · right; intro v hv
      obtain ⟨r, h1, h2, h3⟩ := h v hv
      exact ⟨r, by omega, by omega, h3⟩

theorem runFrom_split (s : List EtcdKv) (m : List (List mvcc.Change)) :
    ∀ (l : List (List mvcc.Change)) (r0 : Nat) (s : List EtcdKv),
      runFrom r0 s (l ++ m) = runFrom (r0 + l.length) (runFrom r0 s l) m
  | [], _, _ => rfl
  | cs :: l, r0, s => by
    simp only [List.cons_append, runFrom, List.length_cons]
    rw [runFrom_split s m l (r0 + 1)]
    congr 1; omega

/-- **A counter in a later state of the history**: as in the earlier one, or changed at a revision after it. -/
theorem findKey_later {σ₀ σ₁ σ₂ : KVState} (h1 : KVExt σ₀ σ₁) (h2 : KVExt σ₀ σ₂)
    (hp : σ₁.changes <+: σ₂.changes) (k : GoString) :
    findKey k σ₂.kvs = findKey k σ₁.kvs ∨
      ∀ v, findKey k σ₂.kvs = some v → ∃ r : Nat, σ₁.rev < r ∧ r ≤ σ₂.rev ∧ v.modRev = W64 (r : Int) := by
  obtain ⟨m, hm⟩ := hp
  have hc : σ₂.compacted = σ₁.compacted := h2.1.trans h1.1.symm
  have hb : σ₂.base = σ₁.base := h2.2.1.trans h1.2.1.symm
  have e2 : σ₂.kvs = runFrom σ₁.rev σ₁.kvs m := by
    rw [KVState.kvs_eq σ₂, KVState.kvs_eq σ₁, ← hm, hc, hb, runFrom_split []]
    rfl
  have hr : σ₂.rev = σ₁.rev + m.length := by
    unfold KVState.rev; rw [← hm, hc, List.length_append]; omega
  rw [e2, hr]
  exact findKey_runFrom_later k m σ₁.rev _ (KVState.kvs_sorted σ₁)

/-- From a start without key-values, a counter's mod revision is one after the start that the state has reached. -/
theorem findKey_rev {σ₀ σ : KVState} (h0 : σ₀.kvs = []) (h : KVExt σ₀ σ) (k : GoString) (v : EtcdKv)
    (hv : findKey k σ.kvs = some v) : ∃ r : Nat, σ₀.rev < r ∧ r ≤ σ.rev ∧ v.modRev = W64 (r : Int) := by
  rcases findKey_later ⟨rfl, rfl, List.prefix_refl _⟩ h h.2.2 k with e | e
  · rw [hv, h0] at e; cases e
  · exact e v hv

/-! ## The two transactions -/

/-- The counter's mod revision, `0` if it is absent (what the transactions compare). -/
def modOf (k : GoString) (s : List EtcdKv) : w64 := ((findKey k s).map EtcdKv.modRev).getD (W64 0)

theorem txnOk_mod (k : GoString) (rev : w64) (t e : List (linkv.MOp GoString GoString)) (σ : KVState) :
    txn.txnOk σ.kvs (linkv.txnOf [.mod k rev] t e) = decide (modOf k σ.kvs = rev) := by
  rw [linkv.txnOk_txnOf _ (KVState.kvs_sorted σ)]
  simp only [List.all_cons, List.all_nil, Bool.and_true, linkv.MCmp.holds]
  have h : ((linkv.absM σ.kvs k).map linkv.VR.mod).getD (W64 0) = modOf k σ.kvs := by
    unfold linkv.absM modOf
    cases findKey k σ.kvs <;> rfl
  exact decide_eq_decide.2 (by rw [h])

theorem kvOpStep_txnOf (cs : List (linkv.MCmp GoString GoString)) (t e : List (linkv.MOp GoString GoString))
    (σ : KVState) :
    kvOpStep (.txn (linkv.txnOf cs t e)) σ =
      σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (linkv.txnOf cs t e)).2.1 := by
  simp only [kvOpStep]
  rw [ite_eq_left ⟨by rw [linkv.txnOf_branch]; exact linkv.pathsIgnOk_tOpOf σ.kvs _,
    by rw [linkv.txnOf_branch]; exact txn.pathsLeaseOk_plain _ _ _ (linkv.opsPlain_tOpOf _)⟩]

/-- **`OptimisticPut`'s transaction**: the put, on the counter at the revision named; else nothing. -/
theorem kvOpStep_optPut (k v : GoString) (rev : w64) (σ : KVState) :
    kvOpStep (.txn (kubernetes.optPutTxn k v rev true)) σ =
      if modOf k σ.kvs = rev then σ.commit [.put k v (W64 0)] else σ := by
  rw [kvOpStep_txnOf]
  simp only [txn.srvRunTxn, linkv.txnOf_branch, txnOk_mod]
  by_cases h : modOf k σ.kvs = rev
  · simp [h, linkv.tOpOf, txn.srvOps_cons, txn.srvOps_nil, txn.srvOp]
  · simp [h, linkv.tOpOf, txn.srvOps_cons, txn.srvOps_nil, txn.srvOp]
    exact KVState.commit_nil σ

/-- **`OptimisticDelete`'s transaction** at a revision that is not `0`: the delete, on the counter at the revision
named; else nothing. -/
theorem kvOpStep_optDel (k : GoString) (rev : w64) (hrev : rev ≠ W64 0) (σ : KVState) :
    kvOpStep (.txn (kubernetes.optDelTxn k rev true)) σ =
      if modOf k σ.kvs = rev then σ.commit [.del k] else σ := by
  rw [kvOpStep_txnOf]
  simp only [txn.srvRunTxn, linkv.txnOf_branch, txnOk_mod]
  by_cases h : modOf k σ.kvs = rev
  · simp only [h, decide_true, ↓reduceIte, List.map_cons, List.map_nil, linkv.tOpOf, txn.srvOps_cons,
      txn.srvOps_nil, txn.srvOp, List.append_nil]
    rw [linkv.rangeIn_delOp, linkv.filter_key_sorted k _ (KVState.kvs_sorted σ)]
    cases hf : findKey k σ.kvs with
    | none => simp [modOf, hf] at h; exact absurd h.symm hrev
    | some w => simp [mvcc.findKey_key hf]
  · simp [h, linkv.tOpOf, txn.srvOps_cons, txn.srvOps_nil, txn.srvOp]
    exact KVState.commit_nil σ

theorem optPut_ok (k v : GoString) (rev : w64) (σ : KVState) (r : w64) :
    (txn.srvRunTxn r σ.kvs (kubernetes.optPutTxn k v rev true)).1 = decide (modOf k σ.kvs = rev) := by
  simp only [txn.srvRunTxn, txnOk_mod]

theorem optDel_ok (k : GoString) (rev : w64) (σ : KVState) (r : w64) :
    (txn.srvRunTxn r σ.kvs (kubernetes.optDelTxn k rev true)).1 = decide (modOf k σ.kvs = rev) := by
  simp only [txn.srvRunTxn, txnOk_mod]

theorem pfxLocal_optPut (p k v : GoString) (rev : w64) (hk : p <+: k) :
    PfxLocal p (kvOpStep (.txn (kubernetes.optPutTxn k v rev true))) := by
  apply pfxLocal_commit
  intro σ
  rw [kvOpStep_optPut]
  split
  · exact Or.inr ⟨_, rfl, by simpa [mvcc.Change.key] using hk⟩
  · exact Or.inl rfl

theorem pfxLocal_optDel (p k : GoString) (rev : w64) (hrev : rev ≠ W64 0) (hk : p <+: k) :
    PfxLocal p (kvOpStep (.txn (kubernetes.optDelTxn k rev true))) := by
  apply pfxLocal_commit
  intro σ
  rw [kvOpStep_optDel k rev hrev]
  split
  · exact Or.inr ⟨_, rfl, by simpa [mvcc.Change.key] using hk⟩
  · exact Or.inl rfl

/-! ## The counters' sum -/

/-- The number a counter's value denotes. -/
def kubeNum (s : GoString) : Int :=
  match _root_.Perennial.internal.strconv.parseInt s 10 0 with
  | .ok n => n
  | _ => 0

/-- The decimal form of `n` (`strconv.Itoa`). -/
def kubeStr (n : Nat) : GoString := _root_.Perennial.internal.strconv.fmtInt (W64 (n : Int)) (W64 10)

theorem kubeNum_str (n : Nat) (h : n < 2 ^ 63) : kubeNum (kubeStr n) = n := by
  unfold kubeNum kubeStr
  rw [_root_.Perennial.internal.strconv.parseInt_fmtInt10_0]
  simp only
  word

/-- **The sum of a list of counters.** -/
def kubeSum (s : List EtcdKv) : Int := (s.map fun x => kubeNum x.value).sum

/-- A list's sum of `g`. -/
def sumBy (g : EtcdKv → Int) (s : List EtcdKv) : Int := (s.map g).sum

theorem sumBy_cons (g : EtcdKv → Int) (x : EtcdKv) (s : List EtcdKv) : sumBy g (x :: s) = g x + sumBy g s := by
  simp [sumBy]

/-- What the key `k` adds to the sum. -/
def atKey (g : EtcdKv → Int) (k : GoString) (s : List EtcdKv) : Int := ((findKey k s).map g).getD 0

theorem findKey_lt_none (k : GoString) : ∀ (s : List EtcdKv), (∀ w ∈ s, w.key ≠ k) → findKey k s = none
  | [], _ => rfl
  | w :: ws, h => by
    rw [mvcc.findKey_cons, ite_eq_right (h w List.mem_cons_self)]
    exact findKey_lt_none k ws fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem sumBy_btInsert (g : EtcdKv → Int) (nv : EtcdKv) : ∀ (s : List EtcdKv), s.Pairwise etcdKvLess →
    sumBy g (btInsert etcdKvLess nv s) = sumBy g s - atKey g nv.key s + g nv
  | [], _ => by simp [btInsert, sumBy, atKey, findKey]
  | w :: ws, hs => by
    rw [List.pairwise_cons] at hs
    unfold btInsert
    split
    · rename_i hwv
      have hne : w.key ≠ nv.key := by
        intro h; unfold etcdKvLess at hwv; rw [h] at hwv; exact go.goStringLt_irrefl _ hwv
      rw [sumBy_cons, sumBy_cons, sumBy_btInsert g nv ws hs.2]
      simp only [atKey, mvcc.findKey_cons, hne, ↓reduceIte]
      omega
    · split
      · rename_i hwv hvw
        have hn : findKey nv.key (w :: ws) = none := by
          apply findKey_lt_none
          intro x hx h
          have hlt : etcdKvLess nv x := by
            rcases List.mem_cons.1 hx with rfl | hx
            · exact hvw
            · exact go.goStringLt_trans hvw (hs.1 x hx)
          unfold etcdKvLess at hlt; rw [h] at hlt; exact go.goStringLt_irrefl _ hlt
        simp only [sumBy_cons, atKey, hn, Option.map_none, Option.getD_none]
        omega
      · rename_i hwv hvw
        have heq : w.key = nv.key := go.goStringLt_eq_of_not_lt hwv hvw
        simp only [sumBy_cons, atKey, mvcc.findKey_cons, heq, ↓reduceIte, Option.map_some, Option.getD_some]
        omega

theorem sumBy_filter_ne (g : EtcdKv → Int) (k : GoString) : ∀ (s : List EtcdKv), s.Pairwise etcdKvLess →
    sumBy g (s.filter fun x => !decide (x.key = k)) = sumBy g s - atKey g k s
  | [], _ => by simp [sumBy, atKey, findKey]
  | w :: ws, hs => by
    rw [List.pairwise_cons] at hs
    have ih := sumBy_filter_ne g k ws hs.2
    by_cases hw : w.key = k
    · have hn : findKey k ws = none := by
        apply findKey_lt_none
        intro x hx h
        have hlt := hs.1 x hx
        unfold etcdKvLess at hlt; rw [hw, h] at hlt; exact go.goStringLt_irrefl _ hlt
      simp only [atKey, hn, Option.map_none, Option.getD_none] at ih
      simp only [List.filter_cons, hw, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, sumBy_cons,
        atKey, mvcc.findKey_cons, Option.map_some, Option.getD_some]
      omega
    · simp only [atKey] at ih
      simp only [List.filter_cons, hw, decide_false, Bool.not_false, ↓reduceIte, sumBy_cons, atKey,
        mvcc.findKey_cons]
      omega

/-- What a key-value adds to the prefix's sum. -/
def kubeG (x : EtcdKv) : Int := if kubePfx <+: x.key then kubeNum x.value else 0

theorem kubeSum_view (s : List EtcdKv) :
    kubeSum (s.filter fun v => decide (kubePfx <+: v.key)) = sumBy kubeG s := by
  induction s with
  | nil => rfl
  | cons w ws ih =>
    unfold kubeSum at ih ⊢
    rw [sumBy_cons, List.filter_cons]
    by_cases h : kubePfx <+: w.key
    · simp only [h, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, ih, kubeG]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, ih, kubeG]; omega

/-- The number the counter `k` holds, `0` if it is absent (`kubeValue`). -/
def kubeAtKey (k : GoString) (s : List EtcdKv) : Int := ((findKey k s).map fun x => kubeNum x.value).getD 0

theorem atKey_kubeG (k : GoString) (hk : kubePfx <+: k) (s : List EtcdKv) : atKey kubeG k s = kubeAtKey k s := by
  unfold atKey kubeAtKey
  cases h : findKey k s with
  | none => rfl
  | some v =>
    have := mvcc.findKey_key h
    simp only [Option.map_some, Option.getD_some, kubeG, this, hk, ↓reduceIte]

/-- **A put moves the sum** from the counter's old number to its new one. -/
theorem kubeSum_put (σ : KVState) (k v : GoString) (l : w64) (hk : kubePfx <+: k) :
    kubeSum (pfxView kubePfx (σ.commit [.put k v l])) =
      kubeSum (pfxView kubePfx σ) - kubeAtKey k σ.kvs + kubeNum v := by
  unfold pfxView
  rw [kubeSum_view, kubeSum_view, KVState.commit_kvs σ _ (by simp)]
  simp only [mvcc.applyChanges, List.foldl_cons, List.foldl_nil, mvcc.applyChange]
  rw [putKv_eq, sumBy_btInsert _ _ _ (KVState.kvs_sorted σ), putKvNew_key, atKey_kubeG k hk]
  simp only [kubeG, putKvNew_key, putKvNew_value, hk, ↓reduceIte]

/-- **A delete takes the counter's number off the sum.** -/
theorem kubeSum_del (σ : KVState) (k : GoString) (hk : kubePfx <+: k) :
    kubeSum (pfxView kubePfx (σ.commit [.del k])) = kubeSum (pfxView kubePfx σ) - kubeAtKey k σ.kvs := by
  unfold pfxView
  rw [kubeSum_view, kubeSum_view, KVState.commit_kvs σ _ (by simp)]
  simp only [mvcc.applyChanges, List.foldl_cons, List.foldl_nil, mvcc.applyChange]
  rw [sumBy_filter_ne _ _ _ (KVState.kvs_sorted σ), atKey_kubeG k hk]

end kv

/-! ## The tally -/

/-- `f 0 + ... + f (n - 1)`. -/
def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

theorem sumN_congr {n : Nat} {f g : Nat → Int} (h : ∀ i < n, f i = g i) : sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN]; rw [ih fun i hi => h i (by omega), h n (by omega)]

theorem sumN_le {n : Nat} {f g : Nat → Int} (h : ∀ i < n, f i ≤ g i) : sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    simp only [sumN]
    have h1 := ih fun i hi => h i (by omega)
    have h2 := h n (by omega)
    omega

theorem sumN_add (n : Nat) (f g : Nat → Int) : sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih]; omega

theorem sumN_sub (n : Nat) (f g : Nat → Int) : sumN n (fun i => f i - g i) = sumN n f - sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih]; omega

theorem sumN_zero (n : Nat) : sumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih]; rfl

theorem sumN_const (n : Nat) (c : Int) : sumN n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN, ih, Int.natCast_add, Int.add_mul]; omega

/-- A change of one term. -/
theorem sumN_update {n j : Nat} {f g : Nat → Int} (hj : j < n) (h : ∀ i < n, i ≠ j → g i = f i) :
    sumN n g = sumN n f + (g j - f j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumN]
    by_cases hjn : j = n
    · subst hjn
      rw [sumN_congr fun i hi => h i (by omega) (by omega)]; omega
    · rw [ih (by omega) fun i hi hne => h i (by omega) hne, h n (by omega) (fun e => hjn e.symm)]; omega

/-- **The logged requests' sum.** -/
def logSum (δ : Nat → Int) (F : List Nat) : Int := (F.map δ).sum

theorem logSum_eq (δ : Nat → Int) (n : Nat) : ∀ (F : List Nat), F.Nodup → (∀ i ∈ F, i < n) →
    logSum δ F = sumN n fun i => if i ∈ F then δ i else 0
  | [], _, _ => by simp [logSum, sumN_zero]
  | j :: F, hnd, hn => by
    rw [List.nodup_cons] at hnd
    have ih := logSum_eq δ n F hnd.2 fun i hi => hn i (List.mem_cons_of_mem _ hi)
    have hu := sumN_update (n := n) (j := j) (f := fun i => if i ∈ F then δ i else 0)
      (g := fun i => if i ∈ j :: F then δ i else 0) (hn j List.mem_cons_self) (by
        intro i _ hne; simp [hne])
    rw [hu, ← ih]
    simp only [logSum, List.map_cons, List.sum_cons, List.mem_cons, true_or, ↓reduceIte, hnd.1]
    omega

/-- How a request ended: not yet, applied, refused, failed. -/
inductive KSt where
  | fly | ok | no | bad
  deriving DecidableEq

/-- What the requests of status `t` add up, and what they take off (`up`, `maybeUp`; `down`, `maybeDown`). -/
def upOf (t : KSt) (δ : Nat → Int) (st : Nat → KSt) (i : Nat) : Int := if st i = t ∧ 0 < δ i then δ i else 0
def dnOf (t : KSt) (δ : Nat → Int) (st : Nat → KSt) (i : Nat) : Int := if st i = t ∧ δ i < 0 then - δ i else 0

/-- **The tally's bounds** (`kubeCheck`'s): with no request in flight, a log that holds every applied request and
no refused one has its sum within what the requests made it, the failed ones counted or not. -/
theorem tally_bounds {δ : Nat → Int} {st : Nat → KSt} {n : Nat} {F : List Nat} (hnd : F.Nodup)
    (hF : ∀ i ∈ F, i < n) (hfly : ∀ i < n, st i ≠ .fly) (hok : ∀ i < n, st i = .ok → i ∈ F)
    (hno : ∀ i ∈ F, st i ≠ .no) :
    sumN n (upOf .ok δ st) - sumN n (dnOf .ok δ st) - sumN n (dnOf .bad δ st) ≤ logSum δ F ∧
      logSum δ F ≤ sumN n (upOf .ok δ st) + sumN n (upOf .bad δ st) - sumN n (dnOf .ok δ st) := by
  rw [logSum_eq δ n F hnd hF, ← sumN_sub, ← sumN_sub, ← sumN_add, ← sumN_sub]
  constructor <;> apply sumN_le <;> intro i hi <;> simp only [upOf, dnOf] <;>
    (have h1 := hfly i hi
     have h2 := hok i hi
     have h3 := hno i
     by_cases hm : i ∈ F <;> cases hs : st i <;> simp_all <;> (try split) <;> (try split) <;> omega)

/-! ## The requests' ledger, purely -/

/-- A request: its token's name and the change it would make to the sum. -/
abbrev KReq : Type := Iris.GName × Int

/-- What the clients recorded: `up`, `maybeUp`, `down`, `maybeDown`, and which requests were applied. -/
abbrev KTally : Type := Nat × Nat × Nat × Nat × List Nat

/-- A client's part: how many requests it has made, and the one in flight. -/
abbrev KSlot : Type := Nat × Option Nat

/-- The change of request `i`. -/
def dOf (es : List KReq) (i : Nat) : Int := ((es[i]?).map Prod.snd).getD 0

theorem dOf_eq {es : List KReq} {i : Nat} {e : KReq} (h : es[i]? = some e) : dOf es i = e.2 := by
  simp [dOf, h]

theorem dOf_append (es : List KReq) (e : KReq) {i : Nat} (hi : i < es.length) :
    dOf (es ++ [e]) i = dOf es i := by
  simp [dOf, List.getElem?_append_left hi]

theorem dOf_prefix {es es' : List KReq} (h : es <+: es') {i : Nat} (hi : i < es.length) :
    dOf es' i = dOf es i := by
  obtain ⟨t, rfl⟩ := h
  simp [dOf, List.getElem?_append_left hi]

theorem logSum_congr {δ δ' : Nat → Int} {F : List Nat} (h : ∀ i ∈ F, δ i = δ' i) : logSum δ F = logSum δ' F := by
  unfold logSum; rw [List.map_congr_left h]

/-- A function changed at one argument. -/
def upd {A : Type} (f : Nat → A) (j : Nat) (x : A) : Nat → A := fun i => if i = j then x else f i

theorem upd_eq {A : Type} (f : Nat → A) (j : Nat) (x : A) : upd f j x j = x := by simp [upd]
theorem upd_ne {A : Type} (f : Nat → A) {i j : Nat} (x : A) (h : i ≠ j) : upd f j x i = f i := by simp [upd, h]

/-- **The ledger**: the requests `es`, the log `F` of those applied, how each ended (`st`), what the clients
recorded (`tl`) and hold (`sl`): see `KubeWorkDefs.lean`. -/
structure Ledger (es : List KReq) (F : List Nat) (st : Nat → KSt) (tl : KTally) (sl : Nat → KSlot) : Prop where
  nodup : F.Nodup
  lt : ∀ i ∈ F, i < es.length
  no : ∀ i ∈ F, st i ≠ .no
  ok : ∀ i < es.length, (st i = .ok ↔ i ∈ tl.2.2.2.2)
  oks : ∀ i ∈ tl.2.2.2.2, i ∈ F
  fly : ∀ i < es.length, st i = .fly → ∃ c < 4, (sl c).2 = some i
  slot : ∀ c < 4, ∀ i, (sl c).2 = some i → i < es.length ∧ st i = .fly
  inj : ∀ c < 4, ∀ c' < 4, ∀ i, (sl c).2 = some i → (sl c').2 = some i → c = c'
  len : (es.length : Int) = sumN 4 fun c => ((sl c).1 : Int)
  cnt : ∀ c < 4, (sl c).1 ≤ 40
  bnd : ∀ i < es.length, -160 ≤ dOf es i ∧ dOf es i ≤ 1
  up : (tl.1 : Int) = sumN es.length (upOf .ok (dOf es) st)
  mu : (tl.2.1 : Int) = sumN es.length (upOf .bad (dOf es) st)
  dn : (tl.2.2.1 : Int) = sumN es.length (dnOf .ok (dOf es) st)
  md : (tl.2.2.2.1 : Int) = sumN es.length (dnOf .bad (dOf es) st)

section ledger
variable {es : List KReq} {F : List Nat} {st : Nat → KSt} {tl : KTally} {sl : Nat → KSlot}

/-- No request yet. -/
theorem Ledger.init : Ledger [] [] (fun _ => .fly) (0, 0, 0, 0, []) (fun _ => (0, none)) := by
  constructor <;> simp [sumN]

/-- At most 160 requests. -/
theorem Ledger.len_le (h : Ledger es F st tl sl) : es.length ≤ 160 := by
  have h1 := h.len
  have a := h.cnt 0 (by omega); have b := h.cnt 1 (by omega); have c := h.cnt 2 (by omega); have d := h.cnt 3 (by omega)
  simp only [sumN] at h1; omega

/-- The sum of the log is at most the number of requests. -/
theorem Ledger.sum_le (h : Ledger es F st tl sl) : logSum (dOf es) F ≤ 160 := by
  rw [logSum_eq _ es.length F h.nodup h.lt]
  have h1 : sumN es.length (fun i => if i ∈ F then dOf es i else 0) ≤ sumN es.length fun _ => 1 := by
    apply sumN_le; intro i hi
    have := (h.bnd i hi).2
    split <;> omega
  rw [sumN_const] at h1
  have := h.len_le; omega

/-- **The recorded numbers are small** (Go's `int` holds them). -/
theorem Ledger.small (h : Ledger es F st tl sl) :
    tl.1 ≤ 25600 ∧ tl.2.1 ≤ 25600 ∧ tl.2.2.1 ≤ 25600 ∧ tl.2.2.2.1 ≤ 25600 := by
  have hl := h.len_le
  have key : ∀ f : Nat → Int, (∀ i < es.length, f i ≤ 160) → sumN es.length f ≤ 25600 := by
    intro f hf
    have := sumN_le (g := fun _ => 160) hf
    rw [sumN_const] at this; omega
  have hu : ∀ t, sumN es.length (upOf t (dOf es) st) ≤ 25600 := fun t => key _ fun i hi => by
    have := h.bnd i hi; unfold upOf; split <;> omega
  have hd : ∀ t, sumN es.length (dnOf t (dOf es) st) ≤ 25600 := fun t => key _ fun i hi => by
    have := h.bnd i hi; unfold dnOf; split <;> omega
  have := h.up; have := h.mu; have := h.dn; have := h.md
  have := hu .ok; have := hu .bad; have := hd .ok; have := hd .bad
  omega

/-- **Client `c` makes a request** that would change the sum by `d`. -/
theorem Ledger.start (h : Ledger es F st tl sl) {c k : Nat} (hc : c < 4) (hs : sl c = (k, none)) (hk : k < 40)
    (g : Iris.GName) (d : Int) (hd : -160 ≤ d ∧ d ≤ 1) :
    Ledger (es ++ [(g, d)]) F (upd st es.length .fly) tl (upd sl c (k + 1, some es.length)) := by
  have hne : ∀ i < es.length, i ≠ es.length := fun i hi => by omega
  have hd' : dOf (es ++ [(g, d)]) es.length = d := by simp [dOf]
  have hoks : ∀ i ∈ tl.2.2.2.2, i < es.length := fun i hi => h.lt i (h.oks i hi)
  have hsum : ∀ (t : KSt) (up : Bool), t ≠ .fly →
      sumN (es ++ [(g, d)]).length ((if up then upOf else dnOf) t (dOf (es ++ [(g, d)])) (upd st es.length .fly)) =
        sumN es.length ((if up then upOf else dnOf) t (dOf es) st) := by
    intro t up ht
    rw [List.length_append]
    simp only [List.length_cons, List.length_nil, Nat.zero_add, sumN]
    have h0 : (if up then upOf else dnOf) t (dOf (es ++ [(g, d)])) (upd st es.length .fly) es.length = 0 := by
      cases up <;> simp [upOf, dnOf, upd_eq, Ne.symm ht]
    rw [h0, Int.add_zero]
    apply sumN_congr
    intro i hi
    cases up <;> simp [upOf, dnOf, upd_ne _ _ (hne i hi), dOf_append es _ hi]
  constructor
  · exact h.nodup
  · intro i hi; have := h.lt i hi; simp; omega
  · intro i hi; rw [upd_ne _ _ (hne i (h.lt i hi))]; exact h.no i hi
  · intro i hi
    by_cases hi' : i < es.length
    · rw [upd_ne _ _ (hne i hi')]; exact h.ok i hi'
    · have : i = es.length := by simp at hi; omega
      subst this
      rw [upd_eq]
      exact ⟨fun h => by (cases h), fun h' => absurd (hoks _ h') (by omega)⟩
  · exact h.oks
  · intro i hi hst
    by_cases hi' : i < es.length
    · rw [upd_ne _ _ (hne i hi')] at hst
      obtain ⟨c', hc', hs'⟩ := h.fly i hi' hst
      have : c' ≠ c := by rintro rfl; rw [hs] at hs'; cases hs'
      exact ⟨c', hc', by rw [upd_ne _ _ this]; exact hs'⟩
    · have : i = es.length := by simp at hi; omega
      subst this
      exact ⟨c, hc, by rw [upd_eq]⟩
  · intro c' hc' i hs'
    by_cases hcc : c' = c
    · subst hcc
      rw [upd_eq] at hs'
      cases hs'
      exact ⟨by simp, upd_eq _ _ _⟩
    · rw [upd_ne _ _ hcc] at hs'
      obtain ⟨h1, h2⟩ := h.slot c' hc' i hs'
      exact ⟨by simp; omega, by rw [upd_ne _ _ (hne i h1)]; exact h2⟩
  · intro a ha b hb i h1 h2
    by_cases hac : a = c <;> by_cases hbc : b = c
    · rw [hac, hbc]
    · subst hac
      rw [upd_eq] at h1; rw [upd_ne _ _ hbc] at h2
      cases h1; have := (h.slot b hb _ h2).1; omega
    · subst hbc
      rw [upd_eq] at h2; rw [upd_ne _ _ hac] at h1
      cases h2; have := (h.slot a ha _ h1).1; omega
    · rw [upd_ne _ _ hac] at h1; rw [upd_ne _ _ hbc] at h2
      exact h.inj a ha b hb i h1 h2
  · rw [sumN_update (f := fun c => ((sl c).1 : Int)) hc fun i _ hi => by rw [upd_ne _ _ hi], ← h.len, upd_eq, hs]
    simp; omega
  · intro c' hc'
    by_cases hcc : c' = c
    · subst hcc; rw [upd_eq]; exact hk
    · rw [upd_ne _ _ hcc]; exact h.cnt c' hc'
  · intro i hi
    by_cases hi' : i < es.length
    · rw [dOf_append es _ hi']; exact h.bnd i hi'
    · have : i = es.length := by simp at hi; omega
      subst this; rw [hd']; exact hd
  · rw [h.up]; exact (hsum .ok true (by decide)).symm
  · rw [h.mu]; exact (hsum .bad true (by decide)).symm
  · rw [h.dn]; exact (hsum .ok false (by decide)).symm
  · rw [h.md]; exact (hsum .bad false (by decide)).symm

/-- **A request takes effect**, if it has not and was not refused. -/
theorem Ledger.fire (h : Ledger es F st tl sl) {i : Nat} (hi : i < es.length) (hF : i ∉ F) (hno : st i ≠ .no) :
    Ledger es (F ++ [i]) st tl sl :=
  { h with
    nodup := by
      rw [List.nodup_append]
      refine ⟨h.nodup, by simp, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      exact hF (by rw [← hb, ← hab]; exact ha)
    lt := by
      intro j hj; rcases List.mem_append.1 hj with hj | hj
      · exact h.lt j hj
      · rw [List.mem_singleton.1 hj]; exact hi
    no := by
      intro j hj; rcases List.mem_append.1 hj with hj | hj
      · exact h.no j hj
      · rw [List.mem_singleton.1 hj]; exact hno
    oks := fun j hj => List.mem_append_left _ (h.oks j hj) }

theorem logSum_fire (δ : Nat → Int) (F : List Nat) (i : Nat) : logSum δ (F ++ [i]) = logSum δ F + δ i := by
  simp [logSum]

/-- What a client records of a request of change `d` that ended as `t` (`kubeTally.record`). -/
def recorded (t : KSt) (d : Int) (i : Nat) (tl : KTally) : KTally :=
  match t with
  | .ok => (tl.1 + d.toNat, tl.2.1, tl.2.2.1 + (-d).toNat, tl.2.2.2.1, i :: tl.2.2.2.2)
  | .bad => (tl.1, tl.2.1 + d.toNat, tl.2.2.1, tl.2.2.2.1 + (-d).toNat, tl.2.2.2.2)
  | _ => tl

/-- **Client `c`'s request ends** as `t`: applied, if it is logged; refused, if it is not (and never will be); or
failed. -/
theorem Ledger.finish (h : Ledger es F st tl sl) {c k i : Nat} (hc : c < 4) (hs : sl c = (k, some i)) (t : KSt)
    (ht : t ≠ .fly) (hok : t = .ok → i ∈ F) (hno : t = .no → i ∉ F) :
    Ledger es F (upd st i t) (recorded t (dOf es i) i tl) (upd sl c (k, none)) := by
  obtain ⟨hi, hst⟩ := h.slot c hc i (by rw [hs])
  have hsum : ∀ (t' : KSt) (up : Bool), t' ≠ .fly →
      sumN es.length ((if up then upOf else dnOf) t' (dOf es) (upd st i t)) =
        sumN es.length ((if up then upOf else dnOf) t' (dOf es) st) +
          (if up then upOf else dnOf) t' (dOf es) (upd st i t) i := by
    intro t' up ht'
    rw [sumN_update (f := (if up then upOf else dnOf) t' (dOf es) st) hi fun j _ hj => by
      cases up <;> simp [upOf, dnOf, upd_ne _ _ hj]]
    have h0 : (if up then upOf else dnOf) t' (dOf es) st i = 0 := by
      cases up <;> simp [upOf, dnOf, hst, Ne.symm ht']
    rw [h0]; omega
  have hni : i ∉ tl.2.2.2.2 := fun hm => by have := (h.ok i hi).2 hm; rw [hst] at this; cases this
  constructor
  · exact h.nodup
  · exact h.lt
  · intro j hj
    by_cases hji : j = i
    · subst hji; rw [upd_eq]; exact fun e => hno e hj
    · rw [upd_ne _ _ hji]; exact h.no j hj
  · intro j hj
    by_cases hji : j = i
    · subst hji; rw [upd_eq]
      cases t <;> simp_all [recorded]
    · rw [upd_ne _ _ hji, h.ok j hj]
      cases t <;> simp [recorded, hji]
  · intro j hj
    cases t with
    | ok =>
      rcases List.mem_cons.1 hj with rfl | hj
      · exact hok rfl
      · exact h.oks j hj
    | fly => exact h.oks j hj
    | no => exact h.oks j hj
    | bad => exact h.oks j hj
  · intro j hj hfl
    by_cases hji : j = i
    · subst hji; rw [upd_eq] at hfl; exact absurd hfl ht
    · rw [upd_ne _ _ hji] at hfl
      obtain ⟨c', hc', hs'⟩ := h.fly j hj hfl
      have : c' ≠ c := by rintro rfl; rw [hs] at hs'; cases hs'; exact hji rfl
      exact ⟨c', hc', by rw [upd_ne _ _ this]; exact hs'⟩
  · intro c' hc' j hs'
    by_cases hcc : c' = c
    · subst hcc; rw [upd_eq] at hs'; cases hs'
    · rw [upd_ne _ _ hcc] at hs'
      obtain ⟨h1, h2⟩ := h.slot c' hc' j hs'
      refine ⟨h1, ?_⟩
      have : j ≠ i := by rintro rfl; exact hcc (h.inj c' hc' c hc _ hs' (by rw [hs]))
      rw [upd_ne _ _ this]; exact h2
  · intro a ha b hb j h1 h2
    have hac : a ≠ c := by rintro rfl; rw [upd_eq] at h1; cases h1
    have hbc : b ≠ c := by rintro rfl; rw [upd_eq] at h2; cases h2
    rw [upd_ne _ _ hac] at h1; rw [upd_ne _ _ hbc] at h2
    exact h.inj a ha b hb j h1 h2
  · rw [h.len]; apply sumN_congr; intro c' _
    by_cases hcc : c' = c
    · subst hcc; rw [upd_eq, hs]
    · rw [upd_ne _ _ hcc]
  · intro c' hc'
    by_cases hcc : c' = c
    · subst hcc; rw [upd_eq]; have := h.cnt c' hc'; rw [hs] at this; exact this
    · rw [upd_ne _ _ hcc]; exact h.cnt c' hc'
  · exact h.bnd
  · have e := hsum .ok true (by decide)
    simp only [↓reduceIte] at e
    rw [e, ← h.up]
    cases t <;> simp only [recorded, upOf, upd_eq] <;> simp <;> split <;> omega
  · have e := hsum .bad true (by decide)
    simp only [↓reduceIte] at e
    rw [e, ← h.mu]
    cases t <;> simp only [recorded, upOf, upd_eq] <;> simp <;> split <;> omega
  · have e := hsum .ok false (by decide)
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    rw [e, ← h.dn]
    cases t <;> simp only [recorded, dnOf, upd_eq] <;> simp <;> split <;> omega
  · have e := hsum .bad false (by decide)
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    rw [e, ← h.md]
    cases t <;> simp only [recorded, dnOf, upd_eq] <;> simp <;> split <;> omega

/-- **`kubeCheck`'s bounds**, of any part `F1` of the log that holds every applied request, with none in flight. -/
theorem Ledger.bounds (h : Ledger es F st tl sl) (hn : ∀ c < 4, (sl c).2 = none) {F1 : List Nat}
    (hp : F1 <+: F) (hoks : ∀ i ∈ tl.2.2.2.2, i ∈ F1) :
    (tl.1 : Int) - tl.2.2.1 - tl.2.2.2.1 ≤ logSum (dOf es) F1 ∧
      logSum (dOf es) F1 ≤ (tl.1 : Int) + tl.2.1 - tl.2.2.1 := by
  have hs : ∀ i ∈ F1, i ∈ F := fun i hi => hp.subset hi
  rw [h.up, h.mu, h.dn, h.md]
  refine tally_bounds (hp.sublist.nodup h.nodup) (fun i hi => h.lt i (hs i hi)) ?_ ?_ (fun i hi => h.no i (hs i hi))
  · intro i hi hf
    obtain ⟨c, hc, hsl⟩ := h.fly i hi hf
    rw [hn c hc] at hsl; cases hsl
  · intro i hi hk; exact hoks i ((h.ok i hi).1 hk)

end ledger

end etcd_dist_client
end EtcdGrove
end Perennial
