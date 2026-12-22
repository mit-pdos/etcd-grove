/-
**The naming workload's updates and etcd's history** (#102 item 7, 2026-12-22), pure. The service's keys
(`nm/svc/<addr>`) are written by `naming.go`'s requests only, each one transaction: `nmUps p σ` is what those
transactions did in the state `σ`, one list of updates per revision that touched the service, in order. The
watch channel's events are those lists (`epEvs_ups`), and the service's key-values are what they leave
(`upMap_kvs`), so that every read of the workload is compared with one list. Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVPfxHist
public import Proof.go_etcd_io.etcd.client.v3.naming.resolver.ResDefs
public import Proof.go_etcd_io.etcd.client.v3.KeyOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchStep
public import Proof.strconv.FormatIntDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris client go_etcd_io.etcd.server.v3.etcdserver naming
open etcd_dist

variable [GooseExts]

/-- A change of the store, as the update a watch reports. -/
def chUp : mvcc.Change → EpUp
  | .put k v _ => ⟨false, k, addrOf v⟩
  | .del k => ⟨true, k, []⟩

theorem chUp_key (c : mvcc.Change) : (chUp c).key = c.key := by cases c <;> rfl

/-- **The updates of the keys under `p`** in the history of `σ`: one list per revision that has some. -/
def nmUps (p : GoString) (σ : KVState) : List (List EpUp) := (pfxChs p σ).map fun e => e.2.map chUp

/-! ## The events -/

theorem chUp_epUpOf (r : Nat) (hr : W64 (r : Int) ≠ W64 0) (b : List EtcdKv) (hc : mvcc.CrPos b) (c : mvcc.Change) :
    epUpOf (mvcc.evOfKv r (v3rpc.chKv (W64 (r : Int)) b c)) = chUp c := by
  cases c with
  | del k =>
    have h0 : (v3rpc.chKv (W64 (r : Int)) b (.del k)).createRev = W64 0 := rfl
    unfold mvcc.evOfKv
    rw [if_pos h0]
    rfl
  | put k val l =>
    have hne : (txn.putNv (W64 (r : Int)) k val l b).createRev ≠ W64 0 := by
      unfold txn.putNv
      cases hf : b.find? (fun v => decide (v.key = k)) with
      | none => exact hr
      | some old => exact hc old (List.mem_of_find?_eq_some hf)
    have hv : (txn.putNv (W64 (r : Int)) k val l b).value = val := by
      unfold txn.putNv; split <;> rfl
    have he : mvcc.evOfKv r (v3rpc.chKv (W64 (r : Int)) b (.put k val l)) =
        ⟨false, txn.putNv (W64 (r : Int)) k val l b, none⟩ := by
      unfold mvcc.evOfKv
      exact if_neg hne
    rw [he]
    simp only [epUpOf, Bool.false_eq_true, ↓reduceIte, hv, txn.putNv_key, chUp]

/-- **The events of a revision are its changes.** -/
theorem evsOfRevM_ups (r : Nat) (hr : W64 (r : Int) ≠ W64 0) : ∀ (cs : List mvcc.Change) (b : List EtcdKv),
    b.Pairwise etcdKvLess → mvcc.CrPos b → (mvcc.evsOfRevM r b cs).map epUpOf = cs.map chUp
  | [], b, _, _ => by unfold mvcc.evsOfRevM; rfl
  | c :: cs, b, hb, hc => by
    rw [v3rpc.evsOfRevM_cons r b hb c cs, List.map_cons, chUp_epUpOf r hr b hc c,
      evsOfRevM_ups r hr cs _ (mvcc.applyChange_sorted hb _ c) (hc.applyChange _ hr c), List.map_cons]

/-- `nmUps`, over the changes. -/
theorem nmUps_flatten (p : GoString) : ∀ (n : Nat) (l : List (List mvcc.Change)),
    ((chsFrom p n l).map fun e => e.2.map chUp).flatten = (l.map fun cs => (pfxOf p cs).map chUp).flatten
  | _, [] => rfl
  | n, cs :: l => by
    simp only [chsFrom, List.map_append, List.flatten_append, nmUps_flatten p (n + 1) l, List.map_cons,
      List.flatten_cons]
    congr 1
    split
    · rename_i h; simp [h]
    · simp

theorem filter_epUpOf (p : GoString) (evs : List mvcc.EvM) :
    (evs.filter fun ev => decide (p <+: ev.kv.key)).map epUpOf =
      (evs.map epUpOf).filter fun u => decide (p <+: u.key) := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro ev _
  simp only [Function.comp, epUpOf]
  split <;> rfl

theorem filter_chUp (p : GoString) (cs : List mvcc.Change) :
    (cs.map chUp).filter (fun u => decide (p <+: u.key)) = (pfxOf p cs).map chUp := by
  rw [List.filter_map]
  unfold pfxOf
  congr 1
  apply List.filter_congr
  intro c _
  simp only [Function.comp, chUp_key]

/-- The store's key-values were all created at some revision. -/
theorem runFrom_crPos (r0 : Nat) : ∀ (l : List (List mvcc.Change)) {s : List EtcdKv}, mvcc.CrPos s →
    r0 + l.length < 2 ^ 63 → mvcc.CrPos (runFrom r0 s l) := by
  intro l
  induction l generalizing r0 with
  | nil => intro s hs _; exact hs
  | cons cs l ih =>
    intro s hs hl
    simp only [List.length_cons] at hl
    refine ih (r0 + 1) (hs.applyChanges _ cs (Or.inr ?_)) (by omega)
    intro h
    have := mvcc.W64_inj_of_lt (a := r0 + 1) (b := 0) (by omega) (by omega) h
    omega

/-- **The service's events in `[lo, hi)`, as updates, are those of the changes there.** -/
theorem epEvs_ups (target : GoString) (σ : KVState) (hc : σ.compacted = 0) (hb : mvcc.CrPos σ.base.kvs)
    (hr : σ.rev < 2 ^ 63) (lo hi : Nat) (hlo : 0 < lo) (hhi : hi ≤ σ.rev + 1) :
    (epEvs target σ lo hi).map epUpOf =
      (((σ.changes.drop (lo - 1)).take (hi - lo)).map fun cs => (pfxOf (epDir target) cs).map chUp).flatten := by
  unfold epEvs
  rw [filter_epUpOf, List.map_flatten, List.filter_flatten]
  congr 1
  rw [List.map_map, List.map_map]
  have hlen : σ.rev = σ.changes.length := by unfold KVState.rev; omega
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  by_cases hi' : i < hi - lo
  · have hlt : lo - 1 + i < σ.changes.length := by omega
    rw [List.getElem?_range' hi', List.getElem?_take_of_lt hi', List.getElem?_drop, List.getElem?_eq_getElem hlt]
    simp only [Option.map_some, Function.comp, Nat.one_mul]
    congr 1
    have hch : σ.changesAt (lo + i) = σ.changes[lo - 1 + i] := by
      unfold KVState.changesAt
      rw [if_neg (by omega), show lo + i - σ.compacted - 1 = lo - 1 + i by omega, List.getElem?_eq_getElem hlt]
      rfl
    unfold KVState.revEvents
    rw [hch, evsOfRevM_ups _ _ _ _ (KVStore.kvs_sorted _), filter_chUp]
    · rw [KVState.at_kvs σ _ (by omega)]
      refine runFrom_crPos _ _ hb ?_
      simp only [List.length_take]; omega
    · intro h
      have := mvcc.W64_inj_of_lt (a := lo + i) (b := 0) (by omega) (by omega) h
      omega
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    rfl

/-! ## The key-values -/

theorem upMap_append (us vs : List EpUp) : upMap (us ++ vs) = vs.foldl upApply (upMap us) := by
  simp [upMap]

/-- One change under `p`, on the registrations and on the store. -/
theorem applyChange_up (r : w64) {s : List EtcdKv} (hs : s.Pairwise etcdKvLess) (m : GMap GoString EpUp)
    (k : GoString) (c : mvcc.Change) (h : m !! k = (mvcc.findKey k s).map epUpKv) :
    upApply m (chUp c) !! k = (mvcc.findKey k (mvcc.applyChange r s c)).map epUpKv := by
  cases c with
  | del k' =>
    simp only [upApply, chUp, ↓reduceIte, mvcc.applyChange, mvcc.findKey_filter_ne]
    by_cases hk : k' = k
    · subst hk; simp
    · rw [GMap.lookup_delete_ne _ hk, h, if_neg hk]
  | put k' v l =>
    simp only [upApply, chUp, Bool.false_eq_true, ↓reduceIte, mvcc.applyChange]
    by_cases hk : k' = k
    · subst hk
      rw [GMap.lookup_insert_eq, mvcc.findKey_putKv_self_eq hs]
      cases hf : mvcc.findKey k' s with
      | none => rfl
      | some old =>
        have hko : old.key = k' := by simpa using List.find?_some hf
        simp [epUpKv, hko]
    · rw [GMap.lookup_insert_ne _ _ hk, h, mvcc.findKey_putKv_other hs r k k' v l hk]

theorem applyChanges_up (r : w64) (p k : GoString) (hk : p <+: k) : ∀ (cs : List mvcc.Change) {s : List EtcdKv}
    (_ : s.Pairwise etcdKvLess) (m : GMap GoString EpUp), m !! k = (mvcc.findKey k s).map epUpKv →
    ((pfxOf p cs).map chUp).foldl upApply m !! k = (mvcc.findKey k (mvcc.applyChanges r s cs)).map epUpKv
  | [], s, _, m, h => h
  | c :: cs, s, hs, m, h => by
    have hs' := mvcc.applyChange_sorted hs r c
    unfold pfxOf at *
    rw [List.filter_cons]
    by_cases hp : p <+: c.key
    · simp only [hp, decide_true, ↓reduceIte, List.map_cons, List.foldl_cons]
      exact applyChanges_up r p k hk cs hs' _ (applyChange_up r hs m k c h)
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine applyChanges_up r p k hk cs hs' _ ?_
      have hne : c.key ≠ k := fun e => hp (e ▸ hk)
      rw [h]
      cases c with
      | del k' => simp only [mvcc.applyChange, mvcc.findKey_filter_ne]; rw [if_neg (show ¬ k' = k from hne)]
      | put k' v l => simp only [mvcc.applyChange]; rw [mvcc.findKey_putKv_other hs r k k' v l hne]

theorem runFrom_up (p k : GoString) (hk : p <+: k) : ∀ (l : List (List mvcc.Change)) (r0 : Nat) {s : List EtcdKv}
    (_ : s.Pairwise etcdKvLess) (m : GMap GoString EpUp), m !! k = (mvcc.findKey k s).map epUpKv →
    ((l.map fun cs => (pfxOf p cs).map chUp).flatten).foldl upApply m !! k =
      (mvcc.findKey k (runFrom r0 s l)).map epUpKv
  | [], _, _, _, _, h => h
  | cs :: l, r0, s, hs, m, h => by
    simp only [List.map_cons, List.flatten_cons, List.foldl_append, runFrom]
    exact runFrom_up p k hk l (r0 + 1) (mvcc.applyChanges_sorted _ cs hs) _ (applyChanges_up _ p k hk cs hs m h)

/-- **The service's key-values are what its updates leave**: from a state with none, at every state. -/
theorem upMap_kvs (p : GoString) (σ : KVState) (hb : σ.base.kvs = []) (k : GoString) (hk : p <+: k) :
    upMap (nmUps p σ).flatten !! k = (mvcc.findKey k σ.kvs).map epUpKv := by
  unfold nmUps pfxChs upMap
  rw [nmUps_flatten, KVState.kvs_eq]
  refine runFrom_up p k hk _ _ (KVStore.kvs_sorted _) ∅ ?_
  rw [hb]
  simp [mvcc.findKey]

/-! ## The workload's updates -/

/-- The service's directory (`namingTarget + "/"`). -/
abbrev nmDir : GoString := epDir go!"nm/svc"

/-- The addresses the workload registers: `a<i>`, `b<i>`, `last`. -/
inductive NmAd where
  | a (i : Fin 20)
  | b (i : Fin 20)
  | last
  deriving DecidableEq

def NmAd.str : NmAd → GoString
  | .a i => go!"a" ++ fmtInt (W64 (i.val : Int)) (W64 10)
  | .b i => go!"b" ++ fmtInt (W64 (i.val : Int)) (W64 10)
  | .last => go!"last"

theorem nmItoa_inj : ∀ i j : Fin 20, fmtInt (W64 (i.val : Int)) (W64 10) = fmtInt (W64 (j.val : Int)) (W64 10) → i = j := by
  decide +kernel

theorem NmAd.str_inj {x y : NmAd} (h : x.str = y.str) : x = y := by
  cases x <;> cases y <;> simp only [NmAd.str, List.singleton_append, List.cons.injEq] at h
  all_goals first
    | rfl
    | (exact absurd h.1 (by decide))
    | (rw [nmItoa_inj _ _ h.2])

theorem NmAd.str_ascii (x : NmAd) : asciiStr x.str := by
  cases x with
  | a i => revert i; unfold asciiStr; decide +kernel
  | b i => revert i; unfold asciiStr; decide +kernel
  | last => unfold asciiStr; decide +kernel

/-- The key of a registration. -/
def nmKey (x : NmAd) : GoString := nmDir ++ x.str

theorem nmKey_inj {x y : NmAd} (h : nmKey x = nmKey y) : x = y := NmAd.str_inj (List.append_cancel_left h)

/-- **The workload's updates**: round `i`'s registration, replacement and removal, and the last registration. -/
inductive NmId where
  | add (i : Fin 20)
  | repl (i : Fin 20)
  | del (i : Fin 20)
  | last
  deriving DecidableEq

/-- The addresses an update removes, and those it then registers. -/
def NmId.dels : NmId → List NmAd
  | .repl i => [.a i]
  | .del i => [.b i]
  | _ => []
def NmId.adds : NmId → List NmAd
  | .add i => [.a i]
  | .repl i => [.b i]
  | .last => [.last]
  | .del _ => []

def nmAddUp (x : NmAd) : EpUp := ⟨false, nmKey x, x.str⟩
def nmDelUp (x : NmAd) : EpUp := ⟨true, nmKey x, []⟩

/-- The update as the watch reports it. -/
def NmId.ups (d : NmId) : List EpUp := d.dels.map nmDelUp ++ d.adds.map nmAddUp

/-- The update whose success an update follows: the registration it removes. -/
def NmId.pre : NmId → List NmId
  | .repl i => [.add i]
  | .del i => [.repl i]
  | _ => []

/-- Induction over a list from its end. -/
theorem nmList_snoc_ind {α : Type _} {P : List α → Prop} (h0 : P []) (hs : ∀ A m, P A → P (A ++ [m])) :
    ∀ A, P A := by
  intro A
  rw [← List.reverse_reverse A]
  induction A.reverse with
  | nil => exact h0
  | cons m B ih => rw [List.reverse_cons]; exact hs _ _ ih

/-- **The endpoints left by the updates `is`** (`namingHistory`'s step). -/
def nmLive (is : List NmId) : List NmAd := is.foldl (fun l d => l.filter (fun x => decide (x ∉ d.dels)) ++ d.adds) []

theorem nmLive_snoc (is : List NmId) (d : NmId) :
    nmLive (is ++ [d]) = (nmLive is).filter (fun x => decide (x ∉ d.dels)) ++ d.adds := by
  simp [nmLive]

/-- **An order the workload's updates can take effect in**: each once, after the registration it removes. -/
def NmSeq (is : List NmId) : Prop :=
  ∀ n d, is[n]? = some d → d ∉ is.take n ∧ ∀ e ∈ d.pre, e ∈ is.take n

theorem NmSeq.take {is : List NmId} (h : NmSeq is) (k : Nat) : NmSeq (is.take k) := by
  intro n d hd
  have hn : n < k := by
    have := (List.getElem?_eq_some_iff.1 hd).1
    simp only [List.length_take] at this; omega
  rw [List.getElem?_take_of_lt hn] at hd
  rw [List.take_take, Nat.min_eq_left (by omega)]
  exact h n d hd

theorem NmSeq.snoc {is : List NmId} {d : NmId} (h : NmSeq is) (hd : d ∉ is) (hp : ∀ e ∈ d.pre, e ∈ is) :
    NmSeq (is ++ [d]) := by
  intro n e he
  by_cases hn : n < is.length
  · rw [List.getElem?_append_left hn] at he
    rw [List.take_append_of_le_length (by omega)]
    exact h n e he
  · rw [List.getElem?_append_right (by omega)] at he
    have hz : n - is.length = 0 := by
      by_cases h0 : n - is.length = 0
      · exact h0
      · rw [List.getElem?_eq_none (by simp; omega)] at he; simp at he
    rw [hz] at he
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he
    subst he
    rw [show n = is.length by omega, List.take_left' rfl]
    exact ⟨hd, hp⟩

theorem NmSeq.of_snoc {is : List NmId} {d : NmId} (h : NmSeq (is ++ [d])) :
    NmSeq is ∧ d ∉ is ∧ ∀ e ∈ d.pre, e ∈ is := by
  have h1 := h.take is.length
  rw [List.take_left' rfl] at h1
  have h2 := h is.length d (by simp)
  rw [List.take_left' rfl] at h2
  exact ⟨h1, h2⟩

theorem NmSeq.nodup {is : List NmId} (h : NmSeq is) : is.Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij he
  obtain ⟨d, hd⟩ : ∃ d, is[j]? = some d := ⟨_, List.getElem?_eq_getElem hj⟩
  apply (h j d hd).1
  rw [List.mem_iff_getElem?]
  exact ⟨i, by rw [List.getElem?_take_of_lt hij, ← hd, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, he]⟩

/-- The update that registers an address, and the one that removes it. -/
def NmAd.adder : NmAd → NmId
  | .a i => .add i
  | .b i => .repl i
  | .last => .last
def NmAd.deleter : NmAd → Option NmId
  | .a i => some (.repl i)
  | .b i => some (.del i)
  | .last => none

theorem mem_adds {x : NmAd} {d : NmId} : x ∈ d.adds ↔ d = x.adder := by
  cases x <;> cases d <;> simp [NmId.adds, NmAd.adder, eq_comm]

theorem mem_dels {x : NmAd} {d : NmId} : x ∈ d.dels ↔ x.deleter = some d := by
  cases x <;> cases d <;> simp [NmId.dels, NmAd.deleter]

theorem deleter_pre {x : NmAd} {d : NmId} (h : x.deleter = some d) : x.adder ∈ d.pre := by
  cases x <;> simp only [NmAd.deleter, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [NmId.pre, NmAd.adder]

/-- **An address is live when its registration has taken effect and its removal has not.** -/
theorem mem_nmLive : ∀ is : List NmId, NmSeq is → ∀ x : NmAd,
    x ∈ nmLive is ↔ x.adder ∈ is ∧ ∀ d, x.deleter = some d → d ∉ is := by
  refine nmList_snoc_ind ?_ ?_
  · intro _ x; simp [nmLive]
  · intro is e ih
    intro h x
    obtain ⟨h1, h2, h3⟩ := h.of_snoc
    rw [nmLive_snoc, List.mem_append, List.mem_filter, ih h1, mem_adds, decide_eq_true_eq, mem_dels]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨⟨ha, hd⟩, hn⟩ | rfl)
      · refine ⟨Or.inl ha, fun d hx => ?_⟩
        rintro (hm | rfl)
        · exact hd d hx hm
        · exact hn hx
      · refine ⟨Or.inr rfl, fun d hx => ?_⟩
        have hp := deleter_pre hx
        rintro (hm | rfl)
        · -- the removal came before its registration
          obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hm
          exact h2 (List.mem_of_mem_take ((h1 n d hn).2 _ hp))
        · exact h2 (h3 _ hp)
    · rintro ⟨ha | ha, hd⟩
      · exact Or.inl ⟨⟨ha, fun d hx hm => hd d hx (Or.inl hm)⟩, fun hx => hd e hx (Or.inr rfl)⟩
      · exact Or.inr ha.symm

theorem nmLive_nodup : ∀ is : List NmId, NmSeq is → (nmLive is).Nodup := by
  refine nmList_snoc_ind ?_ ?_
  · intro _; simp [nmLive]
  · intro is e ih
    intro h
    obtain ⟨h1, h2, h3⟩ := h.of_snoc
    rw [nmLive_snoc, List.nodup_append]
    refine ⟨(ih h1).filter _, ?_, ?_⟩
    · cases e <;> simp [NmId.adds]
    · intro x hx y hy hxy
      subst hxy
      have := (mem_nmLive is h1 x).1 (List.mem_filter.1 hx).1
      rw [mem_adds.1 hy] at h2
      exact h2 this.1

/-- **The map the updates leave is the live registrations.** -/
theorem upMap_nmLive : ∀ (is : List NmId) (k : GoString) (u : EpUp),
    upMap (is.map NmId.ups).flatten !! k = some u ↔ ∃ x ∈ nmLive is, u = nmAddUp x ∧ k = nmKey x := by
  have hadd : ∀ (m : GMap GoString EpUp) (l : List NmAd) (x : NmAd),
      (∀ k u, m !! k = some u ↔ ∃ y ∈ l, u = nmAddUp y ∧ k = nmKey y) →
      ∀ k u, upApply m (nmAddUp x) !! k = some u ↔ ∃ y ∈ l ++ [x], u = nmAddUp y ∧ k = nmKey y := by
    intro m l x h k u
    simp only [upApply, nmAddUp, Bool.false_eq_true, ↓reduceIte]
    by_cases hk : nmKey x = k
    · subst hk
      rw [GMap.lookup_insert_eq]
      constructor
      · intro hu; exact ⟨x, by simp, (Option.some.inj hu).symm, rfl⟩
      · rintro ⟨y, -, hu, hy⟩
        rw [nmKey_inj hy, hu]
    · rw [GMap.lookup_insert_ne _ _ hk, h]
      constructor
      · rintro ⟨y, hy, hu, hy'⟩; exact ⟨y, List.mem_append_left _ hy, hu, hy'⟩
      · rintro ⟨y, hy, hu, hy'⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact ⟨y, hy, hu, hy'⟩
        · rw [List.mem_singleton] at hy; subst hy; exact absurd hy'.symm hk
  have hdel : ∀ (m : GMap GoString EpUp) (l : List NmAd) (x : NmAd),
      (∀ k u, m !! k = some u ↔ ∃ y ∈ l, u = nmAddUp y ∧ k = nmKey y) →
      ∀ k u, upApply m (nmDelUp x) !! k = some u ↔
        ∃ y ∈ l.filter (fun y => decide (y ∉ [x])), u = nmAddUp y ∧ k = nmKey y := by
    intro m l x h k u
    simp only [upApply, nmDelUp, ↓reduceIte]
    by_cases hk : nmKey x = k
    · subst hk
      rw [GMap.lookup_delete_eq]
      constructor
      · intro hu; simp at hu
      · rintro ⟨y, hy, hu, hy'⟩
        have := nmKey_inj hy'
        subst this
        simp at hy
    · rw [GMap.lookup_delete_ne _ hk, h]
      constructor
      · rintro ⟨y, hy, hu, hy'⟩
        refine ⟨y, List.mem_filter.2 ⟨hy, ?_⟩, hu, hy'⟩
        simp only [List.mem_singleton, decide_eq_true_eq]
        intro e; subst e; exact hk hy'.symm
      · rintro ⟨y, hy, hu, hy'⟩; exact ⟨y, (List.mem_filter.1 hy).1, hu, hy'⟩
  refine nmList_snoc_ind ?_ ?_
  · intro k u; simp [upMap, nmLive]
  · intro is e ih
    rw [List.map_append, List.flatten_append, upMap_append, nmLive_snoc]
    cases e with
    | add i =>
      have := hadd _ _ (.a i) ih
      simpa [NmId.ups, NmId.dels, NmId.adds] using this
    | repl i =>
      have := hadd _ _ (.b i) (hdel _ _ (.a i) ih)
      simpa [NmId.ups, NmId.dels, NmId.adds] using this
    | del i =>
      have := hdel _ _ (.b i) ih
      simpa [NmId.ups, NmId.dels, NmId.adds] using this
    | last =>
      have := hadd _ _ .last ih
      simpa [NmId.ups, NmId.dels, NmId.adds] using this

end etcd_dist_client
end EtcdGrove
end Perennial
