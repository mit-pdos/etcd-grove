/-
**The states of a KV written only from a fixed table** (pure; discovery, 2026-12-28): the discovery service's KV, which is written by
the machine that stores the cluster's size and by the members that register, each its own pair, any number of times. Every such state
obeys the law of the discovery data (`v3discovery.DiscLaw`, `discLaw_of_puts`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Reg
public import Proof.go_etcd_io.etcd.client.v3.KeyOps

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace disc

open go_etcd_io.etcd.server.v3.etcdserver client

/-- **Each revision of the log `L` writes one pair of the table `W`**, with no lease (or nothing, as revision 0 and the revision a
cluster starts at). -/
def PutsOf (W : List (GoString × GoString)) (L : mvcc.Log) : Prop :=
  L[0]? = some [] ∧ ∀ cs ∈ L, cs = [] ∨ ∃ p ∈ W, cs = [mvcc.Change.put p.1 p.2 (W64 0)]

/-- What a store at the revision `n` holds: pairs of the table, each created at a revision of its own up to `n`. -/
structure StOk (W : List (GoString × GoString)) (n : Nat) (s : List EtcdKv) : Prop where
  mem : ∀ v ∈ s, (v.key, v.value) ∈ W
  rev : ∀ v ∈ s, sint.Z v.createRev ≤ n
  inj : ∀ v ∈ s, ∀ w ∈ s, v.createRev = w.createRev → v.key = w.key

variable [GooseExts]

omit [GooseExts] in
theorem PutsOf.prefix {W : List (GoString × GoString)} {l L : mvcc.Log} (hp : l <+: L) (hne : l ≠ []) (h : PutsOf W L) :
    PutsOf W l := by
  refine ⟨?_, fun cs hcs => h.2 cs (hp.subset hcs)⟩
  obtain ⟨t, rfl⟩ := hp
  obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  simpa using h.1

omit [GooseExts] in
theorem PutsOf.snoc {W : List (GoString × GoString)} {L : mvcc.Log} (h : PutsOf W L) {p : GoString × GoString} (hp : p ∈ W) :
    PutsOf W (L ++ [[mvcc.Change.put p.1 p.2 (W64 0)]]) := by
  refine ⟨?_, fun cs hcs => ?_⟩
  · have h0 := h.1
    cases L with
    | nil => simp at h0
    | cons c L => simpa using h0
  · rcases List.mem_append.1 hcs with hcs | hcs
    · exact h.2 cs hcs
    · exact Or.inr ⟨p, hp, by simpa using hcs⟩

/-- What a put leaves in the store: its own pair, created now or as before, and the others. -/
theorem mem_put {s : List EtcdKv} (hs : s.Pairwise etcdKvLess) {r : w64} {k v : GoString} {l : w64} {x : EtcdKv}
    (hx : x ∈ putKv r k v l s) : (x.key ≠ k ∧ x ∈ s) ∨
      (x.key = k ∧ x.value = v ∧ ((x.createRev = r ∧ mvcc.findKey k s = none) ∨ ∃ w ∈ s, w.key = k ∧ x.createRev = w.createRev)) := by
  have hf := (mvcc.findKey_iff_sorted (mvcc.putKv_sorted hs r k v l) x.key x).2 ⟨hx, rfl⟩
  by_cases hk : x.key = k
  · right
    rw [hk, mvcc.findKey_putKv_self_eq hs] at hf
    cases ho : mvcc.findKey k s with
    | none =>
      rw [ho] at hf
      cases hf
      exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    | some old =>
      rw [ho] at hf
      obtain ⟨hm, hok⟩ := (mvcc.findKey_iff_sorted hs k old).1 ho
      cases hf
      exact ⟨hok, rfl, Or.inr ⟨old, hm, hok, rfl⟩⟩
  · left
    rw [mvcc.findKey_putKv_other hs r x.key k v l (Ne.symm hk)] at hf
    exact ⟨hk, ((mvcc.findKey_iff_sorted hs x.key x).1 hf).1⟩

/-- A put keeps every key's creation. -/
theorem put_keep {s : List EtcdKv} (hs : s.Pairwise etcdKvLess) (r : w64) (k v : GoString) (l : w64) {x : EtcdKv} (hx : x ∈ s) :
    ∃ y ∈ putKv r k v l s, y.key = x.key ∧ y.createRev = x.createRev := by
  have hf := (mvcc.findKey_iff_sorted hs x.key x).2 ⟨hx, rfl⟩
  by_cases hk : x.key = k
  · have h2 := mvcc.findKey_putKv_self_eq hs r k v l
    rw [← hk, hf] at h2
    rw [← hk]
    exact ⟨_, mvcc.findKey_mem h2, rfl, rfl⟩
  · have h2 := mvcc.findKey_putKv_other hs r x.key k v l (Ne.symm hk)
    rw [hf] at h2
    exact ⟨x, mvcc.findKey_mem h2, rfl, rfl⟩

/-- **The store at each revision of such a log.** -/
theorem PutsOf.stOk {W : List (GoString × GoString)} {L : mvcc.Log} (h : PutsOf W L) (hl : L.length < 2 ^ 63) :
    ∀ n : Nat, n < L.length → StOk W n (mvcc.stateAt L n) := by
  intro n
  induction n with
  | zero =>
    intro _
    have h0 := h.1
    have he : mvcc.stateAt L 0 = [] := by
      cases L with
      | nil => simp at h0
      | cons c L =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
        subst h0
        simp [mvcc.stateAt, mvcc.stateAfter, mvcc.applyChanges]
    rw [he]
    exact ⟨by simp, by simp, by simp⟩
  | succ n ih =>
    intro hn
    have hi := ih (by omega)
    have hs := mvcc.stateAt_sorted L n
    rw [txn.stateAt_succ L n hn]
    rcases h.2 _ (List.getElem_mem hn) with he | ⟨p, hp, he⟩
    · rw [he]
      exact ⟨hi.mem, fun v hv => by have := hi.rev v hv; push_cast; omega, hi.inj⟩
    rw [he]
    have hr : sint.Z (W64 ((n + 1 : Nat) : Int)) = ((n + 1 : Nat) : Int) := by word
    have hnew : ∀ v ∈ mvcc.stateAt L n, v.createRev ≠ W64 ((n + 1 : Nat) : Int) := by
      intro v hv hc
      have := hi.rev v hv
      rw [hc, hr] at this
      omega
    refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv w hw hc => ?_⟩
    · rcases mem_put hs hv with ⟨-, h1⟩ | ⟨h1, h2, -⟩
      · exact hi.mem v h1
      · rw [h1, h2]; exact hp
    · rcases mem_put hs hv with ⟨-, h1⟩ | ⟨-, -, ⟨h1, -⟩ | ⟨w, hw, -, h1⟩⟩
      · have := hi.rev v h1; push_cast; omega
      · rw [h1, hr]; exact Int.le_refl _
      · rw [h1]; have := hi.rev w hw; push_cast; omega
    · rcases mem_put hs hv with ⟨-, h1⟩ | ⟨h1, -, ⟨a, -⟩ | ⟨v', hv', a, b⟩⟩ <;>
        rcases mem_put hs hw with ⟨-, h2⟩ | ⟨h2, -, ⟨a', -⟩ | ⟨w', hw', a', b'⟩⟩
      · exact hi.inj v h1 w h2 hc
      · exact absurd (hc.trans a') (hnew v h1)
      · rw [hi.inj v h1 w' hw' (hc.trans b'), a', h2]
      · exact absurd (hc.symm.trans a) (hnew w h2)
      · rw [h1, h2]
      · rw [h1, h2]
      · rw [← hi.inj v' hv' w h2 (b.symm.trans hc), a, h1]
      · rw [h1, h2]
      · rw [h1, h2]

/-- **A key-value once in the store stays in it**, its value the table's. -/
theorem PutsOf.keep {W : List (GoString × GoString)} {L : mvcc.Log} (h : PutsOf W L) (r r' : Nat) (hr : r ≤ r') (hl : r' < L.length)
    {v : EtcdKv} (hv : v ∈ mvcc.stateAt L r) : ∃ w ∈ mvcc.stateAt L r', w.key = v.key ∧ w.createRev = v.createRev := by
  induction hr with
  | refl => exact ⟨v, hv, rfl, rfl⟩
  | @step n hn ih =>
    obtain ⟨w, hw, h1, h2⟩ := ih (by omega)
    rw [txn.stateAt_succ L n hl]
    rcases h.2 _ (List.getElem_mem hl) with he | ⟨p, -, he⟩
    · rw [he]; exact ⟨w, hw, h1, h2⟩
    · rw [he]
      obtain ⟨y, hy, a, b⟩ := put_keep (mvcc.stateAt_sorted L n) (W64 ((n + 1 : Nat) : Int)) p.1 p.2 (W64 0) hw
      exact ⟨y, hy, a.trans h1, b.trans h2⟩

/-- **The table of a discovery cluster**: `tok`'s registrations and its size `size`. -/
structure TableOk (tok : GoString) (size : w64) (W : List (GoString × GoString)) : Prop where
  func : ∀ p ∈ W, ∀ q ∈ W, p.1 = q.1 → p.2 = q.2
  short : ∀ p ∈ W, p.1.length ≤ etcdKeyMax ∧ p.2.length ≤ etcdKeyMax
  reg : ∀ p ∈ W, v3discovery.memberPfx tok <+: p.1 →
    _root_.Perennial.strings.trimSpace p.1 = p.1 ∧ _root_.Perennial.strings.trimSpace p.2 = p.2 ∧ v3discovery.regValOk p.2
  pos : 0 < sint.Z size ∧ sint.Z size < 2 ^ 31
  size : ∀ p ∈ W, p.1 = v3discovery.sizeKey tok → p.2 = fmtInt size (W64 10)

theorem PutsOf.logOk {W : List (GoString × GoString)} {L : mvcc.Log} (h : PutsOf W L) (hl : L.length ≤ 2 ^ 62)
    (hs : ∀ p ∈ W, p.1.length ≤ etcdKeyMax ∧ p.2.length ≤ etcdKeyMax) (lt : LeaseTable) :
    kvLogOk (kvStateOf L lt) ∧ txn.NoDupKeysPerRev L := by
  have h1 : ∀ cs ∈ L, cs.length ≤ 1 := by
    intro cs hcs
    rcases h.2 cs hcs with rfl | ⟨p, -, rfl⟩ <;> simp
  refine ⟨kvLogOk_of L ⟨fun _ => h.1, ?_⟩ ?_ (by omega) (by rintro rfl; simp [PutsOf] at h) ?_, ?_⟩
  · intro r cs i k hr hd
    rcases h.2 cs (List.mem_of_getElem? hr) with rfl | ⟨p, -, rfl⟩
    · simp at hd
    · cases i <;> simp at hd
  · unfold txn.LogSmall txn.logChanges
    refine Nat.le_trans ?_ hl
    clear hl h
    induction L with
    | nil => simp
    | cons c L ih =>
      have := h1 c (by simp)
      have := ih fun cs hcs => h1 cs (List.mem_cons_of_mem _ hcs)
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  · intro cs hcs k v l hk
    rcases h.2 cs hcs with rfl | ⟨p, hp, rfl⟩
    · simp at hk
    · simp only [List.mem_singleton, mvcc.Change.put.injEq] at hk
      rw [hk.1, hk.2.1]; exact hs p hp
  · intro cs hcs
    rcases h.2 cs hcs with rfl | ⟨p, -, rfl⟩ <;> simp

/-- **Every state of a KV written only from a discovery cluster's table obeys the law of its data.** -/
theorem discLaw_of_puts {tok : GoString} {size : w64} {W : List (GoString × GoString)} (hW : TableOk tok size W)
    {L : mvcc.Log} (h : PutsOf W L) (hl : L.length ≤ 2 ^ 62) (lt : LeaseTable) :
    v3discovery.DiscLaw tok size (kvStateOf L lt) := by
  obtain ⟨hok, hnd⟩ := h.logOk hl hW.short lt
  have hlog : (kvStateOf L lt).log = L := kvStateOf_log L h.1
  have hrev : (kvStateOf L lt).rev + 1 = L.length := by
    have := (kvLogOk_log hok).2.2.2; rw [hlog] at this; exact this.symm
  have hat : ∀ r, r ≤ (kvStateOf L lt).rev → ((kvStateOf L lt).at r).kvs = mvcc.stateAt L r := by
    intro r hr; have := v3discovery.at_kvs_log hok hr; rwa [hlog] at this
  have hst : ∀ r, r ≤ (kvStateOf L lt).rev → StOk W r (mvcc.stateAt L r) := fun r hr => h.stOk (by omega) r (by omega)
  have hreg : ∀ m, v3discovery.Reg tok (kvStateOf L lt) (kvStateOf L lt).rev m →
      (m.peerRegKey', m.peerURLsMap') ∈ W ∧ v3discovery.memberPfx tok <+: m.peerRegKey' := by
    rintro m ⟨v, hv, hp, rfl⟩
    rw [hat _ (Nat.le_refl _)] at hv
    exact ⟨(hst _ (Nat.le_refl _)).mem v hv, hp⟩
  refine ⟨hok, by rw [hlog]; exact hnd, ?_, ?_, ?_, ?_, hW.pos.1, hW.pos.2, ?_⟩
  · rintro r r' m hr hr' ⟨v, hv, hp, rfl⟩
    rw [hat r (by omega)] at hv
    obtain ⟨w, hw, h1, h2⟩ := h.keep r r' hr (by omega) hv
    refine ⟨w, by rw [hat r' hr']; exact hw, by rw [h1]; exact hp, ?_⟩
    have h3 := hW.func _ ((hst r (by omega)).mem v hv) _ ((hst r' hr').mem w hw) h1.symm
    simp only at h3
    simp only [v3discovery.regOf, h1, h2, h3]
  · rintro m m' ⟨v, hv, hp, rfl⟩ ⟨w, hw, hp', rfl⟩ hc
    have hv' := hv
    have hw' := hw
    rw [hat _ (Nat.le_refl _)] at hv' hw'
    have hk := (hst _ (Nat.le_refl _)).inj v hv' w hw' hc
    rw [v3discovery.sorted_key_inj (KVStore.kvs_sorted _) hv hw hk]
  · intro m hm; obtain ⟨h1, h2⟩ := hreg m hm; exact (hW.reg _ h1 h2).1
  · intro m hm; obtain ⟨h1, h2⟩ := hreg m hm; exact (hW.reg _ h1 h2).2
  · intro v hv hk
    have hv' : v ∈ ((kvStateOf L lt).at (kvStateOf L lt).rev).kvs := by rw [KVState.at_rev]; exact hv
    rw [hat _ (Nat.le_refl _)] at hv'
    exact hW.size _ ((hst _ (Nat.le_refl _)).mem v hv') hk

/-- **A put of a pair of the table keeps the log written from it.** -/
theorem step_puts {W : List (GoString × GoString)} {L : mvcc.Log} (h : PutsOf W L) (lt : LeaseTable) {k v : GoString}
    (hp : (k, v) ∈ W) :
    ∃ L' lt', kvOpStep (.put (putKeyOp k v)) (kvStateOf L lt) = kvStateOf L' lt' ∧ PutsOf W L' ∧ L <+: L' := by
  refine ⟨L ++ [[mvcc.Change.put k v (W64 0)]], lt, ?_, h.snoc hp, List.prefix_append _ _⟩
  have h0 := h.1
  cases L with
  | nil => simp at h0
  | cons c L =>
    simp [kvOpStep, KVState.commit, KVState.leaseMissing, txn.needsPrev, txn.putChangeOf, txn.putValOf, txn.putLeaseOf, putKeyOp,
      txn.putOpOf, kvStateOf, mvcc.stateAt]

end disc
end etcd_dist
end EtcdGrove
end Perennial
