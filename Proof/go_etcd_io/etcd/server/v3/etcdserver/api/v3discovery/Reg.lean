/-
**The registrations of a discovery cluster in the KV's states** (pure): what `getClusterMembers`' range and `waitPeers`'
watch read, and the law of the discovery service's data the specs of `v3discovery` take (`DiscLaw`). Lean-first
(discovery, 2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Defs
public import Proof.go_etcd_io.etcd.client.v3.WatchContent
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.RestoreModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Lemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.HistoryLaws
public import Proof.go_etcd_io.etcd.client.v3.WatchStateDefs
public import Proof.go_etcd_io.etcd.client.v3.KVService
public import Perennial.Proof.strings.TrimDefs
public import Proof.strconv.FormatIntDefs
public import Proof.go_etcd_io.etcd.client.v3.PutThenGet
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.IDStr
public import Proof.path.CleanIdem

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery client
  go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- A registration's key-value as a `memberInfo`. -/
def regOf (v : EtcdKv) : memberInfo := ⟨v.key, v.value, v.createRev⟩

/-- **`m` is registered in the cluster `tok` at the revision `r` of `σ`.** -/
def Reg (tok : GoString) (σ : KVState) (r : Nat) (m : memberInfo) : Prop :=
  ∃ v ∈ (σ.at r).kvs, memberPfx tok <+: v.key ∧ m = regOf v

/-- A registration's value `types.NewURLsMap` parses: the text of one or more `name=url`. -/
def regValOk (v : GoString) : Prop :=
  ∃ es : List (GoString × GoString), es ≠ [] ∧ v = types.clusterStr es ∧
    ∀ e ∈ es, W8 44 ∉ e.1 ∧ W8 61 ∉ e.1 ∧ types.plainPeerURL e.2

/-- **What every state of the discovery service's KV satisfies** for the cluster `tok` of `size` members: the registrations
only grow (nobody deletes one, and a repeated registration writes the value it has), each has a revision of its own and
a value and key `getClusterMembers` keeps as they are, and the size key, if there, holds `size`. The first two clauses are
etcd's own (a well-formed log, whose revisions write a key once). -/
structure DiscLaw (tok : GoString) (size : w64) (σ : KVState) : Prop where
  log : kvLogOk σ
  once : txn.NoDupKeysPerRev σ.log
  keep : ∀ r r' m, r ≤ r' → r' ≤ σ.rev → Reg tok σ r m → Reg tok σ r' m
  inj : ∀ m m', Reg tok σ σ.rev m → Reg tok σ σ.rev m' → m.createRev' = m'.createRev' → m = m'
  key : ∀ m, Reg tok σ σ.rev m → strings.trimSpace m.peerRegKey' = m.peerRegKey'
  val : ∀ m, Reg tok σ σ.rev m → strings.trimSpace m.peerURLsMap' = m.peerURLsMap' ∧ regValOk m.peerURLsMap'
  size : 0 < sint.Z size ∧ sint.Z size < 2 ^ 31 ∧ ∀ v ∈ σ.kvs, v.key = sizeKey tok → v.value = fmtInt size (W64 10)

/-- **`ms` are the registrations at the revision `r`**, in creation order. -/
def IsRegs (tok : GoString) (σ : KVState) (r : Nat) (ms : List memberInfo) : Prop :=
  ByRev ms ∧ (ms.map (·.peerRegKey')).Nodup ∧ ∀ m, m ∈ ms ↔ Reg tok σ r m

/-- The events of the registrations' keys at the revisions `[lo, hi)` of `σ`. -/
def regEvs (tok : GoString) (σ : KVState) (lo hi : Nat) : List mvcc.EvM :=
  (((List.range' lo (hi - lo)).map σ.revEvents).flatten).filter fun ev => decide (memberPfx tok <+: ev.kv.key)

theorem mem_regEvs {tok : GoString} {σ : KVState} {lo hi : Nat} {ev : mvcc.EvM} :
    ev ∈ regEvs tok σ lo hi ↔ (∃ r, lo ≤ r ∧ r < hi ∧ ev ∈ σ.revEvents r) ∧ memberPfx tok <+: ev.kv.key := by
  unfold regEvs
  rw [List.mem_filter, List.mem_flatten]
  constructor
  · rintro ⟨⟨l, hl, hev⟩, hp⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hl
    rw [List.mem_range'_1] at hr
    exact ⟨⟨r, hr.1, by omega, hev⟩, of_decide_eq_true hp⟩
  · rintro ⟨⟨r, h1, h2, hev⟩, hp⟩
    exact ⟨⟨_, List.mem_map_of_mem (List.mem_range'_1.2 ⟨h1, by omega⟩), hev⟩, decide_eq_true hp⟩

theorem sorted_key_inj {s : List EtcdKv} (hs : s.Pairwise etcdKvLess) {v w : EtcdKv} (hv : v ∈ s) (hw : w ∈ s)
    (hk : v.key = w.key) : v = w := by
  have h1 := txn.findKey_of_mem_sorted hs hv
  have h2 := txn.findKey_of_mem_sorted hs hw
  rw [hk, h2] at h1
  exact (Option.some.inj h1).symm

/-- What a change writes has the change's key. -/
theorem changeKv_key (r : w64) (b : List EtcdKv) (cs : List mvcc.Change) (i : Nat) (kv : EtcdKv) (c : mvcc.Change)
    (hc : cs[i]? = some c) (h : mvcc.changeKv r b cs i = some kv) : kv.key = c.key := by
  unfold mvcc.changeKv at h
  rw [hc] at h
  cases c with
  | del k => cases h; rfl
  | put k v l =>
    simp only [mvcc.findKey] at h
    have := List.find?_some h
    exact of_decide_eq_true this

theorem Reg.key_inj {tok : GoString} {σ : KVState} {r : Nat} {m m' : memberInfo} (h : Reg tok σ r m)
    (h' : Reg tok σ r m') (hk : m.peerRegKey' = m'.peerRegKey') : m = m' := by
  obtain ⟨v, hv, -, rfl⟩ := h
  obtain ⟨v', hv', -, rfl⟩ := h'
  have hs := KVStore.kvs_sorted (σ.at r)
  rw [sorted_key_inj hs hv hv' hk]

/-- The key-values at a revision of a well-formed state are its log's. -/
theorem at_kvs_log {σ : KVState} (h : kvLogOk σ) {r : Nat} (hr : r ≤ σ.rev) :
    (σ.at r).kvs = mvcc.stateAt σ.log r := by
  have h1 := h.1
  have h2 : σ.rev = σ.log.length - 1 := by rw [h1]; exact kvStateOf_rev _
  conv => lhs; rw [h1]
  exact kvStateOf_at_kvs _ r (by omega)

theorem log_facts {σ : KVState} (h : kvLogOk σ) :
    mvcc.LogWf' σ.log ∧ σ.log.length = σ.rev + 1 ∧ σ.rev + 1 < 2 ^ 63 := by
  have hl : σ.log.length = σ.rev + 1 := by
    have h2 : σ.rev = σ.log.length - 1 := by conv => lhs; rw [h.1]
                                             exact kvStateOf_rev _
    have : 0 < σ.log.length := by simp [KVState.log]
    omega
  refine ⟨?_, hl, h.2.2.1⟩
  have := h.2.2.2.1
  rwa [List.take_of_length_le (by omega)] at this

theorem revEvents_log {σ : KVState} (h : kvLogOk σ) {r : Nat} (h0 : 0 < r) (hr : r ≤ σ.rev) :
    σ.revEvents r = mvcc.evsOfRevM r (mvcc.stateAt σ.log (r - 1)) (σ.log.getD r []) := by
  have hl := (log_facts h).2.1
  conv => lhs; rw [h.1]
  exact revEvents_kvStateOf _ r h0 (by omega)

/-- **A put event registers what it says.** -/
theorem reg_of_event {tok : GoString} {σ : KVState} (h : kvLogOk σ) (hnd : txn.NoDupKeysPerRev σ.log) {r : Nat}
    (h0 : 0 < r) (hr : r ≤ σ.rev) {ev : mvcc.EvM} (hev : ev ∈ σ.revEvents r) (hd : ev.del = false)
    (hp : memberPfx tok <+: ev.kv.key) : Reg tok σ r (regOf ev.kv) := by
  obtain ⟨hwf, hl, hb⟩ := log_facts h
  rw [revEvents_log h h0 hr] at hev
  have := (evsOfRevM_state σ.log hwf (by omega) hnd r h0 (by omega) ev hev).2.2.1 hd
  exact ⟨ev.kv, by rw [at_kvs_log h hr]; exact this, hp, rfl⟩

/-- **A new registration has a put event.** -/
theorem event_of_reg {tok : GoString} {σ : KVState} (h : kvLogOk σ) (hnd : txn.NoDupKeysPerRev σ.log) {r : Nat}
    (h0 : 0 < r) (hr : r ≤ σ.rev) {m : memberInfo} (hm : Reg tok σ r m) (hn : ¬ Reg tok σ (r - 1) m) :
    ∃ ev ∈ σ.revEvents r, ev.del = false ∧ memberPfx tok <+: ev.kv.key ∧ regOf ev.kv = m := by
  obtain ⟨hwf, hl, hb⟩ := log_facts h
  obtain ⟨v, hv, hp, rfl⟩ := hm
  rw [at_kvs_log h hr] at hv
  have hrl : r < σ.log.length := by omega
  have hsb := mvcc.stateAt_sorted σ.log (r - 1)
  have hst : mvcc.stateAt σ.log r = mvcc.applyChanges (W64 (r : Int)) (mvcc.stateAt σ.log (r - 1)) σ.log[r] := by
    obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
    rw [txn.stateAt_succ σ.log j hrl, show j + 1 - 1 = j by omega]
  have hgd : σ.log.getD r [] = σ.log[r] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrl]; rfl
  have hfv : mvcc.findKey v.key (mvcc.stateAt σ.log r) = some v :=
    txn.findKey_of_mem_sorted (mvcc.stateAt_sorted σ.log r) hv
  by_cases hk : v.key ∈ (σ.log[r]).map mvcc.Change.key
  · obtain ⟨c, hc, hck⟩ := List.mem_map.1 hk
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
    obtain ⟨kv, hkv⟩ := mvcc.changeKv_isSome (W64 (r : Int)) _ hsb _ (List.getElem?_eq_some_iff.1 hi).1
    have hkk : kv.key = v.key := (changeKv_key _ _ _ i kv c hi hkv).trans hck
    have hmem : mvcc.evOfKv r kv ∈ mvcc.evsOfRevM r (mvcc.stateAt σ.log (r - 1)) (σ.log.getD r []) := by
      rw [hgd]
      unfold mvcc.evsOfRevM
      exact List.mem_filterMap.2 ⟨i, List.mem_range.2 (List.getElem?_eq_some_iff.1 hi).1, by rw [hkv]; rfl⟩
    have hs := evsOfRevM_state σ.log hwf (by omega) hnd r h0 hrl _ hmem
    have hek : (mvcc.evOfKv r kv).kv.key = v.key := by unfold mvcc.evOfKv; split <;> exact hkk
    have hdel : (mvcc.evOfKv r kv).del = false := by
      cases hd : (mvcc.evOfKv r kv).del
      · rfl
      · exact absurd hek.symm (hs.2.2.2 hd v hv)
    refine ⟨_, by rw [revEvents_log h h0 hr]; exact hmem, hdel, by rw [hek]; exact hp, ?_⟩
    rw [sorted_key_inj (mvcc.stateAt_sorted σ.log r) (hs.2.2.1 hdel) hv hek]
  · exfalso
    apply hn
    rw [hst, findKey_applyChanges_other _ _ _ _ hsb hk] at hfv
    refine ⟨v, ?_, hp, rfl⟩
    rw [at_kvs_log h (by omega)]
    unfold mvcc.findKey at hfv
    exact List.mem_of_find?_eq_some hfv

/-- **A registration made between two revisions has a put event between them.** -/
theorem event_between {tok : GoString} {σ : KVState} (h : kvLogOk σ) (hnd : txn.NoDupKeysPerRev σ.log) {m : memberInfo}
    {c : Nat} : ∀ c' : Nat, c ≤ c' → c' ≤ σ.rev → Reg tok σ c' m → ¬ Reg tok σ c m →
      ∃ ev ∈ regEvs tok σ (c + 1) (c' + 1), ev.del = false ∧ regOf ev.kv = m := by
  intro c' hc
  induction hc with
  | refl => intro _ h1 h2; exact absurd h1 h2
  | @step n hn ih =>
    have hn : c ≤ n := hn
    intro hr h1 h2
    by_cases hm : Reg tok σ n m
    · obtain ⟨ev, he, hx⟩ := ih (by omega) hm h2
      obtain ⟨⟨r, a, b, e⟩, p⟩ := mem_regEvs.1 he
      exact ⟨ev, mem_regEvs.2 ⟨⟨r, a, by omega, e⟩, p⟩, hx⟩
    · obtain ⟨ev, he, hd, hp, hx⟩ := event_of_reg h hnd (by omega) hr h1 (by simpa using hm)
      exact ⟨ev, mem_regEvs.2 ⟨⟨n + 1, by omega, by omega, he⟩, hp⟩, hd, hx⟩

/-- **A registration's revision tells when it was made**: at most the revision it is read at, and one made by `c` was
there at `c`. -/
theorem reg_rev {tok : GoString} {size : w64} {σ : KVState} (h : DiscLaw tok size σ) {m : memberInfo} :
    ∀ n : Nat, n ≤ σ.rev → Reg tok σ n m → sint.Z m.createRev' ≤ n ∧
      ∀ c, c ≤ n → sint.Z m.createRev' ≤ c → Reg tok σ c m := by
  obtain ⟨hwf, hl, hb⟩ := log_facts h.log
  intro n
  induction n with
  | zero =>
    intro _ ⟨v, hv, _⟩
    rw [at_kvs_log h.log (Nat.zero_le _)] at hv
    simp [mvcc.stateAt, KVState.log, mvcc.stateAfter, mvcc.applyChanges] at hv
  | succ n ih =>
    intro hr hm
    have hm' := hm
    obtain ⟨v, hv, hp, rfl⟩ := hm
    rw [at_kvs_log h.log hr, txn.stateAt_succ σ.log n (by omega)] at hv
    by_cases hc : v.createRev = W64 ((n + 1 : Nat) : Int)
    · have he : sint.Z (regOf v).createRev' = ((n + 1 : Nat) : Int) := by
        change sint.Z v.createRev = _
        rw [hc]; word
      refine ⟨by omega, fun c h1 h2 => ?_⟩
      obtain rfl : c = n + 1 := by omega
      exact hm'
    · obtain ⟨u, hu, hk, hcr⟩ := txn.mem_applyChanges_createRev _ _ v hv hc
      have hru : Reg tok σ n (regOf u) := ⟨u, by rw [at_kvs_log h.log (by omega)]; exact hu, by rw [hk]; exact hp, rfl⟩
      have heq : regOf u = regOf v := (h.keep n (n + 1) _ (by omega) hr hru).key_inj hm' hk
      rw [heq] at hru
      obtain ⟨a, b⟩ := ih (by omega) hru
      refine ⟨by omega, fun c h1 h2 => ?_⟩
      by_cases hcn : c ≤ n
      · exact b c hcn h2
      · obtain rfl : c = n + 1 := by omega
        exact hm'

/-- The registrations are created one after the other. -/
theorem IsRegs.strict {tok : GoString} {size : w64} {σ : KVState} (h : DiscLaw tok size σ) {r : Nat} (hr : r ≤ σ.rev)
    {ms : List memberInfo} (hm : IsRegs tok σ r ms) :
    ms.Pairwise fun a b => sint.Z a.createRev' < sint.Z b.createRev' := by
  have hnd : ms.Pairwise (· ≠ ·) := (List.pairwise_map.1 hm.2.1).imp fun hk he => hk (by rw [he])
  refine (List.Pairwise.and hm.1 hnd).imp_of_mem fun {a b} ha hb hab => ?_
  have hi := h.inj a b (h.keep _ _ _ hr (Nat.le_refl _) ((hm.2.2 a).1 ha))
    (h.keep _ _ _ hr (Nat.le_refl _) ((hm.2.2 b).1 hb))
  rcases Int.lt_or_eq_of_le hab.1 with hlt | heq
  · exact hlt
  · exact absurd (hi (by word)) hab.2

/-- Lists strictly ordered by revision with the same members are the same. -/
theorem eq_of_strict : ∀ {l l' : List memberInfo}, (l.Pairwise fun a b => sint.Z a.createRev' < sint.Z b.createRev') →
    (l'.Pairwise fun a b => sint.Z a.createRev' < sint.Z b.createRev') → (∀ m, m ∈ l ↔ m ∈ l') → l = l'
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).2 (by simp)) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).1 (by simp)) (by simp)
  | a :: l, b :: l', h1, h2, h => by
    rw [List.pairwise_cons] at h1 h2
    have hab : a = b := by
      rcases List.mem_cons.1 ((h a).1 (by simp)) with e | e
      · exact e
      rcases List.mem_cons.1 ((h b).2 (by simp)) with e' | e'
      · exact e'.symm
      have := h1.1 b e'; have := h2.1 a e; omega
    subst hab
    rw [eq_of_strict h1.2 h2.2 fun m => ?_]
    constructor
    · intro hm
      rcases List.mem_cons.1 ((h m).1 (List.mem_cons_of_mem _ hm)) with e | e
      · subst e; have := h1.1 _ hm; omega
      · exact e
    · intro hm
      rcases List.mem_cons.1 ((h m).2 (List.mem_cons_of_mem _ hm)) with e | e
      · subst e; have := h2.1 _ hm; omega
      · exact e

/-- **The registrations at a revision begin those at a later one.** So two members that each wait for `size`
registrations return the same first `size`. -/
theorem IsRegs.prefix {tok : GoString} {size : w64} {σ : KVState} (h : DiscLaw tok size σ) {c c' : Nat} (hc : c ≤ c')
    (hr : c' ≤ σ.rev) {ms ms' : List memberInfo} (hm : IsRegs tok σ c ms) (hm' : IsRegs tok σ c' ms') : ms <+: ms' := by
  have hs' := hm'.strict h hr
  have hsplit : ms' = ms'.filter (fun m => decide (sint.Z m.createRev' ≤ c)) ++
      ms'.filter (fun m => !decide (sint.Z m.createRev' ≤ c)) := by
    refine eq_of_strict hs' ?_ fun m => ?_
    · refine List.pairwise_append.2 ⟨hs'.filter _, hs'.filter _, fun a ha b hb => ?_⟩
      have h1 := of_decide_eq_true (List.mem_filter.1 ha).2
      have h2 := (List.mem_filter.1 hb).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h2
      omega
    · rw [List.mem_append, List.mem_filter, List.mem_filter]
      by_cases hd : sint.Z m.createRev' ≤ c <;> simp [hd]
  have hpre : ms = ms'.filter (fun m => decide (sint.Z m.createRev' ≤ c)) := by
    refine eq_of_strict (hm.strict h (by omega)) (hs'.filter _) fun m => ?_
    rw [List.mem_filter, hm.2.2, hm'.2.2, decide_eq_true_eq]
    constructor
    · intro hx
      exact ⟨h.keep _ _ _ hc hr hx, (reg_rev h c (by omega) hx).1⟩
    · intro hx
      exact (reg_rev h c' hr hx.1).2 c hc hx.2
  exact ⟨_, by conv => rhs; rw [hsplit, ← hpre]⟩

/-- Two states with the same stores at the revisions they share have the same registrations at them. -/
theorem reg_agree {tok : GoString} {size : w64} {σ σ' : KVState} (h : DiscLaw tok size σ) (h' : DiscLaw tok size σ')
    (ha : ∀ r, 0 < r → r ≤ σ.rev → r ≤ σ'.rev → (σ.at r).kvs = (σ'.at r).kvs ∧ σ.revEvents r = σ'.revEvents r)
    {r : Nat} (hr : r ≤ σ.rev) (hr' : r ≤ σ'.rev) (m : memberInfo) : Reg tok σ r m ↔ Reg tok σ' r m := by
  unfold Reg
  rcases Nat.eq_zero_or_pos r with rfl | h0
  · rw [at_kvs_log h.log hr, at_kvs_log h'.log hr']
    simp [mvcc.stateAt, KVState.log]
  · rw [(ha r h0 hr hr').1]

/-! ## Adding what was read or watched -/

theorem trim_nil : strings.trimSpace ([] : GoString) = [] := by
  decide

theorem regValOk.eq_mem {v : GoString} (h : regValOk v) : 0 ≤ strings.indexRune v (W32 61) := by
  obtain ⟨es, hne, rfl, -⟩ := h
  have hm : W8 61 ∈ types.clusterStr es := by
    obtain ⟨e, es, rfl⟩ := List.exists_cons_of_ne_nil hne
    cases es with
    | nil => rw [types.clusterStr_single]; simp [types.entryStr]
    | cons e' es => rw [types.clusterStr_cons]; simp [types.entryStr]
  unfold strings.indexRune
  rw [ite_eq_left (by decide)]
  exact (strings.indexByte_nonneg_iff _ _).2 hm

theorem indexRune_nil : ¬ 0 ≤ strings.indexRune ([] : GoString) (W32 61) := by
  unfold strings.indexRune
  rw [ite_eq_left (by decide)]
  intro h
  exact absurd ((strings.indexByte_nonneg_iff _ _).1 h) (by simp)

/-- **`xs` being added to the registrations `ms₀`** (what a range or a watch read; the value of a removal is empty):
`ms`, after the first `j`. -/
structure Adding (tok : GoString) (σ : KVState) (c : Nat) (ms₀ xs : List memberInfo) (j : Nat) (ms : List memberInfo) :
    Prop where
  sorted : ByRev ms
  nodup : (ms.map (·.peerRegKey')).Nodup
  reg : ∀ m ∈ ms, Reg tok σ c m
  old : ∀ m ∈ ms₀, m ∈ ms
  new : ∀ x ∈ xs.take j, Reg tok σ c x → x ∈ ms

/-- What `add` is given of `x`: its key and value without the spaces around them. -/
def trimReg (x : memberInfo) : memberInfo :=
  ⟨strings.trimSpace x.peerRegKey', strings.trimSpace x.peerURLsMap', x.createRev'⟩

theorem trimReg_reg {tok : GoString} {size : w64} {σ : KVState} (h : DiscLaw tok size σ) {c : Nat} (hc : c ≤ σ.rev)
    {x : memberInfo} (hx : Reg tok σ c x) : trimReg x = x := by
  have hx' := h.keep _ _ _ hc (Nat.le_refl _) hx
  unfold trimReg
  rw [h.key _ hx', (h.val _ hx').1]

theorem Reg.pfx {tok : GoString} {σ : KVState} {c : Nat} {m : memberInfo} (h : Reg tok σ c m) :
    memberPfx tok <+: m.peerRegKey' := by
  obtain ⟨v, -, hp, rfl⟩ := h; exact hp

/-- An element `add` takes. -/
theorem Adding.add {tok : GoString} {size : w64} {σ : KVState} (h : DiscLaw tok size σ) {c : Nat} (hc : c ≤ σ.rev)
    {ms₀ xs ms ms' : List memberInfo} {j : Nat} (ha : Adding tok σ c ms₀ xs j ms) {x : memberInfo}
    (hx : xs[j]? = some x) (hor : Reg tok σ c x ∨ x.peerURLsMap' = []) (had : addable tok ms (trimReg x))
    (hp : (ms ++ [trimReg x]).Perm ms') (hs : ByRev ms') : Adding tok σ c ms₀ xs (j + 1) ms' := by
  have hr : Reg tok σ c x := by
    rcases hor with hr | hn
    · exact hr
    · exfalso
      have := had.2.1
      simp only [trimReg, hn, trim_nil] at this
      exact indexRune_nil this
  rw [trimReg_reg h hc hr] at had hp
  have hmem : ∀ m, m ∈ ms' ↔ m ∈ ms ∨ m = x := fun m => by rw [← hp.mem_iff]; simp
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · refine (hp.map _).nodup_iff.1 ?_
    rw [List.map_append, List.nodup_append]
    refine ⟨ha.nodup, by simp, ?_⟩
    intro a h1 b h2 he
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
    subst h2; subst he
    exact had.2.2 h1
  · intro m hm
    rcases (hmem m).1 hm with hm | rfl
    · exact ha.reg m hm
    · exact hr
  · exact fun m hm => (hmem m).2 (Or.inl (ha.old m hm))
  · intro y hy hyr
    rw [List.take_add_one, hx, List.mem_append] at hy
    rcases hy with hy | hy
    · exact (hmem y).2 (Or.inl (ha.new y hy hyr))
    · exact (hmem y).2 (Or.inr (by simpa using hy))

/-- An element `add` refuses. -/
theorem Adding.skip {tok : GoString} {size : w64} {σ : KVState} (h : DiscLaw tok size σ) {c : Nat} (hc : c ≤ σ.rev)
    {ms₀ xs ms : List memberInfo} {j : Nat} (ha : Adding tok σ c ms₀ xs j ms) {x : memberInfo}
    (hx : xs[j]? = some x) (had : ¬ addable tok ms (trimReg x)) : Adding tok σ c ms₀ xs (j + 1) ms := by
  refine ⟨ha.sorted, ha.nodup, ha.reg, ha.old, ?_⟩
  intro y hy hyr
  rw [List.take_add_one, hx, List.mem_append] at hy
  rcases hy with hy | hy
  · exact ha.new y hy hyr
  obtain rfl : y = x := by simpa using hy
  rw [trimReg_reg h hc hyr] at had
  have hin : y.peerRegKey' ∈ ms.map (·.peerRegKey') := Classical.byContradiction fun hn =>
    had ⟨hyr.pfx, (h.val _ (h.keep _ _ _ hc (Nat.le_refl _) hyr)).2.eq_mem, hn⟩
  obtain ⟨m, hm, hk⟩ := List.mem_map.1 hin
  rw [← (ha.reg m hm).key_inj hyr hk]; exact hm

/-- Everything added. -/
theorem Adding.done {tok : GoString} {σ : KVState} {c : Nat} {ms₀ xs ms : List memberInfo} {j : Nat}
    (ha : Adding tok σ c ms₀ xs j ms) (hj : xs.length ≤ j) (hall : ∀ m, Reg tok σ c m → m ∈ ms₀ ∨ m ∈ xs) :
    IsRegs tok σ c ms := by
  refine ⟨ha.sorted, ha.nodup, fun m => ⟨ha.reg m, fun hm => ?_⟩⟩
  rcases hall m hm with h | h
  · exact ha.old m h
  · exact ha.new m (by rwa [List.take_of_length_le hj]) hm

theorem nodup_length_le : ∀ {l l' : List GoString}, l.Nodup → l ⊆ l' → l.length ≤ l'.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, l', hnd, hs => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l' := hs (by simp)
    have ih := nodup_length_le (l' := l'.erase a) hnd.2 fun x hx =>
      (List.mem_erase_of_ne (by rintro rfl; exact hnd.1 hx)).2 (hs (List.mem_cons_of_mem _ hx))
    rw [List.length_erase_of_mem ha] at ih
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

/-- Fewer registrations than `2^62`: a store has no more keys. -/
theorem regs_length {tok : GoString} {size : w64} {σ : KVState} (h : DiscLaw tok size σ) {c : Nat} (hc : c ≤ σ.rev)
    {ms : List memberInfo} (hnd : (ms.map (·.peerRegKey')).Nodup) (hm : ∀ m ∈ ms, Reg tok σ c m) :
    ms.length ≤ 2 ^ 62 := by
  obtain ⟨hwf, hl, hb⟩ := log_facts h.log
  have hsm : txn.LogSmall σ.log := by
    have := h.log.2.2.2.2.1
    rwa [List.take_of_length_le (by omega)] at this
  have hsub : ms.map (·.peerRegKey') ⊆ (mvcc.stateAt σ.log c).map EtcdKv.key := by
    intro k hk
    obtain ⟨m, h1, rfl⟩ := List.mem_map.1 hk
    obtain ⟨v, hv, -, rfl⟩ := hm m h1
    rw [at_kvs_log h.log hc] at hv
    exact List.mem_map_of_mem hv
  have h1 := nodup_length_le hnd hsub
  rw [List.length_map, List.length_map] at h1
  have hct := txn.logChanges_take σ.log (c + 1)
  unfold txn.LogSmall at hsm
  have h2 := (txn.stateBound_stateAfter (σ.log.take (c + 1)) (by simp; omega) (by omega)).1
  unfold mvcc.stateAt at h1
  omega

/-- `add` has room: what it takes is one more registration. -/
theorem Adding.room {tok : GoString} {size : w64} {σ : KVState} (h : DiscLaw tok size σ) {c : Nat} (hc : c ≤ σ.rev)
    {ms₀ xs ms : List memberInfo} {j : Nat} (ha : Adding tok σ c ms₀ xs j ms) {x : memberInfo}
    (hx : xs[j]? = some x) (hor : Reg tok σ c x ∨ x.peerURLsMap' = []) (had : addable tok ms (trimReg x)) :
    ms.length < 2 ^ 62 := by
  have hr : Reg tok σ c x := by
    rcases hor with hr | hn
    · exact hr
    · exfalso
      have := had.2.1
      simp only [trimReg, hn, trim_nil] at this
      exact indexRune_nil this
  rw [trimReg_reg h hc hr] at had
  have := regs_length h hc (ms := x :: ms) (by
    rw [List.map_cons, List.nodup_cons]; exact ⟨had.2.2, ha.nodup⟩) (by
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hr
    · exact ha.reg m hm)
  simp only [List.length_cons] at this
  omega

/-- The registrations' values, as `getInitClusterStr` takes them. -/
theorem regs_vals {tok : GoString} {size : w64} {σ : KVState} (h : DiscLaw tok size σ) {c : Nat} (hc : c ≤ σ.rev) :
    ∀ ms : List memberInfo, (∀ m ∈ ms, Reg tok σ c m) → ∃ ess : List (List (GoString × GoString)),
      ms.map (·.peerURLsMap') = ess.map types.clusterStr ∧ (∀ es ∈ ess, es ≠ []) ∧
      ∀ es ∈ ess, ∀ e ∈ es, W8 44 ∉ e.1 ∧ W8 61 ∉ e.1 ∧ types.plainPeerURL e.2
  | [], _ => ⟨[], rfl, by simp, by simp⟩
  | m :: ms, hm => by
    obtain ⟨ess, h1, h2, h3⟩ := regs_vals h hc ms fun x hx => hm x (List.mem_cons_of_mem _ hx)
    obtain ⟨es, a, b, d⟩ := (h.val m (h.keep _ _ _ hc (Nat.le_refl _) (hm m (by simp)))).2
    refine ⟨es :: ess, by rw [List.map_cons, List.map_cons, h1, b], ?_, ?_⟩
    · intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · exact a
      · exact h2 x hx
    · intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · exact d
      · exact h3 x hx

theorem intercalate_length_le (n : Nat) : ∀ ss : List GoString, (∀ s ∈ ss, s.length ≤ n) →
    ((go!"," : GoString).intercalate ss).length ≤ ss.length * (n + 1)
  | [], _ => by simp [List.intercalate]
  | [s], h => by have := h s (by simp); simp; omega
  | s :: t :: ss, h => by
    have ih := intercalate_length_le n (t :: ss) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h s (by simp)
    have h1 : (go!"," : GoString).length = 1 := rfl
    rw [List.intercalate_cons_cons, List.length_append, List.length_append, h1]
    rw [show (s :: t :: ss).length = (t :: ss).length + 1 from rfl, Nat.succ_mul]
    omega

/-- A registration's value is a key-value's of the log. -/
theorem reg_val_length {tok : GoString} {size : w64} {σ : KVState} (h : DiscLaw tok size σ) {c : Nat} (hc : c ≤ σ.rev)
    {m : memberInfo} (hm : Reg tok σ c m) : m.peerURLsMap'.length ≤ 2 ^ 27 := by
  obtain ⟨hwf, hl, hb⟩ := log_facts h.log
  obtain ⟨v, hv, -, rfl⟩ := hm
  rw [at_kvs_log h.log hc] at hv
  have hp := h.log.2.2.2.2.2
  rw [List.take_of_length_le (by omega)] at hp
  have := mvcc.stateAt_vals hp c v hv
  unfold etcdKeyMax at this
  change v.value.length ≤ _
  omega

/-- **A member registered is one of the first `size`** when `checkCluster` finds the cluster not full. -/
def selfOk (key : GoString) (size : w64) (ms : List memberInfo) : Prop :=
  ∀ m ∈ ms, m.peerRegKey' = key → m ∈ ms.take (sint.nat size)

/-- **The member's own registration after its `Put`** of `v` at `key`. -/
theorem reg_put {tok key v : GoString} (hk : memberPfx tok <+: key) (σ : KVState) :
    ∃ m, Reg tok (kvOpStep (.put (putKeyOp key v)) σ) (kvOpStep (.put (putKeyOp key v)) σ).rev m ∧
      m.peerRegKey' = key ∧ m.peerURLsMap' = v := by
  obtain ⟨-, h2⟩ := kvOpStep_putKey key v σ (KVStore.kvs_sorted σ.store)
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h2
  have hkey := mvcc.findKey_key hu
  refine ⟨regOf u, ⟨u, ?_, by rw [hkey]; exact hk, rfl⟩, hkey, rfl⟩
  rw [KVState.at_rev]
  exact mvcc.findKey_mem hu

open path in
theorem memberPfx_len (tok : GoString) : 7 ≤ (memberPfx tok).length := by
  have h7 : (go!"members" : GoString).length = 7 := by decide
  rw [show memberPfx tok = appSeg (cleanModel (clusterPfx tok)) go!"members" from joinModel_pair _ _ (by decide)]
  unfold appSeg
  split
  · omega
  · split <;> simp only [List.length_append, List.length_cons, h7] <;> omega

open path in
theorem memberKey_eq (tok : GoString) (id : w64) :
    memberKey tok (types.idStr id) = memberPfx tok ++ [slash] ++ types.idStr id := by
  have hm : plainSeg (go!"members" : GoString) := by decide
  have hi : plainSeg (types.idStr id) := types.idStr_plain id
  have hp : memberPfx tok = appSeg (cleanModel (clusterPfx tok)) go!"members" := joinModel_pair _ _ hm
  have hc : cleanModel (memberPfx tok) = memberPfx tok := by rw [hp]; exact cleanModel_appSeg _ _ hm
  have hl := memberPfx_len tok
  unfold memberKey
  rw [joinModel_pair _ _ hi, hc]
  unfold appSeg
  rw [ite_eq_right (by intro h; rw [h] at hl; simp at hl), ite_eq_right (by intro h; rw [h] at hl; simp at hl)]

theorem memberKey_pfx (tok : GoString) (id : w64) : memberPfx tok <+: memberKey tok (types.idStr id) := by
  rw [memberKey_eq, List.append_assoc]; exact List.prefix_append _ _

/-- **What `getInitClusterStr` asks of the registrations.** -/
theorem regs_text {tok : GoString} {size : w64} {σ : KVState} (h : DiscLaw tok size σ) {c : Nat} (hc : c ≤ σ.rev)
    {ms : List memberInfo} (hm : IsRegs tok σ c ms) : ∃ ess : List (List (GoString × GoString)),
      ms.map (·.peerURLsMap') = ess.map types.clusterStr ∧ (∀ es ∈ ess, es ≠ []) ∧
      (∀ es ∈ ess, ∀ e ∈ es, W8 44 ∉ e.1 ∧ W8 61 ∉ e.1 ∧ types.plainPeerURL e.2) ∧
      ((go!"," : GoString).intercalate ((ms.take (sint.nat size)).map (·.peerURLsMap'))).length < 2 ^ 61 := by
  obtain ⟨ess, he1, he2, he3⟩ := regs_vals h hc ms fun m hm' => (hm.2.2 m).1 hm'
  refine ⟨ess, he1, he2, he3, ?_⟩
  have h1 := intercalate_length_le (2 ^ 27) ((ms.take (sint.nat size)).map (·.peerURLsMap')) (by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
    exact reg_val_length h hc ((hm.2.2 x).1 (List.mem_of_mem_take hx)))
  rw [List.length_map, List.length_take] at h1
  have hz1 := h.size.2.1
  have hz2 : sint.nat size ≤ 2 ^ 31 := by word
  have h2 : min (sint.nat size) ms.length ≤ 2 ^ 31 := by omega
  have h3 := Nat.mul_le_mul_right (2 ^ 27 + 1) h2
  omega

end pure

end v3discovery
end EtcdGrove
end Perennial
