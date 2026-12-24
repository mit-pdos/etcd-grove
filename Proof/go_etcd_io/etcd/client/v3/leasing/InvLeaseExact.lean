/-
**A cached entry is exact while its lease record lives** (`entryExact`), and stays so through the
owner's own transactions (`tokExact_commit`, `tokExact_delete`) and its gets (`tokExact_get`); the
entry is etcd's record at any later revision at which the same lease record is still there
(`entryExact_stable`). Lean-first (no Rocq counterpart).

The entry a caller speaks of is the one its token of the key holds (`leasingToks`, `InvLeaseVal`), so
that no other caller changes it in between. What the laws ask of the history is `leaseQuiet`
(`InvLeaseQuiet`), per key.

Two things the code does not do, and the laws do not say:
* the entry may outlive its lease record (an expired session, a reset watch): `entryExact` then says
  nothing of the key, and a new record's create revision is after the entry's header;
* `Update` caches the value and the lease it is given, not etcd's: a put that keeps the value
  (`WithIgnoreValue`), changes the lease, or is one of two writes of the key in the transaction is not
  `Tracked`, and the entry may be wrong after it.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeaseQuiet
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingResults

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.leasing go_etcd_io.etcd.api.v3 leasing

/-! ## A transaction's operations on one key of etcd's state -/

section pure
variable [GooseExts]

theorem wf_of_pairwise {s : List EtcdKv} (h : s.Pairwise etcdKvLess) : EtcdStateWf [] s :=
  ⟨List.pairwise_map.2 h, fun _ _ => List.nil_prefix⟩

theorem kvOf_filter (p : GoString → Bool) (k : GoString) : ∀ s : List EtcdKv,
    kvOf (s.filter (fun v => !p v.key)) k = if p k = true then none else kvOf s k
  | [] => by simp [kvOf]
  | w :: ws => by
    have ih := kvOf_filter p k ws
    unfold kvOf at ih ⊢
    rw [List.filter_cons]
    by_cases hw : w.key = k
    · by_cases hp : p k = true
      · simp only [hw, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        exact ih
      · simp [hw, hp]
    · by_cases hp : p w.key = true
      · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hw,
          decide_false]
        exact ih
      · simp only [hp, Bool.not_false, ↓reduceIte, List.find?_cons, hw, decide_false]
        exact ih

theorem kvOf_putKv_ne (r : w64) (key val : GoString) (l : w64) (s : List EtcdKv)
    (hs : s.Pairwise etcdKvLess) {k : GoString} (h : key ≠ k) :
    kvOf (putKv r key val l s) k = kvOf s k := by
  have := concurrency.kvAt_put r key val l s hs k
  rw [ite_eq_right h] at this
  exact this

theorem leaseInRange_eq {b e k : GoString} (h : e ≠ []) : leaseInRange k b e = inRange b e k := by
  unfold leaseInRange inRange
  rw [ite_eq_right h]
  by_cases h0 : e = [W8 0]
  · subst h0; simp
  · rw [ite_eq_right h0, decide_eq_false h0, Bool.false_or]

/-- One operation: what it does to a key. -/
theorem plainOp_kvOf {r : w64} {s : List EtcdKv} (hs : s.Pairwise etcdKvLess) {o : OpFull}
    {top : TxnOp} (ho : txnOpOf o = some top) :
    (applyTxnOp r s top).1.Pairwise etcdKvLess ∧
    (∀ k, ¬ opTouches k o → kvOf (applyTxnOp r s top).1 k = kvOf s k) ∧
    (∀ k, opTouches k o → o.t ≠ W64 2 → kvOf (applyTxnOp r s top).1 k = none) := by
  have put : ∀ v l, o.t = W64 2 →
      (putKv r o.key v l s).Pairwise etcdKvLess ∧
      (∀ k, ¬ opTouches k o → kvOf (putKv r o.key v l s) k = kvOf s k) ∧
      (∀ k, opTouches k o → o.t ≠ W64 2 → kvOf (putKv r o.key v l s) k = none) := by
    intro v l h2
    refine ⟨concurrency.putKv_sorted r o.key v l s hs, fun k hk => ?_, fun _ _ h => absurd h2 h⟩
    exact kvOf_putKv_ne r o.key v l s hs (fun h => hk ((opTouches_put h2).2 h))
  unfold txnOpOf at ho
  split at ho
  · rename_i h1
    split at ho <;> cases ho
    refine ⟨hs, fun _ _ => rfl, fun k hk _ => ?_⟩
    rcases hk with h | h | h <;> rw [h1] at h <;> exact absurd h.1 (by decide)
  split at ho
  · rename_i h2
    repeat' split at ho
    all_goals cases ho
    all_goals exact put _ _ h2
  split at ho
  · rename_i h1 h2 h3
    cases ho
    have hin : ∀ k, opTouches k o ↔ inRange o.key o.base.rangeEnd k = true := by
      intro k
      unfold opTouches
      by_cases he : o.base.rangeEnd = []
      · constructor
        · rintro (h | h | h)
          · exact absurd h.1 h2
          · simp [inRange, he, h.2.2]
          · exact absurd he h.2.1
        · intro h
          rw [inRange, ite_eq_left he] at h
          exact Or.inr (Or.inl ⟨h3, he, (of_decide_eq_true h).symm⟩)
      · constructor
        · rintro (h | h | h)
          · exact absurd h.1 h2
          · exact absurd h.2.1 he
          · rw [← leaseInRange_eq he]; exact h.2.2
        · intro h
          exact Or.inr (Or.inr ⟨h3, he, by rw [leaseInRange_eq he]; exact h⟩)
    simp only [applyTxnOp]
    refine ⟨hs.sublist List.filter_sublist, fun k hk => ?_, fun k hk _ => ?_⟩
    · rw [kvOf_filter (inRange o.key o.base.rangeEnd) k s, ite_eq_right (fun h => hk ((hin k).2 h))]
    · rw [kvOf_filter (inRange o.key o.base.rangeEnd) k s, ite_eq_left ((hin k).1 hk)]
  · cases ho

theorem mapM_cons_some {o : OpFull} {os : List OpFull} {tops : List TxnOp}
    (h : (o :: os).mapM txnOpOf = some tops) :
    ∃ t ts, txnOpOf o = some t ∧ os.mapM txnOpOf = some ts ∧ tops = t :: ts := by
  rw [List.mapM_cons] at h
  cases h1 : txnOpOf o with
  | none => simp [h1] at h
  | some t =>
    cases h2 : os.mapM txnOpOf with
    | none => simp [h1, h2] at h
    | some ts => simp [h1, h2] at h; exact ⟨t, ts, rfl, rfl, h.symm⟩

theorem runOps_untouched (r : w64) (k : GoString) : ∀ (os : List OpFull) (tops : List TxnOp)
    (s : List EtcdKv), s.Pairwise etcdKvLess → os.mapM txnOpOf = some tops →
    (∀ o ∈ os, ¬ opTouches k o) → kvOf (runOps r s tops).1 k = kvOf s k
  | [], tops, s, _, h, _ => by simp at h; subst h; rfl
  | o :: os, tops, s, hs, h, hn => by
    obtain ⟨t, ts, h1, h2, rfl⟩ := mapM_cons_some h
    obtain ⟨hs', hk, -⟩ := plainOp_kvOf (r := r) hs h1
    simp only [runOps]
    rw [runOps_untouched r k os ts _ hs' h2 (fun o' ho' => hn o' (List.mem_cons_of_mem _ ho')),
      hk k (hn o List.mem_cons_self)]

theorem runOps_sorted (r : w64) : ∀ (os : List OpFull) (tops : List TxnOp)
    (s : List EtcdKv), s.Pairwise etcdKvLess → os.mapM txnOpOf = some tops →
    (runOps r s tops).1.Pairwise etcdKvLess
  | [], tops, s, hs, h => by simp at h; subst h; exact hs
  | o :: os, tops, s, hs, h => by
    obtain ⟨t, ts, h1, h2, rfl⟩ := mapM_cons_some h
    exact runOps_sorted r os ts _ (plainOp_kvOf (r := r) hs h1).1 h2

/-- Without a put of `k`, no record of `k` appears. -/
theorem runOps_noPut (r : w64) (k : GoString) : ∀ (os : List OpFull) (tops : List TxnOp)
    (s : List EtcdKv), s.Pairwise etcdKvLess → os.mapM txnOpOf = some tops →
    (∀ o ∈ os, opTouches k o → o.t ≠ W64 2) →
    kvOf (runOps r s tops).1 k = none ∨
      ((∀ o ∈ os, ¬ opTouches k o) ∧ kvOf (runOps r s tops).1 k = kvOf s k)
  | [], tops, s, _, h, _ => by simp at h; subst h; exact Or.inr ⟨by simp, rfl⟩
  | o :: os, tops, s, hs, h, hn => by
    obtain ⟨t, ts, h1, h2, rfl⟩ := mapM_cons_some h
    obtain ⟨hs', hk, hd⟩ := plainOp_kvOf (r := r) hs h1
    simp only [runOps]
    rcases runOps_noPut r k os ts _ hs' h2 (fun o' ho' => hn o' (List.mem_cons_of_mem _ ho')) with
      h3 | ⟨h3, h4⟩
    · exact Or.inl h3
    · by_cases ht : opTouches k o
      · left; rw [h4]; exact hd k ht (hn o List.mem_cons_self ht)
      · right
        refine ⟨fun o' ho' => ?_, by rw [h4]; exact hk k ht⟩
        rcases List.mem_cons.1 ho' with rfl | ho'
        · exact ht
        · exact h3 o' ho'

/-- **One write of `k` in the operations, a put `Update` tracks**: with a value, and the lease `l`. -/
def PutOnce (k : GoString) (l : w64) : List OpFull → Prop
  | [] => False
  | o :: os => (¬ opTouches k o ∧ PutOnce k l os) ∨
      (o.t = W64 2 ∧ o.base.rangeEnd = [] ∧ o.key = k ∧ txnOpOf o = some (.put k o.val l) ∧
        ∀ o' ∈ os, ¬ opTouches k o')

/-- **The cache follows what the operations do to `k`**, cached as `w`: they do not put it, or put it
once, with a value and the lease the cached record has (`0`: none, if the key is cached as
absent). -/
def Tracked (k : GoString) (w : LeaseVal) (os : List OpFull) : Prop :=
  (∀ o ∈ os, opTouches k o → o.t ≠ W64 2) ∨ PutOnce k ((w.kv.map EtcdKv.lease).getD (W64 0)) os

theorem PutOnce.run {k : GoString} {l r : w64} {hm : HdrM} : ∀ {os : List OpFull}
    {tops : List TxnOp} {s : List EtcdKv}, s.Pairwise etcdKvLess → os.mapM txnOpOf = some tops →
    PutOnce k l os → txnWrote (runOps r s tops).2 = true ∧ (∃ o ∈ os, opNames k o) ∧
      ∃ val s1, s1.Pairwise etcdKvLess ∧ kvOf s1 k = kvOf s k ∧
        kvOf (runOps r s tops).1 k = kvOf (putKv r k val l s1) k ∧
        ∀ w : LeaseVal, w.ops hm k os = w.upd hm k val
  | [], _, _, _, _, h => h.elim
  | o :: os, tops, s, hs, h, hp => by
    obtain ⟨t, ts, h1, h2, rfl⟩ := mapM_cons_some h
    obtain ⟨hs', hk, -⟩ := plainOp_kvOf (r := r) hs h1
    rcases hp with ⟨hn, hp⟩ | ⟨h3, he, hkey, hput, hn⟩
    · obtain ⟨hw, ⟨o', ho', hnm⟩, val, s1, g1, g2, g3, g4⟩ := PutOnce.run (hm := hm) hs' h2 hp
      refine ⟨?_, ⟨o', List.mem_cons_of_mem _ ho', hnm⟩, val, s1, g1, g2.trans (hk k hn), g3,
        fun w => ?_⟩
      · simp only [runOps, txnWrote, List.any_cons] at hw ⊢
        rw [hw, Bool.or_true]
      · have : w.op hm k o = w := by unfold LeaseVal.op; rw [ite_eq_right hn]
        show LeaseVal.ops hm k os (w.op hm k o) = _
        rw [this]; exact g4 w
    · rw [hput] at h1; cases h1
      refine ⟨by simp [runOps, txnWrote, applyTxnOp, TxnOpResult.wrote],
        ⟨o, List.mem_cons_self, by rw [h3]; decide, he, hkey⟩, o.val, s, hs, rfl, ?_, fun w => ?_⟩
      · simp only [runOps]
        rw [runOps_untouched r k os ts _ hs' h2 hn]; rfl
      · show LeaseVal.ops hm k os (w.op hm k o) = _
        rw [LeaseVal.ops_untouched hm k os _ hn]
        subst hkey; exact w.op_put hm h3

theorem LeaseVal.ops_noPut (hm : HdrM) (k : GoString) : ∀ (os : List OpFull) (w : LeaseVal),
    (∀ o ∈ os, opTouches k o → o.t ≠ W64 2) → (∃ o ∈ os, opTouches k o) →
    w.ops hm k os = w.del hm
  | [], _, _, h => by obtain ⟨o, ho, -⟩ := h; cases ho
  | o :: os, w, hn, h => by
    have hn' : ∀ o' ∈ os, opTouches k o' → o'.t ≠ W64 2 :=
      fun o' ho' => hn o' (List.mem_cons_of_mem _ ho')
    show LeaseVal.ops hm k os (w.op hm k o) = _
    by_cases ht : opTouches k o
    · have h1 : w.op hm k o = w.del hm := by
        unfold LeaseVal.op; rw [ite_eq_left ht, ite_eq_right (hn o List.mem_cons_self ht)]
      rw [h1]
      by_cases h2 : ∃ o' ∈ os, opTouches k o'
      · rw [LeaseVal.ops_noPut hm k os _ hn' h2, LeaseVal.del_del]
      · exact LeaseVal.ops_untouched hm k os _ (fun o' ho' h3 => h2 ⟨o', ho', h3⟩)
    · have h1 : w.op hm k o = w := by unfold LeaseVal.op; rw [ite_eq_right ht]
      rw [h1]
      refine LeaseVal.ops_noPut hm k os w hn' ?_
      obtain ⟨o', ho', h2⟩ := h
      rcases List.mem_cons.1 ho' with rfl | ho'
      · exact absurd h2 ht
      · exact ⟨o', ho', h2⟩

/-- `Update`'s record is etcd's after the put, if the cached one was etcd's before it. -/
theorem LeaseVal.upd_exact (w : LeaseVal) {hm : HdrM} {r : w64} (hr : hm.revision = r)
    (hr0 : 0 < sint.Z r) (k val : GoString) {s : List EtcdKv} (hs : s.Pairwise etcdKvLess)
    (hkv : kvOf s k = w.kv) (hmod : ∀ c, w.kv = some c → sint.Z c.modRev < sint.Z r) :
    kvOf (putKv r k val ((w.kv.map EtcdKv.lease).getD (W64 0)) s) k = (w.upd hm k val).kv ∧
      (w.upd hm k val).hm = hm := by
  subst hr
  rw [kvOf_putKv _ k val _ s (wf_of_pairwise hs), hkv]
  unfold LeaseVal.upd
  cases hc : w.kv with
  | none =>
    have h0 : sint.Z (W64 0) < sint.Z hm.revision := by simpa using hr0
    simp only [Option.getD_none, h0, ↓reduceIte, Option.map_none]
    refine ⟨?_, ?_⟩ <;> first | trivial | rfl | simp
  | some c =>
    have h0 := hmod c hc
    simp [h0]

end pure

section logic
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [EM : EtcdModel GF]

/-- **The entry `w` of `k` is exact**: at the revision of its header (the one a cached get returns),
if `k`'s lease record is there, `k`'s record is the cached one. Persistent. -/
def entryExact (pfx k : GoString) (w : LeaseVal) : IProp GF :=
  iprop(∃ s : List EtcdKv, □ etcdState w.hm.revision [] s ∗
    ⌜EtcdStateWf [] s ∧ sint.Z w.rev ≤ sint.Z w.hm.revision ∧
      ∀ lv, kvOf s (pfx ++ k) = some lv → kvOf s k = w.kv⌝)

instance entryExact_persistent (pfx k : GoString) (w : LeaseVal) :
    Persistent (entryExact (GF := GF) pfx k w) := by
  unfold entryExact; infer_instance

/-- The entry a token of `k` holds, if any, is exact. -/
def tokExact (pfx k : GoString) (v : Option LeaseVal) : IProp GF :=
  iprop(∀ w, ⌜v = some w⌝ -∗ □ entryExact pfx k w)

theorem tokExact_none (pfx k : GoString) : ⊢ tokExact (GF := GF) pfx k none := by
  unfold tokExact
  iintro %w %h
  cases h

theorem tokExact_some (pfx k : GoString) (w : LeaseVal) :
    entryExact (GF := GF) pfx k w ⊢ tokExact pfx k (some w) := by
  unfold tokExact
  iintro #H %w' %h
  cases h
  imodintro; iexact H

instance tokExact_persistent (pfx k : GoString) (v : Option LeaseVal) :
    Persistent (tokExact (GF := GF) pfx k v) := by
  unfold tokExact; infer_instance

/-- **An exact entry is etcd's record while its lease record lives**: at a revision `n` after its
header, up to which the key was quiet, if the key's lease record is there and was created by the
header's revision (so it is the same record), the key's record is the cached one. -/
theorem entryExact_stable (pfx k : GoString) (w : LeaseVal) (n : w64) (sn : List EtcdKv)
    (hn : sint.Z w.hm.revision ≤ sint.Z n) :
    entryExact (GF := GF) pfx k w ∗ leaseQuiet pfx k w.hm.revision n ∗ etcdState n [] sn ⊢
      ⌜∀ ln, kvOf sn (pfx ++ k) = some ln → sint.Z ln.createRev ≤ sint.Z w.hm.revision →
        kvOf sn k = w.kv⌝ := by
  refine pure_forall_intro fun ln => ?_
  by_cases hln : kvOf sn (pfx ++ k) = some ln ∧ sint.Z ln.createRev ≤ sint.Z w.hm.revision
  · unfold entryExact
    iintro ⟨⟨%s, #Hs, -, -, %Hex⟩, Hq, Hn⟩
    ihave %H := leaseQuiet_stable pfx k _ n s sn ln hn hln.1 hln.2 $$ [$Hq $Hs $Hn]
    ipureintro
    intro _ _
    obtain ⟨⟨la, hla⟩, h⟩ := H
    rw [h]; exact Hex la hla
  · iintro _
    ipureintro; intro h1 h2; exact absurd ⟨h1, h2⟩ hln

/-- etcd's state at a transaction's revision, whether it wrote or not. -/
theorem txnStates_at (r : w64) (s s' : List EtcdKv) (b : Bool) (h : b = false → s' = s) :
    txnStates (GF := GF) [] r s s' b ⊢ □ etcdState r [] s' := by
  cases b with
  | true => exact txnStates_after [] r s s'
  | false => rw [h rfl]; exact txnStates_read [] r s s

/-- An entry cached as deleted is exact, if the key is absent. -/
theorem entryExact_del (pfx k : GoString) (w : LeaseVal) (hm : HdrM) (s : List EtcdKv)
    (hwf : EtcdStateWf [] s) (hrev : sint.Z w.hm.revision ≤ sint.Z hm.revision)
    (hk : kvOf s k = none) :
    entryExact (GF := GF) pfx k w ∗ □ etcdState hm.revision [] s ⊢ entryExact pfx k (w.del hm) := by
  unfold entryExact LeaseVal.del
  rw [ite_eq_left hrev]
  iintro ⟨⟨%s0, -, -, %H, -⟩, #Hs⟩
  iexists s
  iframe Hs
  ipureintro
  exact ⟨hwf, by simp only; omega, fun _ _ => hk⟩

/-- The state a write at `r` runs on, `s`, with `k` quiet since the entry's header: if the lease record
is still there, `k`'s record is the cached one, modified before `r`. -/
theorem entryExact_before (pfx k : GoString) (w : LeaseVal) (r : w64) (s0 s : List EtcdKv)
    (hlt : sint.Z w.hm.revision < sint.Z r)
    (hex : ∀ lv, kvOf s0 (pfx ++ k) = some lv → kvOf s0 k = w.kv) :
    leaseQuiet (GF := GF) pfx k w.hm.revision (r - W64 1) ∗ etcdState w.hm.revision [] s0 ∗
      etcdState (r - W64 1) [] s ⊢
      ⌜∀ lv, kvOf s (pfx ++ k) = some lv → sint.Z lv.createRev ≤ sint.Z w.hm.revision →
        kvOf s k = w.kv ∧ ∀ c, w.kv = some c → sint.Z c.modRev < sint.Z r⌝ := by
  have hr1 : sint.Z (r - W64 1) = sint.Z r - 1 := by word
  refine pure_forall_intro fun lv => ?_
  by_cases hlv : kvOf s (pfx ++ k) = some lv ∧ sint.Z lv.createRev ≤ sint.Z w.hm.revision
  · iintro ⟨Hq, Hs0, Hpre⟩
    ihave %Hrevs0 := etcdState_revs _ [] s0 $$ Hs0
    ihave %H := leaseQuiet_stable pfx k _ (r - W64 1) s0 s lv (by omega) hlv.1 hlv.2
      $$ [$Hq $Hs0 $Hpre]
    ipureintro
    intro _ _
    obtain ⟨⟨la, hla⟩, h⟩ := H
    have h0 := hex la hla
    refine ⟨h.trans h0, fun c hc => ?_⟩
    have := (Hrevs0 c (kvOf_mem (h0.trans hc)).1).2.2.1
    omega
  · iintro _
    ipureintro; intro h1 h2; exact absurd ⟨h1, h2⟩ hlv

/-- **The owner's transaction keeps its entry exact.** The operations `os` of a transaction ran at `r`
on the state `s`; `k`'s token followed (`tokOps`) and the guard held (`hg`: both are `ToksWrote`, of
the posts of `Commit`, `Put`). If the entry was exact before, it is after, provided that the cache can
follow what the operations do to `k` (`Tracked`), that they do not put `k`'s lease record, that the
entry's header is older than the write (`hh`), and that `k` was quiet between the two. -/
theorem tokExact_commit (pfx k : GoString) (v v' : Option LeaseVal) (hm : HdrM) (r : w64)
    (s : List EtcdKv) (os : List OpFull) (tops : List TxnOp)
    (hr : hm.revision = r) (hr0 : 0 < sint.Z r) (hwf : EtcdStateWf [] s)
    (hops : os.mapM txnOpOf = some tops) (ht : tokOps hm k os v v')
    (hg : ∀ o ∈ os, opNames k o → keyGuarded pfx k v s)
    (htr : ∀ w, v = some w → Tracked k w os)
    (hlk : ∀ o ∈ os, opTouches (pfx ++ k) o → o.t ≠ W64 2)
    (hh : ∀ w, v = some w → sint.Z w.hm.revision ≤ sint.Z r ∧
      (txnWrote (runOps r s tops).2 = true → sint.Z w.hm.revision < sint.Z r)) :
    tokExact (GF := GF) pfx k v ∗
      txnStates [] r s (runOps r s tops).1 (txnWrote (runOps r s tops).2) ∗
      (∀ w, ⌜v = some w⌝ -∗ leaseQuiet pfx k w.hm.revision (r - W64 1)) ⊢ tokExact pfx k v' := by
  have hs := wf_pairwise hwf
  rcases ht with rfl | ⟨w, rfl, rfl⟩
  · iintro _; iapply tokExact_none
  obtain ⟨hh1, hh2⟩ := hh w rfl
  iintro ⟨#Hex, #Hst, Hq⟩
  ihave #Hq := Hq $$ %w %rfl
  unfold tokExact
  ihave #Hw := Hex $$ %w %rfl
  iintro %w' %hw'
  cases hw'
  imodintro
  ihave #Hs' := txnStates_at r s _ _ (runOps_noWrite r s tops) $$ Hst
  rcases htr w rfl with hnp | hp
  · by_cases hto : ∃ o ∈ os, opTouches k o
    · rw [LeaseVal.ops_noPut hm k os w hnp hto]
      iapply entryExact_del pfx k w hm (runOps r s tops).1
        (wf_of_pairwise (runOps_sorted r os tops s hs hops)) (by rw [hr]; exact hh1) ?_
      · rcases runOps_noPut r k os tops s hs hops hnp with h | ⟨h, -⟩
        · exact h
        · obtain ⟨o, ho, h1⟩ := hto; exact absurd h1 (h o ho)
      · rw [hr]; iframe #
    · rw [LeaseVal.ops_untouched hm k os w (fun o ho h => hto ⟨o, ho, h⟩)]
      iexact Hw
  · obtain ⟨hwr, ⟨o, ho, hnm⟩, val, s1, hs1, hk1, hkv, hupd⟩ := PutOnce.run (hm := hm) hs hops hp
    have hlt := hh2 hwr
    have hr1 : sint.Z (r - W64 1) = sint.Z r - 1 := by word
    rw [hupd w, hwr]
    unfold entryExact
    icases Hw with ⟨%s0, #Hs0, %Hwf0, %Hrev, %Hex0⟩
    ihave %Hrevs0 := etcdState_revs _ [] s0 $$ Hs0
    unfold txnStates
    simp only [↓reduceIte]
    icases Hst with ⟨#Hpre, -⟩
    ihave %Hrevs := etcdState_revs _ [] s $$ Hpre
    ihave %Hkeep := entryExact_before pfx k w r s0 s hlt Hex0 $$ [$Hq $Hs0 $Hpre]
    -- the entry's header is the put's: the cached record, if any, is older
    by_cases hlv : ∃ lv, kvOf (runOps r s tops).1 (pfx ++ k) = some lv
    · obtain ⟨lv, hlv⟩ := hlv
      have hlvs : kvOf s (pfx ++ k) = some lv := by
        rcases runOps_noPut r (pfx ++ k) os tops s hs hops hlk with h | ⟨-, h⟩
        · rw [h] at hlv; cases hlv
        · rw [← h]; exact hlv
      have hcr : sint.Z lv.createRev ≤ sint.Z w.hm.revision := by
        have h0 := (Hrevs lv (kvOf_mem hlvs).1).1
        rcases hg o ho hnm lv hlvs with h | ⟨w1, hw1, h⟩
        · omega
        · cases hw1; omega
      obtain ⟨hks, hmod⟩ := Hkeep lv hlvs hcr
      obtain ⟨g1, g2⟩ := w.upd_exact hr hr0 k val hs1 (hk1.trans hks) hmod
      iexists (runOps r s tops).1
      rw [g2, hr]
      iframe Hs'
      ipureintro
      refine ⟨wf_of_pairwise (runOps_sorted r os tops s hs hops), ?_, fun _ _ => hkv.trans g1⟩
      rw [(w.upd_fields hm k val).2.1]; omega
    · -- the lease record is gone at `r`; the header may be the entry's old one
      by_cases hhm : (w.upd hm k val).hm = hm
      · iexists (runOps r s tops).1
        rw [hhm, hr]
        iframe Hs'
        ipureintro
        refine ⟨wf_of_pairwise (runOps_sorted r os tops s hs hops), ?_,
          fun lv h => absurd ⟨lv, h⟩ hlv⟩
        rw [(w.upd_fields hm k val).2.1]; omega
      · have hold : (w.upd hm k val).hm = w.hm ∧ ∃ c, w.kv = some c ∧ sint.Z r ≤ sint.Z c.modRev := by
          unfold LeaseVal.upd at hhm ⊢
          subst hr
          cases hc : w.kv with
          | none =>
            have h0 : sint.Z (W64 0) < sint.Z hm.revision := by simpa using hr0
            exfalso; apply hhm
            simp only [hc, Option.getD_none, h0, ↓reduceIte]
          | some c =>
            by_cases h0 : sint.Z c.modRev < sint.Z hm.revision
            · simp [hc, h0] at hhm
            · simp only [hc, Option.getD_some, h0, ↓reduceIte]
              exact ⟨trivial, c, rfl, by omega⟩
        obtain ⟨h1, c, hc, hcr⟩ := hold
        iexists s0
        rw [h1]
        iframe Hs0
        ipureintro
        refine ⟨Hwf0, by rw [(w.upd_fields hm k val).2.1]; exact Hrev, fun lv h => ?_⟩
        have := (Hrevs0 c (kvOf_mem ((Hex0 lv h).trans hc)).1).2.2.1
        omega

/-- **The owner's delete keeps its entry exact** (`ToksDeleted`, of the post of `Delete`): the range
`[b, e)` (or the key `b`) was deleted at `r` from the state `s`. Nothing is asked of the key's
history: the entry caches it as deleted at `r`, where it is. -/
theorem tokExact_delete (γ : LeasingNames) (pfx : GoString) (K : GoString → Bool) (b e : GoString)
    (hm : HdrM) (s : List EtcdKv) (F F' : GoString → Option LeaseVal) (wrote : Bool)
    (hwf : EtcdStateWf [] s) (hd : ToksDeleted γ pfx K b e hm s F F')
    (hw : wrote = false → s.filter (fun v => !inRange b e v.key) = s)
    {k : GoString} (hk : k ∈ γ.keys) (hK : K k = true)
    (hh : ∀ w, F k = some w → sint.Z w.hm.revision ≤ sint.Z hm.revision) :
    tokExact (GF := GF) pfx k (F k) ∗
      txnStates [] hm.revision s (s.filter (fun v => !inRange b e v.key)) wrote ⊢
      tokExact pfx k (F' k) := by
  obtain ⟨hout, hin, -⟩ := hd k hk hK
  iintro ⟨#Hex, #Hst⟩
  cases hr : inRange b e k with
  | false => rw [hout hr]; iexact Hex
  | true =>
    rcases hin hr with h | ⟨w, hF, h | ⟨h, -⟩⟩
    · rw [h]; iapply tokExact_none
    · rw [h]
      iapply tokExact_some
      ihave #Hs' := txnStates_at _ s _ _ hw $$ Hst
      unfold tokExact
      ihave #Hw := Hex $$ %w %hF
      iapply entryExact_del pfx k w hm _ (wf_of_pairwise ((wf_pairwise hwf).sublist List.filter_sublist))
        (hh w hF) (by rw [kvOf_filter (inRange b e) k s, ite_eq_left hr])
      iframe #
    · rw [h, ← hF]; iexact Hex

end logic

/-! ## Gets -/

section get
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]

/-- A just acquired entry is exact, whether the lease record lives or not. -/
theorem entryExact_acquired (pfx k : GoString) (e : LeaseEntry) (hkv : e.kv = e.acq)
    (hrev : e.rev = e.hm.revision) : entryFacts (GF := GF) pfx k e ⊢ entryExact pfx k e.val := by
  unfold entryFacts entryExact
  iintro ⟨%s, #Hs, %Hwf, %Hacq, -⟩
  iexists s
  have h1 : e.val.hm.revision = e.rev := hrev.symm
  rw [h1]
  iframe Hs
  ipureintro
  exact ⟨Hwf, Int.le_refl _, fun _ _ => Hacq.trans hkv.symm⟩

/-- **A cached get returns the entry the caller's last step left**: the token's, `w`, with its
header, and exact. -/
theorem getCached_exact (γ : LeasingNames) (pfx key : GoString) (v : Option LeaseVal) (o : OpFull)
    (ret : Loc) (hk : key ∈ γ.keys) :
    tokExact (GF := GF) pfx key v ∗ getCached γ pfx key v o ret ⊢
      ∃ (w : LeaseVal) (more : Bool) (count : w64), ⌜v = some w⌝ ∗ entryExact pfx key w ∗
        freshGetResp ret w.hm more count (w.get o) := by
  unfold getCached tokExact
  iintro ⟨#Hex, ⟨%st, %e, -, -, %Hv, -, Hr⟩⟩
  ihave #Hw := Hex $$ %e.val %(Hv hk)
  iexists e.val, e.more, e.count
  rw [getResult_val, show e.val.hm = e.hm from rfl]
  iframe Hw
  isplitr
  · ipureintro; exact Hv hk
  iexact Hr

/-- **A get that acquired the key returns a fresh entry**, the token's from now on, and exact. -/
theorem getAcquired_exact (pfx key : GoString) (lo : w64) (v' : Option LeaseVal) (o : OpFull)
    (ret : Loc) :
    getAcquired (GF := GF) pfx key lo v' o ret ⊢
      ∃ (w : LeaseVal) (more : Bool) (count : w64),
        ⌜v' = some w ∧ sint.Z lo ≤ sint.Z w.hm.revision⌝ ∗ entryExact pfx key w ∗
        freshGetResp ret w.hm more count (w.get o) := by
  unfold getAcquired
  iintro ⟨%e, #Hf, -, %H, Hr⟩
  obtain ⟨hv, hkv, hrev, hlo⟩ := H
  iexists e.val, e.more, e.count
  rw [getResult_val, show e.val.hm = e.hm from rfl]
  ihave #Hx := entryExact_acquired pfx key e hkv hrev $$ Hf
  iframe Hx
  isplitr
  · ipureintro; exact ⟨hv, by rw [← hrev]; exact hlo⟩
  iexact Hr

/-- **A get keeps the token's entry exact** (whatever the outcome). -/
theorem tokExact_get (γ : LeasingNames) (pfx : GoString) (lo : w64) (v v' : Option LeaseVal)
    (o : OpFull) (ret : Loc) (err : GoInterface) :
    tokExact (GF := GF) pfx o.key v ∗ getOutcome γ pfx lo v v' o ret err ⊢
      tokExact pfx o.key v' ∗ getOutcome γ pfx lo v v' o ret err := by
  unfold getOutcome
  iintro ⟨#Hex, H⟩
  icases H with (⟨%herr, Ha⟩ | ⟨%hv, H⟩)
  · unfold getAcquired
    icases Ha with ⟨%e, #Hf, #Hrch, %H, Hr⟩
    isplitr
    · obtain ⟨hv, hkv, hrev, -⟩ := H
      rw [hv]
      iapply tokExact_some
      iapply entryExact_acquired pfx o.key e hkv hrev $$ Hf
    · ileft
      isplitr
      · ipureintro; exact herr
      iexists e
      iframe Hf Hrch Hr
      ipureintro; exact H
  · subst hv
    iframe Hex
    iright
    iframe H
    ipureintro; rfl

end get

end EtcdGrove
end Perennial
