/-
**Who may change a leased key** (#102 item 14, step D): the leasing protocol as an invariant of the KV's changes, with
its ghost state. Lean-first (no Rocq counterpart).

A client that holds the lease record `pfx ++ k` caches `k` and must know that nobody else changes `k` while the record
is there. Every other writer sends `k`'s change under the guard "`pfx ++ k` does not exist"; the holder sends its own
under a weaker guard, which no property of the transactions' shapes can tell from a second writer's. So the right to
change a tracked key while its lease record is there is a resource:

* `leaseHolder ℓ k n` (exclusive, one per tracked key): **no revision after `n` changed `k` while its lease record was
  there**.
* `opFree pfx k op`: the operation cannot change `k` while its lease record is there. Anybody may send it.
* `leaseR ℓ` (a resource for `kmInvR`): for each tracked key, `quietLog` since its holder's revision.
* `leaseR_step`: any operation keeps `leaseR`, given the holders of the tracked keys it is not free for. A holder's
  revision becomes the one the operation made, if it made one, and the writer learns `quietLog` up to its write.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingShapes
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeaseRecords
public import Proof.go_etcd_io.etcd.client.v3.KMRes
public import Proof.go_etcd_io.etcd.client.v3.KeyOps
public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvSTMCommit

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.leasing

open Iris Iris.BI Iris.ProofMode mvcc txn client

set_option linter.unusedSectionVars false

variable [GooseExts]

/-! ## Operations that leave a key alone -/

mutual
/-- The operation writes and deletes nothing at the key `k`, in either branch of a nested transaction. -/
def opSkips (k : GoString) : TxnOp → Prop
  | .get _ => True
  | .put k' _ _ => k' ≠ k
  | .putKeep k' _ => k' ≠ k
  | .putIgnVal k' _ => k' ≠ k
  | .delete o => Perennial.EtcdGrove.inRange o.key o.base.rangeEnd k = false
  | .txn _ ts es => opsSkip k ts ∧ opsSkip k es

def opsSkip (k : GoString) : List TxnOp → Prop
  | [] => True
  | op :: ops => opSkips k op ∧ opsSkip k ops
end

theorem delChanges_skip {k : GoString} {o : OpFull} (h : Perennial.EtcdGrove.inRange o.key o.base.rangeEnd k = false)
    (s : List EtcdKv) : ∀ c ∈ (rangeIn s o).map (fun v => Change.del v.key), c.key ≠ k := by
  intro c hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
  have hr := (List.mem_filter.1 hv).2
  rintro (rfl : v.key = k)
  rw [h] at hr
  cases hr

mutual
theorem srvOp_skip (k : GoString) (s₀ : List EtcdKv) (r : w64) :
    ∀ (s : List EtcdKv) (op : TxnOp), opSkips k op → ∀ c ∈ (srvOp s₀ r s op).1, c.key ≠ k
  | s, .get o, _ => by simp [srvOp]
  | s, .put k' v l, h => by simpa [srvOp, opSkips, Change.key] using h
  | s, .putKeep k' v, h => by simpa [srvOp, opSkips, Change.key] using h
  | s, .putIgnVal k' l, h => by simpa [srvOp, opSkips, Change.key] using h
  | s, .delete o, h => by
    simp only [srvOp]
    simp only [opSkips] at h
    exact delChanges_skip h s
  | s, .txn cs ts es, h => by
    simp only [opSkips] at h
    simp only [srvOp]
    split
    · exact srvOps_skip k s₀ r s ts h.1
    · exact srvOps_skip k s₀ r s es h.2

theorem srvOps_skip (k : GoString) (s₀ : List EtcdKv) (r : w64) :
    ∀ (s : List EtcdKv) (ops : List TxnOp), opsSkip k ops → ∀ c ∈ (srvOps s₀ r s ops).1, c.key ≠ k
  | s, [], _ => by simp [srvOps]
  | s, op :: ops, h => by
    simp only [opsSkip] at h
    intro c hc
    rw [srvOps_cons] at hc
    rcases List.mem_append.1 hc with hc | hc
    · exact srvOp_skip k s₀ r s op h.1 c hc
    · exact srvOps_skip k s₀ r _ ops h.2 c hc
end

/-- **A client's transaction that can't change `k` while the lease record `pfx ++ k` is there**: its `Else` leaves `k`
alone, and so does its `Then`, unless it runs only if the record does not exist. -/
def txnFree (pfx k : GoString) (t : TxnModel) : Prop :=
  opsSkip k t.elseOps ∧ (opsSkip k t.thenOps ∨ ∃ g : w64, sint.Z g ≤ 1 ∧ leaseGuard pfx k [] g ∈ t.cmps)

mutual
/-- An operation leaves a key alone if it does on the wire. -/
theorem opSkips_wire (k : GoString) : ∀ op, opSkips k op → opSkips k (opWire op)
  | .get _, _ => by simp [opWire, opSkips]
  | .put _ _ _, h => by simpa [opWire] using h
  | .putKeep _ _, h => by simpa [opWire] using h
  | .putIgnVal _ _, h => by simpa [opWire] using h
  | .delete o, h => by
    simp only [opWire, opSkips] at h ⊢
    rw [show (deleteWireOf o).key = o.key by simp [deleteWireOf, txn.deleteOpOf, op_simps],
      show (deleteWireOf o).base.rangeEnd = o.base.rangeEnd by simp [deleteWireOf, txn.deleteOpOf, op_simps]]
    exact h
  | .txn cs ts es, h => by
    rw [opWire_txn]
    simp only [opSkips] at h ⊢
    exact ⟨opsSkip_wire k ts h.1, opsSkip_wire k es h.2⟩

theorem opsSkip_wire (k : GoString) : ∀ ops, opsSkip k ops → opsSkip k (ops.map opWire)
  | [], _ => trivial
  | op :: ops, h => by
    simp only [opsSkip, List.map_cons] at h ⊢
    exact ⟨opSkips_wire k op h.1, opsSkip_wire k ops h.2⟩
end

/-- A free transaction is free on the wire. -/
theorem txnFree_wire {pfx k : GoString} {t : TxnModel} (h : txnFree pfx k t) : txnFree pfx k (txnWireOf t) :=
  ⟨opsSkip_wire k _ h.1, h.2.imp_left (opsSkip_wire k _)⟩

/-- `txnFree` of any operation of the KV, a transaction's as the server gets it (`txnFree_wire`). A grant and a revocation change no data
key (`revoke_other`). -/
def opFree (pfx k : GoString) : KVOp → Prop
  | .put o => o.key ≠ k
  | .range _ => True
  | .deleteRange o => Perennial.EtcdGrove.inRange o.key o.base.rangeEnd k = false
  | .txn t => txnFree pfx k t
  | .leaseGrant _ _ => True
  | .leaseRevoke _ => True

/-! ## The guard -/

/-- `concurrency.kvAt` is the store's `findKey`. -/
theorem kvAt_findKey (s : List EtcdKv) (k : GoString) : concurrency.kvAt s k = findKey k s := by
  unfold concurrency.kvAt findKey
  congr

/-- **A guard with bound `1` or less holds only if the lease record does not exist**: revisions that write start at 1. -/
theorem leaseGuard_absent {pfx k : GoString} {g : w64} {L : Log} (h0 : L[0]? = some []) (hlen : L.length < 2 ^ 63)
    (hg : sint.Z g ≤ 1) (h : cmpHolds (stateAfter L) (leaseGuard pfx k [] g) = true) :
    findKey (pfx ++ k) (stateAfter L) = none := by
  cases hf : findKey (pfx ++ k) (stateAfter L) with
  | none => rfl
  | some w =>
    exfalso
    have hpos : 0 < L.length := by
      cases L with
      | nil => simp at h0
      | cons _ _ => simp
    have hw : w ∈ stateAt L (L.length - 1) := by rw [stateAt_last]; exact List.mem_of_find?_eq_some hf
    have h1 := stateAt_createRev_pos L h0 hlen (L.length - 1) (by omega) w hw
    have h2 := stateAt_revInv L hlen (L.length - 1) (by omega) w hw
    unfold RevInv at h2
    rw [leaseGuard_key] at h
    have h3 := (concurrency.cmpHolds_key (stateAfter L) _ (by simp [compareM, cmpKeyM]) h).1 w
      (by rw [kvAt_findKey]; exact hf)
    have h4 : sint.Z w.createRev < sint.Z g := by
      simp only [compareM, cmpKeyM, cmpKv, CmpOp.holds, int64Cmp, cmpSign] at h3
      by_cases hlt : sint.Z w.createRev < sint.Z g
      · exact hlt
      · by_cases he : w.createRev = g <;> simp [hlt, he] at h3
    have h5 := hl_sint_eq w.createRev (by omega)
    omega

/-! ## What the changes keep -/

/-- **No revision of `L` after `n` changed `k` while its lease record was there** (at the state it met). -/
def quietLog (pfx k : GoString) (n : Nat) (L : Log) : Prop :=
  ∀ j, n ≤ j → j + 1 < L.length → findKey k (stateAt L (j + 1)) ≠ findKey k (stateAt L j) →
    findKey (pfx ++ k) (stateAt L j) = none

theorem quietLog.prefix {pfx k : GoString} {n : Nat} {L L' : Log} (h : quietLog pfx k n L') (hp : L <+: L') :
    quietLog pfx k n L := by
  intro j hj hl hne
  have := hp.length_le
  rw [← stateAt_of_prefix hp (r := j) (by omega)]
  refine h j hj (by omega) ?_
  rwa [stateAt_of_prefix hp (by omega), stateAt_of_prefix hp (by omega)]

theorem quietLog.mono {pfx k : GoString} {n n' : Nat} {L : Log} (h : quietLog pfx k n L) (hn : n ≤ n') :
    quietLog pfx k n' L := fun j hj => h j (by omega)

/-- An operation that is free for a data key changes it only if the key's lease record does not exist. -/
theorem opFree_step {pfx k : GoString} {op : KVOp} (hf : opFree pfx k op) {σ : KVState} (hσ : KMStateOk σ)
    (hW : LeasedUnder (fun k => pfx <+: k) σ.changes) (hk : LeasingDataKey pfx k) (hroom : kvRoom σ)
    (hne : findKey k (kvOpStep op σ).kvs ≠ findKey k σ.kvs) : findKey (pfx ++ k) σ.kvs = none := by
  have hskip : ∀ cs : List Change, (∀ c ∈ cs, c.key ≠ k) → findKey k (σ.commit cs).kvs = findKey k σ.kvs := by
    intro cs hcs
    rw [(hσ.commit cs).kvs, hσ.kvs, log_commit]
    unfold commitLog
    split
    · rfl
    · rw [stateAfter_append]
      exact findKey_applyChanges_untouched k _ cs _ (stateAfter_sorted _) hcs
  cases op with
  | range o => exact absurd rfl hne
  | leaseGrant id ttl =>
    refine absurd ?_ hne
    simp only [kvOpStep]; split <;> rfl
  | leaseRevoke id => exact absurd (revoke_other _ hσ hW id hk) hne
  | deleteRange o =>
    exact absurd (hskip _ (delChanges_skip hf _)) hne
  | put o =>
    refine absurd ?_ hne
    simp only [kvOpStep]
    split
    · rfl
    split
    · rfl
    · refine hskip _ ?_
      intro c hc
      rw [List.mem_singleton.1 hc]
      exact hf
  | txn t =>
    obtain ⟨hfe, hft⟩ := hf
    simp only [kvOpStep] at hne
    split at hne
    · simp only [srvRunTxn] at hne
      cases hok : txnOk σ.kvs t with
      | false =>
        rw [hok] at hne
        exact absurd (hskip _ (srvOps_skip k _ _ _ _ hfe)) hne
      | true =>
        rw [hok] at hne
        rcases hft with hft | ⟨g, hg, hm⟩
        · exact absurd (hskip _ (srvOps_skip k _ _ _ _ hft)) hne
        · have hc : cmpHolds σ.kvs (leaseGuard pfx k [] g) = true := by
            unfold txnOk at hok
            exact List.all_eq_true.1 hok _ hm
          rw [hσ.kvs] at hc ⊢
          refine leaseGuard_absent (by simp [KVState.log]) ?_ hg hc
          have := hσ.rev
          unfold kvRoom at hroom
          simp only [KVState.log, List.length_cons]
          omega
    · exact absurd rfl hne

/-- The log after a step: the same, or one revision more. -/
theorem step_log (op : KVOp) (σ : KVState) :
    ((kvOpStep op σ).log = σ.log ∧ (kvOpStep op σ).rev = σ.rev) ∨
      ((∃ cs, (kvOpStep op σ).log = σ.log ++ [cs]) ∧ (kvOpStep op σ).rev = σ.rev + 1) := by
  obtain ⟨cs, h1, h2⟩ := kvOpStep_commit op σ
  have hl : (kvOpStep op σ).log = commitLog σ.log cs := by rw [← log_commit]; simp only [KVState.log, h1]
  by_cases hc : cs = []
  · left
    rw [hl, h2, hc, KVState.commit_nil]
    exact ⟨by simp [commitLog], rfl⟩
  · right
    rw [h2, KVState.commit_rev σ cs hc, hl]
    exact ⟨⟨cs, by simp [commitLog, hc]⟩, rfl⟩

/-- The revision of `k`'s holder after the operation `op` at `σ`: the one `op` made, if it made one. -/
def heldRev (op : KVOp) (σ : KVState) (n : Nat) : Nat :=
  if (kvOpStep op σ).rev = σ.rev + 1 then σ.rev + 1 else n

/-- **A free operation keeps `quietLog`.** -/
theorem quietLog_free {pfx k : GoString} {n : Nat} {op : KVOp} (hf : opFree pfx k op) {σ : KVState}
    (hσ : KMStateOk σ) (hW : LeasedUnder (fun k => pfx <+: k) σ.changes) (hk : LeasingDataKey pfx k)
    (hroom : kvRoom σ) (h : quietLog pfx k n σ.log) : quietLog pfx k n (kvOpStep op σ).log := by
  rcases step_log op σ with ⟨hl, -⟩ | ⟨⟨cs, hl⟩, -⟩
  · rw [hl]; exact h
  · intro j hj hlt hne
    have hfree := opFree_step hf hσ hW hk hroom
    rw [(hσ.step op).kvs, hσ.kvs] at hfree
    rw [hl] at hlt hne hfree ⊢
    simp only [List.length_append, List.length_singleton] at hlt
    by_cases hj1 : j + 1 < σ.log.length
    · rw [stateAt_append_lt _ _ hj1, stateAt_append_lt _ _ (by omega)] at hne
      rw [stateAt_append_lt _ _ (by omega)]
      exact h j hj hj1 hne
    · have e1 : stateAt σ.log j = stateAfter σ.log := by
        rw [show j = σ.log.length - 1 by omega, stateAt_last]
      rw [stateAt_append_ge _ _ (by omega), stateAt_append_lt _ _ (by omega), e1, ← stateAfter_append] at hne
      rw [stateAt_append_lt _ _ (by omega), e1]
      exact hfree hne

/-- The holder's own operation, whatever it is: `quietLog` since its revision. -/
theorem quietLog_held {pfx k : GoString} {n : Nat} (op : KVOp) {σ : KVState} (hσ : KMStateOk σ)
    (h : quietLog pfx k n σ.log) : quietLog pfx k (heldRev op σ n) (kvOpStep op σ).log := by
  unfold heldRev
  rcases step_log op σ with ⟨hl, hr⟩ | ⟨⟨cs, hl⟩, hr⟩
  · rw [hl, if_neg (by omega)]; exact h
  · rw [hl, if_pos hr]
    intro j hj hlt _
    have := hσ.rev
    simp only [KVState.log, List.length_append, List.length_cons, List.length_nil] at hlt
    omega

/-! ## The ghost state -/

/-- **The tracked keys' ledger**: the lease prefix, the data keys tracked (chosen when the invariant is made), and the
ghost map from each to its holder's revision. -/
structure LeaseLedger where
  pfx : GoString
  keys : List GoString
  gn : GName

/-- What the ledger's map says of the log. -/
def LedgerOk (ℓ : LeaseLedger) (m : GMap GoString Nat) (L : Log) : Prop :=
  ∀ k n, m.lookup k = some n → k ∈ ℓ.keys ∧ LeasingDataKey ℓ.pfx k ∧ n < L.length ∧ quietLog ℓ.pfx k n L

section ghost
variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- **The right to change the tracked key `k` while its lease record is there** (exclusive), and the knowledge that no
revision after `n` did. -/
def leaseHolder (ℓ : LeaseLedger) (k : GoString) (n : Nat) : IProp GF :=
  ghostMapElem (K := GoString) (V := Nat) ℓ.gn k (DFrac.own 1) n

/-- The holders of the keys of `A`, each at its revision. -/
def leaseHolders (ℓ : LeaseLedger) (A : List (GoString × Nat)) : IProp GF :=
  iprop([∗list] x ∈ A, leaseHolder ℓ x.1 x.2)

/-- **The leasing protocol**, a resource of the KV's changes for `kmInvR`. -/
def leaseR (ℓ : LeaseLedger) (c : List (List Change)) : IProp GF :=
  iprop(∃ m : GMap GoString Nat, ghostMapAuth ℓ.gn 1 m ∗ ⌜LedgerOk ℓ m ([] :: c)⌝)

instance leaseHolder_timeless (ℓ : LeaseLedger) (k : GoString) (n : Nat) :
    Timeless (leaseHolder (GF := GF) ℓ k n) := by unfold leaseHolder; infer_instance

instance leaseR_timeless (ℓ : LeaseLedger) (c : List (List Change)) : Timeless (leaseR (GF := GF) ℓ c) := by
  unfold leaseR; infer_instance

/-- **Every tracked key has one holder.** -/
theorem leaseHolder_excl (ℓ : LeaseLedger) (k : GoString) (n n' : Nat) :
    leaseHolder (GF := GF) ℓ k n ∗ leaseHolder ℓ k n' ⊢ False := by
  unfold leaseHolder
  iintro ⟨H1, H2⟩
  ihave %H := ghostMapElem_ne $$ H1 H2
  exact absurd rfl H

/-- Updating the holders of `A`, each `n` to `f n`. -/
theorem holders_update (ℓ : LeaseLedger) (f : Nat → Nat) (m : GMap GoString Nat) :
    ∀ A : List (GoString × Nat), ghostMapAuth ℓ.gn 1 m ∗ leaseHolders (GF := GF) ℓ A ⊢
      |==> ∃ m' : GMap GoString Nat, ghostMapAuth ℓ.gn 1 m' ∗ leaseHolders ℓ (A.map fun x => (x.1, f x.2)) ∗
        ⌜(∀ x ∈ A, m.lookup x.1 = some x.2) ∧
          ∀ k n', m'.lookup k = some n' → (∃ n, (k, n) ∈ A ∧ n' = f n) ∨
            (k ∉ A.map Prod.fst ∧ m.lookup k = some n')⌝
  | [] => by
    iintro ⟨Hm, -⟩
    imodintro
    iexists m
    iframe Hm
    unfold leaseHolders
    isplitl []
    · simp only [List.map_nil]; iempintro
    ipureintro
    exact ⟨by simp, fun k n' h => Or.inr ⟨by simp, h⟩⟩
  | x :: A => by
    iintro ⟨Hm, HA⟩
    iunfold leaseHolders at HA
    icases (BigSepL.bigSepL_cons).1 $$ HA with ⟨Hx, HA⟩
    iunfold leaseHolder at Hx
    ihave %Hx0 := ghost_map_lookup $$ Hm Hx
    imod (holders_update ℓ f m A) $$ [$Hm HA] with ⟨%m', Hm, HA, %H⟩
    · unfold leaseHolders; iexact HA
    imod (ghost_map_update (f x.2)) $$ Hm Hx with ⟨Hm, Hx⟩
    imodintro
    iexists _
    iframe Hm
    isplitl
    · unfold leaseHolders
      rw [List.map_cons]
      iapply (BigSepL.bigSepL_cons).2
      isplitl [Hx]
      · unfold leaseHolder; iexact Hx
      · iexact HA
    ipureintro
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Hx0
      · exact H.1 y hy
    · intro k n' hk
      rcases (GMap.lookup_insert_Some m' x.1 k (f x.2) n').1 hk with ⟨rfl, rfl⟩ | ⟨hne, hk⟩
      · exact Or.inl ⟨x.2, by simp, rfl⟩
      · rcases H.2 k n' hk with ⟨n, hn, e⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨n, List.mem_cons_of_mem _ hn, e⟩
        · exact Or.inr ⟨by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨Ne.symm hne, h1⟩, h2⟩

/-- **Every operation keeps the leasing protocol**, given the holders of the tracked keys it isn't free for. A holder's
revision becomes the one the operation made (`heldRev`), and the writer learns what its holders say of the changes its
operation met. -/
theorem leaseR_step (ℓ : LeaseLedger) (op : KVOp) (A : List (GoString × Nat)) (σ : KVState) (hσ : KMStateOk σ)
    (hW : LeasedUnder (fun k => ℓ.pfx <+: k) σ.changes) (hroom : kvRoom σ)
    (hf : ∀ k ∈ ℓ.keys, k ∉ A.map Prod.fst → opFree ℓ.pfx k op) :
    leaseHolders (GF := GF) ℓ A ∗ leaseR ℓ σ.changes ⊢ |==> (leaseR ℓ (kvOpStep op σ).changes ∗
      leaseHolders ℓ (A.map fun x => (x.1, heldRev op σ x.2)) ∗
      ⌜∀ x ∈ A, x.2 ≤ σ.rev ∧ quietLog ℓ.pfx x.1 x.2 σ.log⌝) := by
  iintro ⟨HA, HR⟩
  iunfold leaseR at HR
  icases HR with ⟨%m, Hm, %Hok⟩
  imod (holders_update ℓ (heldRev op σ) m A) $$ [$Hm $HA] with ⟨%m', Hm, HA, %H⟩
  imodintro
  iframe HA
  have hr := hσ.rev
  isplitl
  · unfold leaseR
    iexists m'
    iframe Hm
    ipureintro
    intro k n' hk
    show _ ∧ _ ∧ n' < (kvOpStep op σ).log.length ∧ quietLog ℓ.pfx k n' (kvOpStep op σ).log
    have hlen : (kvOpStep op σ).log.length = (kvOpStep op σ).rev + 1 := by
      rw [(hσ.step op).rev]; simp [KVState.log]
    rcases H.2 k n' hk with ⟨n, hn, rfl⟩ | ⟨hn, hk⟩
    · obtain ⟨h1, h2, h3, h4⟩ := Hok k n (H.1 _ hn)
      simp only [List.length_cons] at h3
      refine ⟨h1, h2, ?_, quietLog_held op hσ h4⟩
      rw [hlen]
      unfold heldRev
      split
      · omega
      · rcases step_log op σ with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    · obtain ⟨h1, h2, h3, h4⟩ := Hok k n' hk
      simp only [List.length_cons] at h3
      refine ⟨h1, h2, ?_, quietLog_free (hf k h1 hn) hσ hW h2 hroom h4⟩
      rw [hlen]
      rcases step_log op σ with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  · ipureintro
    intro x hx
    obtain ⟨-, -, h3, h4⟩ := Hok x.1 x.2 (H.1 x hx)
    simp only [List.length_cons] at h3
    exact ⟨by omega, h4⟩

/-- **The start**: the ledger of a list of distinct data keys, with every key's holder at the start's last revision. -/
theorem leaseR_alloc (pfx : GoString) (keys : List GoString) (hd : keys.Nodup) (hk : ∀ k ∈ keys, LeasingDataKey pfx k)
    (c : List (List Change)) :
    ⊢ |==> ∃ ℓ : LeaseLedger, ⌜ℓ.pfx = pfx ∧ ℓ.keys = keys⌝ ∗ leaseR (GF := GF) ℓ c ∗
      leaseHolders ℓ (keys.map fun k => (k, c.length)) := by
  imod (ghost_map_alloc_empty (GF := GF) (K := GoString) (V := Nat)) with ⟨%γ, Hm⟩
  have key : ∀ ks : List GoString, ks.Nodup → (ghostMapAuth γ 1 (∅ : GMap GoString Nat) : IProp GF) ⊢
      |==> ∃ m : GMap GoString Nat, ghostMapAuth γ 1 m ∗ leaseHolders ⟨pfx, keys, γ⟩ (ks.map fun k => (k, c.length)) ∗
        ⌜∀ k n, m.lookup k = some n → k ∈ ks ∧ n = c.length⌝ := by
    intro ks
    induction ks with
    | nil =>
      intro _
      iintro Hm
      imodintro
      iexists ∅
      iframe Hm
      unfold leaseHolders
      isplitl
      · simp only [List.map_nil]; iempintro
      ipureintro
      intro k n h; simp at h
    | cons k ks ih =>
      intro hnd
      obtain ⟨hk, hnd⟩ := List.nodup_cons.1 hnd
      iintro Hm
      imod (ih hnd) $$ Hm with ⟨%m, Hm, HA, %H⟩
      have hfresh : m.lookup k = none := by
        cases h : m.lookup k with
        | none => rfl
        | some n => exact absurd (H k n h).1 hk
      imod (ghost_map_insert k c.length hfresh) $$ Hm with ⟨Hm, Hk⟩
      imodintro
      iexists _
      iframe Hm
      isplitl
      · unfold leaseHolders
        rw [List.map_cons]
        iapply (BigSepL.bigSepL_cons).2
        isplitl [Hk]
        · unfold leaseHolder; iexact Hk
        · iexact HA
      ipureintro
      intro k' n' h
      rcases (GMap.lookup_insert_Some m k k' c.length n').1 h with ⟨rfl, rfl⟩ | ⟨-, h⟩
      · exact ⟨List.mem_cons_self .., rfl⟩
      · exact ⟨List.mem_cons_of_mem _ (H k' n' h).1, (H k' n' h).2⟩
  imod (key keys hd) $$ Hm with ⟨%m, Hm, HA, %H⟩
  imodintro
  iexists ⟨pfx, keys, γ⟩
  iframe HA
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  unfold leaseR
  iexists m
  iframe Hm
  ipureintro
  intro k n h
  obtain ⟨h1, rfl⟩ := H k n h
  refine ⟨h1, hk k h1, by simp, ?_⟩
  intro j hj hl
  simp only [List.length_cons] at hl
  omega

/-! ## At the adapter -/

/-- **What a holder knows of any log the client saw**: no revision after its own changed the key while its lease record
was there. -/
theorem leaseHolder_log (γ : KMNames) (ℓ : LeaseLedger) (k : GoString) (n : Nat) (L : Log) :
    kmInvR γ (leaseR ℓ) ∗ leaseHolder (GF := GF) ℓ k n ∗ kmLog γ L ⊢
      |={⊤}=> (leaseHolder ℓ k n ∗ ⌜LeasingDataKey ℓ.pfx k ∧ quietLog ℓ.pfx k n L⌝) := by
  iintro ⟨#Hinv, Hh, #HL⟩
  icases (kmLog_lb γ L) $$ HL with ⟨%l, #Hl, %Hp⟩
  imod (kmR_acc γ (leaseR ℓ) l) $$ [$Hinv $Hl] with ⟨%c, HR, %Hc, Hclose⟩
  iunfold leaseR at HR
  icases HR with ⟨%m, Hm, %Hok⟩
  iunfold leaseHolder at Hh
  ihave %Hlk := ghost_map_lookup $$ Hm Hh
  imod Hclose $$ [Hm] with -
  · unfold leaseR; iexists m; iframe Hm; ipureintro; exact Hok
  imodintro
  isplitl
  · unfold leaseHolder; iexact Hh
  ipureintro
  obtain ⟨-, h2, -, h4⟩ := Hok k n Hlk
  exact ⟨h2, h4.prefix (Hp.trans (log_prefix_of Hc.1))⟩

/-- **The write update of a leasing client** (fired at most once): the holders `A` go in, and come back at the
operation's revision, with what they say of the changes it met. -/
theorem leaseR_write_au (γ : KMNames) (ℓ : LeaseLedger) (l0 : List (List Change)) (op : KVOp)
    (A : List (GoString × Nat)) (hW : ∀ l, γ.W l → LeasedUnder (fun k => ℓ.pfx <+: k) l)
    (hkeep : ∀ σ : KVState, KMStateOk σ → γ.W σ.changes → γ.W (kvOpStep op σ).changes)
    (hf : ∀ k ∈ ℓ.keys, k ∉ A.map Prod.fst → opFree ℓ.pfx k op) :
    kmInvR γ (leaseR ℓ) ∗ monoListLbOwn γ.ch l0 ∗ leaseHolders (GF := GF) ℓ A ⊢
      kvOpAu1 γ.kv op (fun σ => iprop(kmWriteQ γ l0 op σ ∗ leaseHolders ℓ (A.map fun x => (x.1, heldRev op σ x.2)) ∗
        ⌜∀ x ∈ A, x.2 ≤ σ.rev ∧ quietLog ℓ.pfx x.1 x.2 σ.log⌝)) := by
  refine kmR_write_au γ (leaseR ℓ) l0 op (leaseHolders ℓ A) _ ?_
  intro σ h1 h2 _ h4
  iintro H
  imod (leaseR_step ℓ op A σ h1 (hW _ h2) h4 hf) $$ H with ⟨HR, HX⟩
  imodintro
  iframe HR HX
  ipureintro; exact hkeep σ h1 h2

/-- The cluster may grant and revoke leases. -/
theorem leaseR_leaseRight (γ : KMNames) (ℓ : LeaseLedger) (hW : ∀ l, γ.W l → LeasedUnder (fun k => ℓ.pfx <+: k) l)
    (hkeep : ∀ op : KVOp, ((∃ id ttl, op = .leaseGrant id ttl) ∨ ∃ id, op = .leaseRevoke id) →
      ∀ σ : KVState, KMStateOk σ → γ.W σ.changes → γ.W (kvOpStep op σ).changes) :
    kmInvR (GF := GF) γ (leaseR ℓ) ⊢ kvLeaseRight γ.kv := by
  refine kvLeaseRight_of_kmR γ (leaseR ℓ) ?_
  intro op hop σ h1 h2 h4
  iintro HR
  imod (leaseR_step ℓ op [] σ h1 (hW _ h2) h4 ?_) $$ [HR] with ⟨HR, -⟩
  · intro k _ _
    rcases hop with ⟨id, ttl, rfl⟩ | ⟨id, rfl⟩ <;> exact trivial
  · iframe HR
    unfold leaseHolders
    iempintro
  imodintro
  iframe HR
  ipureintro; exact hkeep op hop σ h1 h2

end ghost

end Perennial.EtcdGrove.leasing
