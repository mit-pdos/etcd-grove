/-
The transactions the leasing KV sends (`kv.go`, `txn.go`), as a predicate on their models
(`leasingTxn`): what a KV under a leasing KV must accept. Pure; Lean-first (no Rocq counterpart). See
`decisions.md`, "Leasing: the KV premise by transaction shape".

A KV whose history keeps an invariant accepts only transactions that keep it, so `isLeasingKV` asks
its KV for these shapes and no others, as `concurrency.contenderTxn` does for the lock and election
recipes. Two things in a shape are the user's: the operation (or transaction) itself, which the
predicate `U` admits, and nothing else. `leasingOwn` (`U` false) is what leasing sends of its own; a
method that sends a user's write takes the right to its shapes (`keyWrites`, `deleteWrites`,
`isServerTxnOf`) from its caller.

What the shapes do **not** say, because the code does not ensure it: how often a write is sent (`put`
and `delete` may commit one operation twice, `issues/leasing-modify-uncached-once.md`), that a guard's
revision `g` is current (it is this client's entry's, possibly old), or that a range guard covers the
range's lease keys (the range end `"\x00"` of `WithFromKey` becomes `pfx ++ "\x00"`,
`issues/leasing-delete-fromkey-skips-revoke.md`).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.InvEtcdTxnOwn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasing

/-! ## Operations -/

/-- The transaction of the single operation `top`, unconditional: how a put or a delete of the user's
is admitted. -/
def singleTxn (top : TxnOp) : TxnModel := { cmps := [], thenOps := [top], elseOps := [] }

/-- The key and range end an operation writes (`none`: it writes nothing itself). -/
def opTarget : TxnOp → Option (GoString × GoString)
  | .put k _ _ => some (k, [])
  | .putKeep k _ => some (k, [])
  | .putIgnVal k _ => some (k, [])
  | .delete o => some (o.key, o.base.rangeEnd)
  | .get _ => none
  | .txn _ _ _ => none

/-- `top` writes the key `k` and no other. -/
def writesKey (k : GoString) (top : TxnOp) : Prop := opTarget top = some (k, [])

/-- A get of the key `k` alone, at the transaction's revision, that etcd answers as the model says. -/
def latestGet (k : GoString) (o : OpFull) : Prop :=
  o.key = k ∧ o.base.rangeEnd = [] ∧ o.base.rev = W64 0 ∧ o.getExact

/-- **`U` admits deleting** the range `[k, e)` (the key `k` if `e` is empty), whatever the delete's
options: `deleteRangeRPC` sends a delete without the user's options. -/
def admitsDelete (U : TxnModel → Prop) (k e : GoString) : Prop :=
  ∀ o : OpFull, o.t = W64 3 → o.key = k → o.base.rangeEnd = e → U (singleTxn (.delete o))

/-- What `revoke(ctx, key, op)` may commit: a get of `key` (`revokeLeaseKvs`), or an admitted write
of `key`. -/
def revokeOk (U : TxnModel → Prop) (k : GoString) (top : TxnOp) : Prop :=
  (∃ o, top = .get o ∧ latestGet k o) ∨ (writesKey k top ∧ U (singleTxn top))

/-! ## The guards -/

/-- The range end `pfx ++ e` of the lease keys of `[k, e)` (none for a single key). -/
def leaseEnd (pfx e : GoString) : GoString := if e = [] then [] else pfx ++ e

/-- **The guard of a write** to the key `k` (`e` empty) or the range `[k, e)`: its lease keys were
created before revision `g`, or are absent. -/
def leaseGuard (pfx k e : GoString) (g : w64) : CmpModel :=
  compareM (cmpWithRangeM (leaseEnd pfx e) (cmpKeyM .create (pfx ++ k))) .lt (.num g)

theorem leaseGuard_key (pfx k : GoString) (g : w64) :
    leaseGuard pfx k [] g = compareM (cmpKeyM .create (pfx ++ k)) .lt (.num g) := by
  simp [leaseGuard, leaseEnd, cmpWithRangeM, cmpKeyM]

theorem leaseGuard_range (pfx k e : GoString) (g : w64) (he : e ≠ []) :
    leaseGuard pfx k e g =
      compareM (cmpWithRangeM (pfx ++ e) (cmpKeyM .create (pfx ++ k))) .lt (.num g) := by
  simp [leaseGuard, leaseEnd, he]

/-- `gs` has the guard of what the operation `o` writes (`o.t = W64 1`: a get); `G k g`: what is
known of the revision `g` in the guard of a single key `k`. -/
def guardsOp (pfx : GoString) (G : GoString → w64 → Prop) (gs : List CmpModel) (o : OpFull) : Prop :=
  o.t ≠ W64 1 → ∃ g, leaseGuard pfx o.key o.base.rangeEnd g ∈ gs ∧ (o.base.rangeEnd = [] → G o.key g)

/-- `gs` guards those of the first `n` operations of `os` that satisfy `P` (a guard loop's progress). -/
def guardsUpTo (P : OpFull → Prop) (pfx : GoString) (G : GoString → w64 → Prop)
    (gs : List CmpModel) (os : List OpFull) (n : Nat) :
    Prop := ∀ i o, i < n → os[i]? = some o → P o → guardsOp pfx G gs o

theorem guardsUpTo_zero (P : OpFull → Prop) (pfx : GoString) (G : GoString → w64 → Prop)
    (gs : List CmpModel) (os : List OpFull) : guardsUpTo P pfx G gs os 0 := fun _ _ h => absurd h (Nat.not_lt_zero _)

theorem guardsUpTo_step {P : OpFull → Prop} {pfx : GoString} {G : GoString → w64 → Prop}
    {gs gs' : List CmpModel} {os : List OpFull} {n n' : Nat} {o : OpFull}
    (h : guardsUpTo P pfx G gs os n)
    (hs : ∀ c ∈ gs, c ∈ gs') (hi : os[n]? = some o) (ho : P o → guardsOp pfx G gs' o)
    (hn : n' = n + 1) : guardsUpTo P pfx G gs' os n' := by
  intro i o' hlt hi' hP
  by_cases hin : i = n
  · subst hin; rw [hi] at hi'; cases hi'; exact ho hP
  · intro ht
    obtain ⟨g, hg⟩ := h i o' (by omega) hi' hP ht
    exact ⟨g, hs _ hg.1, hg.2⟩

theorem guardsUpTo_all {P : OpFull → Prop} {pfx : GoString} {G : GoString → w64 → Prop}
    {gs : List CmpModel} {os : List OpFull} {n : Nat} (h : guardsUpTo P pfx G gs os n)
    (hn : os.length ≤ n) : ∀ o ∈ os, P o → guardsOp pfx G gs o := by
  intro o ho
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem ho
  exact h i o (by omega) (by rw [List.getElem?_eq_getElem hi, he])

/-- `gs` has a guard for everything the transaction `t` writes, in either branch, and `t` has no
nested transaction (`G`: as in `guardsOp`). -/
def guardsTxn (pfx : GoString) (G : GoString → w64 → Prop) (gs : List CmpModel) (t : TxnModel) : Prop :=
  ∀ op ∈ t.thenOps ++ t.elseOps, (∀ cs ts es, op ≠ .txn cs ts es) ∧
    ∀ k e, opTarget op = some (k, e) → ∃ g, leaseGuard pfx k e g ∈ gs ∧ (e = [] → G k g)

theorem guardsTxn_mono {pfx : GoString} {G G' : GoString → w64 → Prop} {gs : List CmpModel}
    {t : TxnModel} (hG : ∀ k g, G k g → G' k g) (h : guardsTxn pfx G gs t) :
    guardsTxn pfx G' gs t := fun op hop =>
  ⟨(h op hop).1, fun k e hk => let ⟨g, h1, h2⟩ := (h op hop).2 k e hk; ⟨g, h1, fun he => hG k g (h2 he)⟩⟩

/-- `fallback`'s get of the lease keys of `[k, e)`. -/
def leaseKeysGet (pfx k e : GoString) : OpFull :=
  opGetModel (pfx ++ k) [withRangeM (leaseEnd pfx e)]

/-! ## The transactions -/

/-- `acquire`'s transaction for the get `o`, the lease key `lk` and the lease `id`: if the lease
key was never created and the data key has no lease, `o` and put the lease key with `id`; else
`o` and get the lease key. -/
def acquireTxn (key lk : GoString) (id : w64) (o : OpFull) : TxnModel :=
  { cmps := [compareM (cmpKeyM .create lk) .eq (.num (W64 0)),
             compareM (cmpKeyM .lease key) .eq (.num (W64 0))],
    thenOps := [.get o, .put lk [] id],
    elseOps := [.get o, .get (opGetModel lk [])] }

/-- The `Op` of `deleteRangeRPC`'s delete, `OpDelete(key, WithRange(end))`. -/
def rangeDeleteOp (key e : GoString) : OpFull := opDeleteModel key [withRangeM e]

/-- `deleteRangeRPC`'s transaction: the keys-only get and the delete of `[key, e)`, if every lease
key of `[pfx ++ key, pfx ++ e)` was created at or before `m`. -/
def drpcTxn (pfx key e : GoString) (m : w64) : TxnModel :=
  { cmps := [compareM (cmpWithRangeM (pfx ++ e) (cmpKeyM .create (pfx ++ key))) .lt (.num (m + W64 1))],
    thenOps := [.get (opGetModel key [withRangeM e, withKeysOnlyM]), .delete (rangeDeleteOp key e)],
    elseOps := [] }

/-- `rescind`'s transaction: delete the lease record of `k` if it was created before `g`. -/
abbrev rescindTxn (pfx k : GoString) (g : w64) : TxnModel :=
  { cmps := [leaseGuard pfx k [] g], thenOps := [.delete (opDeleteModel (pfx ++ k) [])], elseOps := [] }

/-- **What the leasing KV with lease prefix `pfx` commits**, its user's writes admitted by `U`. -/
inductive leasingTxn (pfx : GoString) (U : TxnModel → Prop) : TxnModel → Prop
  /-- `acquire`: put the lease key of `k` with this client's lease, if it does not exist. -/
  | acquire (k : GoString) (id : w64) (o : OpFull) (hid : id ≠ W64 0) (ho : latestGet k o) :
      leasingTxn pfx U (acquireTxn k (pfx ++ k) id o)
  /-- `tryModifyOp`: a guarded write of the key `k`. -/
  | modify (k : GoString) (top : TxnOp) (g : w64) (hw : writesKey k top) (hU : U (singleTxn top)) :
      leasingTxn pfx U { cmps := [leaseGuard pfx k [] g], thenOps := [top], elseOps := [] }
  /-- `revoke`: the same (or a get of `k`), else mark the lease key, which keeps its lease. -/
  | revoke (k : GoString) (top : TxnOp) (g : w64) (h : revokeOk U k top) :
      leasingTxn pfx U { cmps := [leaseGuard pfx k [] g], thenOps := [top],
                         elseOps := [.putKeep (pfx ++ k) go!"REVOKE"] }
  /-- `deleteRangeRPC`: a guarded delete of the range `[k, e)`. -/
  | deleteRange (k e : GoString) (m : w64) (he : e ≠ []) (hU : admitsDelete U k e) :
      leasingTxn pfx U (drpcTxn pfx k e m)
  /-- `rescind`: delete the lease key of `k`, if created before `g`. -/
  | rescind (k : GoString) (g : w64) : leasingTxn pfx U (rescindTxn pfx k g)
  /-- `serverTxn`: the user's transaction nested, every write guarded, else gets of lease keys. -/
  | user (t : TxnModel) (gs : List CmpModel) (fs : List OpFull) (hU : U t)
      (hg : guardsTxn pfx (fun _ _ => True) gs t) (hf : ∀ f ∈ fs, ∃ k e, f = leaseKeysGet pfx k e) :
      leasingTxn pfx U { cmps := gs, thenOps := [.txn t.cmps t.thenOps t.elseOps],
                         elseOps := fs.map .get }

/-- `t` is what `serverTxn` sends for the user's transaction `u`: nested, every write guarded, else
gets of lease keys (`leasingTxn.user`'s shape). `G`: what is known of the guards' revisions. -/
def isServerTxnOf (pfx : GoString) (G : GoString → w64 → Prop) (u t : TxnModel) : Prop :=
  ∃ (gs : List CmpModel) (fs : List OpFull),
    t = { cmps := gs, thenOps := [.txn u.cmps u.thenOps u.elseOps], elseOps := fs.map .get } ∧
    guardsTxn pfx G gs u ∧ ∀ f ∈ fs, ∃ k e, f = leaseKeysGet pfx k e

theorem isServerTxnOf.leasing {pfx : GoString} {G : GoString → w64 → Prop} {U : TxnModel → Prop} {u t : TxnModel}
    (h : isServerTxnOf pfx G u t) (hU : U u) : leasingTxn pfx U t := by
  obtain ⟨gs, fs, rfl, hg, hf⟩ := h
  exact .user u gs fs hU (guardsTxn_mono (fun _ _ _ => trivial) hg) hf

/-- What leasing sends of its own: `acquire`, `rescind`, and `revoke` with a get. -/
abbrev leasingOwn (pfx : GoString) : TxnModel → Prop := leasingTxn pfx (fun _ => False)

/-- `tryModifyOp`'s transaction. -/
abbrev modifyTxn (pfx k : GoString) (top : TxnOp) (g : w64) : TxnModel :=
  { cmps := [leaseGuard pfx k [] g], thenOps := [top], elseOps := [] }

/-- `revoke`'s transaction. -/
abbrev revokeTxn (pfx k : GoString) (top : TxnOp) (g : w64) : TxnModel :=
  { cmps := [leaseGuard pfx k [] g], thenOps := [top], elseOps := [.putKeep (pfx ++ k) go!"REVOKE"] }

/-- **What a put or delete `top` of the single key `k` sends**: `tryModifyOp`'s and `revoke`'s
transactions, with guards whose revisions `g` satisfy `G k g`. -/
def keyWrites (pfx k : GoString) (top : TxnOp) (G : GoString → w64 → Prop) (t : TxnModel) : Prop :=
  ∃ g, G k g ∧ (t = modifyTxn pfx k top g ∨ t = revokeTxn pfx k top g)

/-- **What a delete `o` sends**: `keyWrites` for a single key; for a range `deleteRangeRPC`'s
transaction, guarded at any revision. -/
def deleteWrites (pfx : GoString) (o : OpFull) (G : GoString → w64 → Prop) (t : TxnModel) : Prop :=
  (o.base.rangeEnd = [] ∧ keyWrites pfx o.key (.delete o) G t) ∨
    (o.base.rangeEnd ≠ [] ∧ ∃ m, t = drpcTxn pfx o.key o.base.rangeEnd m)

theorem keyWrites.leasing {pfx k : GoString} {top : TxnOp} {G : GoString → w64 → Prop} {t : TxnModel}
    {U : TxnModel → Prop} (h : keyWrites pfx k top G t) (hw : writesKey k top)
    (hU : U (singleTxn top)) : leasingTxn pfx U t := by
  obtain ⟨g, -, rfl | rfl⟩ := h
  · exact .modify k top g hw hU
  · exact .revoke k top g (Or.inr ⟨hw, hU⟩)

theorem deleteWrites.leasing {pfx : GoString} {o : OpFull} {G : GoString → w64 → Prop} {t : TxnModel}
    {U : TxnModel → Prop} (h : deleteWrites pfx o G t) (ho : o.t = W64 3)
    (hU : admitsDelete U o.key o.base.rangeEnd) : leasingTxn pfx U t := by
  rcases h with ⟨he, h⟩ | ⟨he, m, rfl⟩
  · exact h.leasing (by simp only [writesKey, opTarget, he]) (hU o ho rfl rfl)
  · exact .deleteRange _ _ m he hU

/-- Admitting more user writes admits more transactions. -/
theorem leasingTxn_mono {pfx : GoString} {U V : TxnModel → Prop} (h : ∀ t, U t → V t) {t : TxnModel}
    (ht : leasingTxn pfx U t) : leasingTxn pfx V t := by
  cases ht with
  | acquire k id o hid ho => exact .acquire k id o hid ho
  | modify k top g hw hU => exact .modify k top g hw (h _ hU)
  | revoke k top g hr => exact .revoke k top g (hr.imp_right fun ⟨a, b⟩ => ⟨a, h _ b⟩)
  | deleteRange k e m he hU => exact .deleteRange k e m he fun o a b c => h _ (hU o a b c)
  | rescind k g => exact .rescind k g
  | user t gs fs hU hg hf => exact .user t gs fs (h _ hU) hg hf

/-! ## Laws the proofs use -/

/-- `OpGet(k)` is a get of `k` alone. -/
theorem latestGet_opGet (k : GoString) : latestGet k (opGetModel k []) := by
  refine ⟨by simp [op_simps], by simp [op_simps], by simp [op_simps], ?_⟩
  simp [OpFull.getExact, op_simps] <;> word

/-- `OpGet(k)` is one etcd answers as the model says. -/
theorem opGet_served (k : GoString) : (opGetModel k []).getServed :=
  ⟨(latestGet_opGet k).2.2.2, by simp [op_simps]⟩

/-- A put a transaction can run writes its key alone. -/
theorem writesKey_put {o : OpFull} {top : TxnOp} (h : txnOpOf o = some top) (ht : o.t = W64 2) :
    writesKey o.key top := by
  unfold txnOpOf at h
  rw [ht] at h
  simp only [show W64 2 ≠ W64 1 by decide, ↓reduceIte] at h
  repeat' split at h
  all_goals first
    | (simp only [Option.some.injEq] at h; subst h; rfl)
    | cases h

/-- An operation that writes its key alone is a put or a delete. -/
theorem writesKey_kind {o : OpFull} {top : TxnOp} (h : txnOpOf o = some top)
    (hw : writesKey o.key top) : o.t = W64 2 ∨ o.t = W64 3 := by
  by_cases h1 : o.t = W64 1
  · unfold txnOpOf at h
    rw [if_pos h1] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; cases hw
    · cases h
  by_cases h2 : o.t = W64 2
  · exact Or.inl h2
  unfold txnOpOf at h
  rw [if_neg h1, if_neg h2] at h
  split at h
  · exact Or.inr (by assumption)
  · cases h

/-- An operation that is not a get writes what its `Op` names (a put has no range end). -/
theorem opTarget_of {o : OpFull} {op : TxnOp} (h : txnOpOf o = some op)
    (hp : o.t = W64 2 → o.base.rangeEnd = []) {k e : GoString} (hk : opTarget op = some (k, e)) :
    o.t ≠ W64 1 ∧ k = o.key ∧ e = o.base.rangeEnd := by
  by_cases h1 : o.t = W64 1
  · unfold txnOpOf at h
    rw [if_pos h1] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; cases hk
    · cases h
  by_cases h2 : o.t = W64 2
  · have hw : opTarget op = some (o.key, []) := writesKey_put h h2
    rw [hw] at hk
    simp only [Option.some.injEq, Prod.mk.injEq] at hk
    exact ⟨h1, hk.1.symm, by rw [hp h2]; exact hk.2.symm⟩
  unfold txnOpOf at h
  rw [if_neg h1, if_neg h2] at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    simp only [opTarget, Option.some.injEq, Prod.mk.injEq] at hk
    exact ⟨h1, hk.1.symm, hk.2.symm⟩
  · cases h

/-- **The guards of the operations guard the transaction** they make. -/
theorem guardsTxn_of (pfx : GoString) (G : GoString → w64 → Prop) (gs : List CmpModel) (cs : List CmpModel)
    (os1 os2 : List OpFull) (tops eops : List TxnOp)
    (h1 : os1.mapM txnOpOf = some tops) (h2 : os2.mapM txnOpOf = some eops)
    (hp : ∀ o ∈ os1 ++ os2, o.t = W64 2 → o.base.rangeEnd = [])
    (hg : ∀ o ∈ os1 ++ os2, guardsOp pfx G gs o) :
    guardsTxn pfx G gs { cmps := cs, thenOps := tops, elseOps := eops } := by
  have hm : ∀ (os : List OpFull) (ops : List TxnOp), os.mapM txnOpOf = some ops →
      ∀ op ∈ ops, ∃ o ∈ os, txnOpOf o = some op := by
    intro os
    induction os with
    | nil => intro ops h; simp at h; subst h; simp
    | cons o os ih =>
      intro ops h
      cases ha : txnOpOf o with
      | none => simp [ha] at h
      | some a =>
        cases hb : os.mapM txnOpOf with
        | none => simp [ha, hb] at h
        | some l =>
          simp [ha, hb] at h
          subst h
          intro op hop
          rcases List.mem_cons.1 hop with rfl | hop
          · exact ⟨o, List.mem_cons_self, ha⟩
          · obtain ⟨o', ho', he⟩ := ih l hb op hop
            exact ⟨o', List.mem_cons_of_mem _ ho', he⟩
  intro op hop
  obtain ⟨o, ho, hop'⟩ : ∃ o ∈ os1 ++ os2, txnOpOf o = some op := by
    rcases List.mem_append.1 hop with h | h
    · obtain ⟨o, ho, he⟩ := hm os1 tops h1 op h
      exact ⟨o, List.mem_append_left _ ho, he⟩
    · obtain ⟨o, ho, he⟩ := hm os2 eops h2 op h
      exact ⟨o, List.mem_append_right _ ho, he⟩
  constructor
  · intro cs ts es he
    subst he
    unfold txnOpOf at hop'
    repeat' split at hop'
    all_goals cases hop'
  · intro k e hk
    obtain ⟨hn, rfl, rfl⟩ := opTarget_of hop' (hp o ho) hk
    exact hg o ho hn

end leasing
end EtcdGrove
end Perennial
