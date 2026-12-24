/-
An MVCC invariant for a set of protected keys. Each revision puts at most one
distinct protected key. Unrelated keys may be written together.
Any number of deletions, including a lease revocation, can share a revision.
The property is preserved by the mutex and election operations at the client
adapter's per-operation update. Unrestricted multi-key transactions can
violate it.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvFence
public import Proof.go_etcd_io.etcd.client.v3.EtcdModelKV
public import Proof.go_etcd_io.etcd.client.v3.TxnRefusal

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI mvcc txn client

variable (P : GoString → Prop)

/-- All protected puts at a revision name the same key. -/
def onePutKey (cs : List Change) : Prop :=
  ∃ k, ∀ k' v l, Change.put k' v l ∈ cs → P k' → k' = k

def onePutLog (L : Log) : Prop := ∀ cs ∈ L, onePutKey P cs

theorem onePutKey_nil : onePutKey P [] := by
  exact ⟨[], by simp⟩

theorem onePutKey_singleton (c : Change) : onePutKey P [c] := by
  cases c with
  | del _ => exact ⟨[], by simp⟩
  | put k _ _ => exact ⟨k, by simp_all⟩

theorem onePutKey_deletes (s : List EtcdKv) :
    onePutKey P (s.map fun v => Change.del v.key) := by
  exact ⟨[], by simp⟩

theorem onePutLog_init : onePutLog P [[]] := by
  simpa [onePutLog] using onePutKey_nil P

theorem onePutLog_commit (σ : KVState) (cs : List Change)
    (h : onePutLog P σ.changes) (hc : onePutKey P cs) :
    onePutLog P (σ.commit cs).changes := by
  unfold KVState.commit
  split
  · exact h
  intro ds hd
  rcases List.mem_append.mp hd with hd | hd
  · exact h _ hd
  · rwa [List.mem_singleton.mp hd]

/-- The concrete transactions of a mutex or election, as received by
the server after the client converts the operations for the wire. -/
inductive fenceWrite : TxnModel → Prop
  | acquire (pfx k id) : fenceWrite (txnWireOf (acquireTxn pfx k id))
  | campaign (k v id) : fenceWrite (txnWireOf (campaignTxn k v id))
  | proclaim (k c v id) : fenceWrite (txnWireOf (proclaimTxn k c v id))
  | resign (k c) : fenceWrite (txnWireOf (resignTxn k c))
  | check (k₁ k₂ c₁ c₂) : fenceWrite (txnWireOf (fenceTxn k₁ k₂ c₁ c₂))

mutual
/-- A put by a nested operation must have come from a put in its syntax.
The server selects nested branches from the transaction's initial state. -/
theorem srvOp_put_mem (s₀ : List EtcdKv) (r : w64) (k v : GoString) (l : w64) :
    ∀ (s : List EtcdKv) (op : TxnOp),
      Change.put k v l ∈ (srvOp s₀ r s op).1 → k ∈ opPutKeys op
  | s, .txn cs ts es, hp => by
    simp only [opPutKeys, List.mem_append]
    cases h : cs.all (cmpHolds s₀)
    · simp only [srvOp, h] at hp
      exact .inr (srvOps_put_mem s₀ r k v l s es hp)
    · simp only [srvOp, h] at hp
      exact .inl (srvOps_put_mem s₀ r k v l s ts hp)
  | _, .get _, hp => by simp [srvOp] at hp
  | _, .delete _, hp => by simp [srvOp] at hp
  | _, .put .., hp | _, .putKeep .., hp | _, .putIgnVal .., hp => by
    simp [srvOp] at hp
    simp [opPutKeys, hp.1]

theorem srvOps_put_mem (s₀ : List EtcdKv) (r : w64) (k v : GoString) (l : w64) :
    ∀ (s : List EtcdKv) (ops : List TxnOp),
      Change.put k v l ∈ (srvOps s₀ r s ops).1 → k ∈ opsPutKeys ops
  | _, [], hp => by simp [srvOps] at hp
  | s, op :: ops, hp => by
    simp only [srvOps, List.mem_append] at hp
    simp only [opsPutKeys, List.mem_append]
    rcases hp with h | h
    · exact .inl (srvOp_put_mem s₀ r k v l s op h)
    · exact .inr (srvOps_put_mem s₀ r k v l _ ops h)
end

/-- Sufficient at each top-level branch. Reads and deletes can name any keys.
The set of put targets includes every nested branch and both ignore options. -/
def onePutTxn (t : TxnModel) : Prop :=
  ∀ b, ∃ k, ∀ k' ∈ opsPutKeys (t.branch b), P k' → k' = k

theorem onePutTxn_run (t : TxnModel) (h : onePutTxn P t) (r : w64) (s : List EtcdKv) :
    onePutKey P (srvRunTxn r s t).2.1 := by
  obtain ⟨k, hk⟩ := h (txnOk s t)
  exact ⟨k, fun k' v l hp => hk k' (srvOps_put_mem s r k' v l s _ hp)⟩

/-- The mutex and election satisfy the condition for every protected set. -/
theorem fenceWrite_onePutTxn (t : TxnModel) (h : fenceWrite t) : onePutTxn P t := by
  intro b
  cases b <;> cases h <;>
    simp [TxnModel.branch, acquireTxn, campaignTxn, proclaimTxn, resignTxn, fenceTxn,
      txnWireOf, opWire, opsPutKeys, opPutKeys] <;>
    exact ⟨_, fun _ => rfl⟩

mutual
theorem opPutKeys_wire : ∀ op, opPutKeys (opWire op) = opPutKeys op
  | .txn cs ts es => by
    rw [opWire]
    simp only [List.attach_map_val]
    rw [opPutKeys, opPutKeys, opsPutKeys_wire ts, opsPutKeys_wire es]
  | .get _ | .delete _ | .put .. | .putKeep .. | .putIgnVal .. => by simp [opWire, opPutKeys]

theorem opsPutKeys_wire : ∀ ops, opsPutKeys (ops.map opWire) = opsPutKeys ops
  | [] => rfl
  | op :: ops => by rw [List.map_cons, opsPutKeys, opPutKeys_wire, opsPutKeys_wire ops, opsPutKeys]
end

/-- A client transaction that puts only unprotected keys can put any number
of them, even in nested transactions. The wire conversion preserves its targets. -/
theorem onePutTxn_disjoint (t : TxnModel)
    (h : ∀ k ∈ opsPutKeys t.thenOps ++ opsPutKeys t.elseOps, ¬ P k) :
    onePutTxn P (txnWireOf t) := by
  intro b
  refine ⟨[], fun k hk hP => False.elim (h k ?_ hP)⟩
  cases b <;> simp only [TxnModel.branch, txnWireOf, Bool.false_eq_true, ↓reduceIte,
    opsPutKeys_wire] at hk
  · exact List.mem_append_right _ hk
  · exact List.mem_append_left _ hk

/-- Direct puts, reads, deletes and lease operations need no restriction.
Only transactions can commit puts to several keys at the same revision. -/
def fenceOp : KVOp → Prop
  | .txn t => onePutTxn P t
  | _ => True

theorem onePutLog_step (op : KVOp) (hop : fenceOp P op) (σ : KVState) (h : onePutLog P σ.changes) :
    onePutLog P (kvOpStep op σ).changes := by
  cases op with
  | range _ => exact h
  | put o =>
    simp only [kvOpStep]
    split
    · exact h
    split
    · exact h
    exact onePutLog_commit P σ _ h (onePutKey_singleton P _)
  | deleteRange o => exact onePutLog_commit P σ _ h (onePutKey_deletes P _)
  | txn t =>
    simp only [kvOpStep]
    split
    · exact onePutLog_commit P σ _ h (onePutTxn_run P t hop _ _)
    exact h
  | leaseGrant id ttl =>
    simp only [kvOpStep]
    split <;> exact h
  | leaseRevoke id =>
    simp only [kvOpStep]
    split
    · exact onePutLog_commit P σ (revokeChanges σ.kvs id) h (onePutKey_deletes P _)
    exact h

/-- Arbitrary client transactions preserve the log when all put targets
avoid the protected set. No lease, read, or deletion restriction is needed. -/
theorem onePutLog_disjoint_txn (t : TxnModel)
    (hd : ∀ k ∈ opsPutKeys t.thenOps ++ opsPutKeys t.elseOps, ¬ P k)
    (σ : KVState) (h : onePutLog P σ.changes) :
    onePutLog P (kvOpStep (.txn (txnWireOf t)) σ).changes :=
  onePutLog_step P (.txn (txnWireOf t)) (onePutTxn_disjoint P t hd) σ h

/-- A key either kept its creation revision or was created by a put in
this batch. Retain the actual change even for a key later overwritten. -/
theorem creation_source (r : w64) :
    ∀ (cs : List Change) (s : List EtcdKv) (v : EtcdKv), v ∈ applyChanges r s cs →
      (∃ w ∈ s, w.key = v.key ∧ w.createRev = v.createRev) ∨
        (v.createRev = r ∧ ∃ val l, Change.put v.key val l ∈ cs)
  | [], _, v, hv => .inl ⟨v, hv, rfl, rfl⟩
  | c :: cs, s, v, hv => by
    rw [applyChanges_cons] at hv
    rcases creation_source r cs _ v hv with ⟨u, hu, hk, hc⟩ | ⟨he, val, l, hp⟩
    · cases c with
      | del _ => exact .inl ⟨u, (mem_applyChange_del hu).1, hk, hc⟩
      | put k val l =>
        rcases mem_putKv hu with hu | ⟨huk, -, ⟨w, hw, hwk, hwc, -⟩ | ⟨huc, -⟩⟩
        · exact .inl ⟨u, hu, hk, hc⟩
        · exact .inl ⟨w, hw, by rw [hwk, ← huk, hk], by rw [← hwc, hc]⟩
        · exact .inr ⟨hc.symm.trans huc, val, l, by rw [← hk, huk]; exact List.mem_cons_self⟩
    · exact .inr ⟨he, val, l, List.mem_cons_of_mem _ hp⟩

/-- A record in the state at r names the revision of a real put to its key. -/
theorem creation_put (L : Log) (hlen : L.length < 2 ^ 63) :
    ∀ r, r < L.length → ∀ v ∈ stateAt L r, ∃ cs val l,
      L[uint.nat v.createRev]? = some cs ∧ Change.put v.key val l ∈ cs
  | 0, hr, v, hv => by
    rw [stateAt_zero L hr] at hv
    rcases creation_source _ _ _ _ hv with ⟨_, h, -⟩ | ⟨he, val, l, hp⟩
    · simp at h
    · exact ⟨_, val, l, by rw [he]; exact List.getElem?_eq_getElem hr, hp⟩
  | j + 1, hr, v, hv => by
    rw [stateAt_succ L j hr] at hv
    rcases creation_source _ _ _ _ hv with ⟨w, hw, hk, hc⟩ | ⟨he, val, l, hp⟩
    · rw [← hk, ← hc]
      exact creation_put L hlen j (by omega) w hw
    · exact ⟨_, val, l, by rw [he, hl_nat_W64 _ (by omega)]; exact List.getElem?_eq_getElem hr, hp⟩

/-- Two states from the same history, even from different revisions, cannot
attribute one creation revision to different protected keys. -/
theorem onePutLog_same_key (L : Log) (hlen : L.length < 2 ^ 63) (h : onePutLog P L)
    (r₁ r₂ : Nat) (h₁ : r₁ < L.length) (h₂ : r₂ < L.length)
    (v₁ v₂ : EtcdKv) (hv₁ : v₁ ∈ stateAt L r₁) (hv₂ : v₂ ∈ stateAt L r₂)
    (hp₁ : P v₁.key) (hp₂ : P v₂.key) (hc : v₁.createRev = v₂.createRev) : v₁.key = v₂.key := by
  obtain ⟨cs, val₁, l₁, hcs, hput₁⟩ := creation_put L hlen r₁ h₁ v₁ hv₁
  obtain ⟨ds, val₂, l₂, hds, hput₂⟩ := creation_put L hlen r₂ h₂ v₂ hv₂
  rw [← hc, hcs] at hds
  cases hds
  obtain ⟨k, hk⟩ := h cs (List.mem_of_getElem? hcs)
  exact (hk _ val₁ l₁ hput₁ hp₁).trans (hk _ val₂ l₂ hput₂ hp₂).symm

section adapter
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- Install the history property on the initial KV state. -/
theorem fenceInv_alloc (γk : KVNames) (σ : KVState) (h : σ.changes = [[]])
    (hs : KMStateOk σ) :
    etcdKV (GF := GF) γk σ ⊢ |={⊤}=> ∃ γ : KMNames,
      ⌜γ.kv = γk ∧ γ.W = onePutLog P⌝ ∗ kmInv γ ∗ monoListLbOwn γ.ch σ.changes :=
  kmInv_alloc γk σ (onePutLog P) (by rw [h]; exact onePutLog_init P) hs

/-- The atomic update for each permitted writer. This uses the per-operation
adapter because arbitrary transactions can put several keys at once. -/
theorem fence_write_au (γ : KMNames) (hW : γ.W = onePutLog P) (l₀ : Log)
    (op : KVOp) (hop : fenceOp P op) :
    kmInv (GF := GF) γ ∗ monoListLbOwn γ.ch l₀ ⊢ kvOpAu1 γ.kv op (kmWriteQ γ l₀ op) :=
  km_write_au γ l₀ op (by rw [hW]; exact onePutLog_step P op hop)

/-- Resolve the creation revisions in two observations against the longer
observed log, then open the adapter invariant to read its history property. -/
theorem km_same_creation (γ : KMNames) (hW : γ.W = onePutLog P)
    (pfx k₁ k₂ : GoString) (c r₁ r₂ : w64) (s₁ s₂ : List EtcdKv)
    (hP₁ : P k₁) (hP₂ : P k₂)
    (hk₁ : HasKeyAt k₁ c s₁) (hk₂ : HasKeyAt k₂ c s₂) :
    kmInv (GF := GF) γ ∗ kmEtcdState γ r₁ pfx s₁ ∗ kmEtcdState γ r₂ pfx s₂ ⊢
      |={⊤}=> ⌜k₁ = k₂⌝ := by
  unfold kmEtcdState
  iintro ⟨#Hinv, ⟨%L₁, #H₁, %h₁⟩, ⟨%L₂, #H₂, %h₂⟩⟩
  ihave %H := kmLog_two γ L₁ L₂ $$ [$H₁ $H₂]
  obtain ⟨L, hp₁, hp₂, -, hlen, -, he⟩ := H
  ihave #HL : kmLog (GF := GF) γ L $$ []
  · rcases he with rfl | rfl
    · iexact H₁
    · iexact H₂
  imod kmLog_W γ L $$ Hinv HL with %HW
  imodintro
  ipureintro
  obtain ⟨cs, hcs, hp⟩ := HW
  rw [hW] at hcs
  have h : onePutLog P L := by
    intro ds hd
    rcases List.mem_cons.mp (hp.subset hd) with rfl | hm
    · exact onePutKey_nil P
    exact hcs _ hm
  obtain ⟨hpos₁, hlt₁, rfl⟩ := h₁
  obtain ⟨hpos₂, hlt₂, rfl⟩ := h₂
  obtain ⟨v₁, hv₁, hvk₁, hvc₁⟩ := hk₁
  obtain ⟨v₂, hv₂, hvk₂, hvc₂⟩ := hk₂
  have hm₁ := (mem_underPfx.mp hv₁).1
  have hm₂ := (mem_underPfx.mp hv₂).1
  have hr₁ : (sint.Z r₁).toNat < L₁.length := by omega
  have hr₂ : (sint.Z r₂).toNat < L₂.length := by omega
  rw [← stateAt_of_prefix hp₁ hr₁] at hm₁
  rw [← stateAt_of_prefix hp₂ hr₂] at hm₂
  rw [← hvk₁, ← hvk₂]
  exact onePutLog_same_key P L hlen h _ _ (Nat.lt_of_lt_of_le hr₁ hp₁.length_le)
    (Nat.lt_of_lt_of_le hr₂ hp₂.length_le) v₁ v₂ hm₁ hm₂ (hvk₁.symm ▸ hP₁) (hvk₂.symm ▸ hP₂)
    (hvc₁.trans hvc₂.symm)

/-- Distinct leases give distinct creation revisions even when both
transactions reuse keys. This conclusion uses the actual write history. -/
theorem km_acquisition_distinct (γ : KMNames) (hW : γ.W = onePutLog P)
    (pfx k₁ k₂ : GoString) (id₁ id₂ c₁ c₂ : w64)
    (hP₁ : P k₁) (hP₂ : P k₂)
    (t₁ t₂ : Loc) (b₁ b₂ : Bool) (hid : id₁ ≠ id₂) :
    kmInv (GF := GF) γ ∗ acquisition (EM := etcdModelOfKV γ) pfx k₁ id₁ c₁ t₁ b₁ ∗
      acquisition (EM := etcdModelOfKV γ) pfx k₂ id₂ c₂ t₂ b₂ ⊢ |={⊤}=> ⌜c₁ ≠ c₂⌝ := by
  unfold acquisition acquisitionState
  rw [etcdModelOfKV_etcdState]
  iintro ⟨#Hinv, ⟨%hk₁, -, %r₁, %s₁, #Hs₁, %Hk₁, -⟩, ⟨%hk₂, -, %r₂, %s₂, #Hs₂, %Hk₂, -⟩⟩
  by_cases he : c₁ = c₂
  · subst c₂
    imod km_same_creation P γ hW pfx k₁ k₂ c₁ r₁ r₂ s₁ s₂ hP₁ hP₂ Hk₁ Hk₂ $$ [$Hinv $Hs₁ $Hs₂] with %He
    exact absurd (sessionKey_injective pfx id₁ id₂ (hk₁.symm.trans (He.trans hk₂))) hid
  imodintro; ipureintro; exact he

/-- With both keys protected in the adapter's log, double guard success
is excluded without any freshness assumption on either acquisition. -/
theorem km_fenceTxn_exclusion (γ : KMNames) (hW : γ.W = onePutLog P)
    (pfx k₁ k₂ : GoString) (id₁ id₂ c₁ c₂ R₁ R₂ lo : w64)
    (hP₁ : P k₁) (hP₂ : P k₂)
    (t₁ t₂ : Loc) (b₁ b₂ : Bool) (resp : Loc) (err : GoInterface) (hid : id₁ ≠ id₂)
    (h₁ : sint.Z R₁ ≤ sint.Z lo) (h₂ : sint.Z R₂ ≤ sint.Z lo) :
    kmInv (GF := GF) γ ∗
      (fenceAt (EM := etcdModelOfKV γ) pfx c₁ R₁ ∗
        acquisition (EM := etcdModelOfKV γ) pfx k₁ id₁ c₁ t₁ b₁) ∗
      (fenceAt (EM := etcdModelOfKV γ) pfx c₂ R₂ ∗
        acquisition (EM := etcdModelOfKV γ) pfx k₂ id₂ c₂ t₂ b₂) ∗
      txnCommitResult (EM := etcdModelOfKV γ) pfx lo (fenceTxn k₁ k₂ c₁ c₂) resp err ⊢
      |={⊤}=> ⌜err ≠ GoInterface.nil⌝ ∨ (⌜err = GoInterface.nil⌝ ∗
        structFieldRef go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse go!"Succeeded" resp ↦□ false) := by
  iintro ⟨#Hinv, ⟨#H₁, A₁⟩, ⟨#H₂, A₂⟩, Hres⟩
  imod km_acquisition_distinct P γ hW pfx k₁ k₂ id₁ id₂ c₁ c₂ hP₁ hP₂ t₁ t₂ b₁ b₂ hid $$
    [$Hinv $A₁ $A₂] with %Hne
  imodintro
  iapply fenceTxn_exclusion (EM := etcdModelOfKV γ) pfx k₁ k₂ c₁ c₂ R₁ R₂ lo resp err Hne h₁ h₂
  iframe H₁ H₂ Hres

end adapter
end concurrency
end EtcdGrove
end Perennial
