/-
The MVCC history of clients that put at most one distinct key per revision.
Any number of deletions, including a lease revocation, can share a revision.
The property is preserved by the mutex and election operations at the client
adapter's per-operation update. Unrestricted multi-key transactions can
violate it.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvFence
public import Proof.go_etcd_io.etcd.client.v3.EtcdModelKV
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI mvcc txn client

/-- All puts at a revision name the same key. -/
def onePutKey (cs : List Change) : Prop :=
  ∃ k, ∀ k' v l, Change.put k' v l ∈ cs → k' = k

def onePutLog (L : Log) : Prop := ∀ cs ∈ L, onePutKey cs

theorem onePutKey_nil : onePutKey [] := by
  exact ⟨[], by simp⟩

theorem onePutKey_singleton (c : Change) : onePutKey [c] := by
  cases c with
  | del _ => exact ⟨[], by simp⟩
  | put k _ _ => exact ⟨k, by simp_all⟩

theorem onePutKey_deletes (s : List EtcdKv) :
    onePutKey (s.map fun v => Change.del v.key) := by
  exact ⟨[], by simp⟩

theorem onePutLog_init : onePutLog [[]] := by
  simpa [onePutLog] using onePutKey_nil

theorem onePutLog_commit (σ : KVState) (cs : List Change)
    (h : onePutLog σ.changes) (hc : onePutKey cs) :
    onePutLog (σ.commit cs).changes := by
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

theorem fenceWrite_onePutKey (t : TxnModel) (h : fenceWrite t) (r : w64) (s : List EtcdKv) :
    onePutKey (srvRunTxn r s t).2.1 := by
  unfold srvRunTxn TxnModel.branch
  dsimp only
  split <;> cases h <;>
    simp only [acquireTxn, campaignTxn, proclaimTxn, resignTxn, fenceTxn,
      txnWireOf, List.map_cons, List.map_nil, opWire, srvOps, srvOp, List.append_nil] <;>
    first | exact onePutKey_nil | exact onePutKey_singleton _ | exact onePutKey_deletes _

/-- Direct puts, reads, deletes and lease operations need no restriction.
Only transactions can commit puts to several keys at the same revision. -/
def fenceOp : KVOp → Prop
  | .txn t => fenceWrite t
  | _ => True

theorem onePutLog_step (op : KVOp) (hop : fenceOp op) (σ : KVState) (h : onePutLog σ.changes) :
    onePutLog (kvOpStep op σ).changes := by
  cases op with
  | range _ => exact h
  | put o =>
    simp only [kvOpStep]
    split
    · exact h
    split
    · exact h
    exact onePutLog_commit σ _ h (onePutKey_singleton _)
  | deleteRange o => exact onePutLog_commit σ _ h (onePutKey_deletes _)
  | txn t =>
    simp only [kvOpStep]
    split
    · exact onePutLog_commit σ _ h (fenceWrite_onePutKey t hop _ _)
    exact h
  | leaseGrant id ttl =>
    simp only [kvOpStep]
    split <;> exact h
  | leaseRevoke id =>
    simp only [kvOpStep]
    split
    · exact onePutLog_commit σ (revokeChanges σ.kvs id) h (onePutKey_deletes _)
    exact h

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
attribute one creation revision to different keys. -/
theorem onePutLog_same_key (L : Log) (hlen : L.length < 2 ^ 63) (h : onePutLog L)
    (r₁ r₂ : Nat) (h₁ : r₁ < L.length) (h₂ : r₂ < L.length)
    (v₁ v₂ : EtcdKv) (hv₁ : v₁ ∈ stateAt L r₁) (hv₂ : v₂ ∈ stateAt L r₂)
    (hc : v₁.createRev = v₂.createRev) : v₁.key = v₂.key := by
  obtain ⟨cs, val₁, l₁, hcs, hp₁⟩ := creation_put L hlen r₁ h₁ v₁ hv₁
  obtain ⟨ds, val₂, l₂, hds, hp₂⟩ := creation_put L hlen r₂ h₂ v₂ hv₂
  rw [← hc, hcs] at hds
  cases hds
  obtain ⟨k, hk⟩ := h cs (List.mem_of_getElem? hcs)
  exact (hk _ val₁ l₁ hp₁).trans (hk _ val₂ l₂ hp₂).symm

section adapter
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- Install the history property on the initial KV state. -/
theorem fenceInv_alloc (γk : KVNames) (σ : KVState) (h : σ.changes = [[]]) :
    etcdKV (GF := GF) γk σ ⊢ |={⊤}=> ∃ γ : KMNames,
      ⌜γ.kv = γk ∧ γ.W = onePutLog⌝ ∗ kmInv γ ∗ monoListLbOwn γ.ch σ.changes :=
  kmInv_alloc γk σ onePutLog (by rw [h]; exact onePutLog_init)

/-- The atomic update for each permitted writer. This uses the per-operation
adapter because arbitrary transactions can put several keys at once. -/
theorem fence_write_au (γ : KMNames) (hW : γ.W = onePutLog) (l₀ : Log)
    (op : KVOp) (hop : fenceOp op) :
    kmInv (GF := GF) γ ∗ monoListLbOwn γ.ch l₀ ⊢ kvOpAu1 γ.kv op (kmWriteQ γ l₀ op) :=
  km_write_au γ l₀ op (by rw [hW]; exact onePutLog_step op hop)

/-- Resolve the creation revisions in two observations against the longer
observed log, then open the adapter invariant to read its history property. -/
theorem km_same_creation (γ : KMNames) (hW : γ.W = onePutLog)
    (pfx k₁ k₂ : GoString) (c r₁ r₂ : w64) (s₁ s₂ : List EtcdKv)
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
  have h : onePutLog L := by
    intro ds hd
    rcases List.mem_cons.mp (hp.subset hd) with rfl | hm
    · exact onePutKey_nil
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
  exact onePutLog_same_key L hlen h _ _ (Nat.lt_of_lt_of_le hr₁ hp₁.length_le)
    (Nat.lt_of_lt_of_le hr₂ hp₂.length_le) v₁ v₂ hm₁ hm₂ (hvc₁.trans hvc₂.symm)

/-- Distinct leases give distinct creation revisions even when both
transactions reuse keys. This conclusion uses the actual write history. -/
theorem km_acquisition_distinct (γ : KMNames) (hW : γ.W = onePutLog)
    (pfx k₁ k₂ : GoString) (id₁ id₂ c₁ c₂ : w64)
    (t₁ t₂ : Loc) (b₁ b₂ : Bool) (hid : id₁ ≠ id₂) :
    kmInv (GF := GF) γ ∗ acquisition (EM := etcdModelOfKV γ) pfx k₁ id₁ c₁ t₁ b₁ ∗
      acquisition (EM := etcdModelOfKV γ) pfx k₂ id₂ c₂ t₂ b₂ ⊢ |={⊤}=> ⌜c₁ ≠ c₂⌝ := by
  unfold acquisition acquisitionState
  rw [etcdModelOfKV_etcdState]
  iintro ⟨#Hinv, ⟨%hk₁, -, %r₁, %s₁, #Hs₁, %Hk₁, -⟩, ⟨%hk₂, -, %r₂, %s₂, #Hs₂, %Hk₂, -⟩⟩
  by_cases he : c₁ = c₂
  · subst c₂
    imod km_same_creation γ hW pfx k₁ k₂ c₁ r₁ r₂ s₁ s₂ Hk₁ Hk₂ $$ [$Hinv $Hs₁ $Hs₂] with %He
    exact absurd (sessionKey_injective pfx id₁ id₂ (hk₁.symm.trans (He.trans hk₂))) hid
  imodintro; ipureintro; exact he

/-- With the adapter's single-key write history, double guard success
is excluded without any freshness assumption on either acquisition. -/
theorem km_fenceTxn_exclusion (γ : KMNames) (hW : γ.W = onePutLog)
    (pfx k₁ k₂ : GoString) (id₁ id₂ c₁ c₂ R₁ R₂ lo : w64)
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
  imod km_acquisition_distinct γ hW pfx k₁ k₂ id₁ id₂ c₁ c₂ t₁ t₂ b₁ b₂ hid $$
    [$Hinv $A₁ $A₂] with %Hne
  imodintro
  iapply fenceTxn_exclusion (EM := etcdModelOfKV γ) pfx k₁ k₂ c₁ c₂ R₁ R₂ lo resp err Hne h₁ h₂
  iframe H₁ H₂ Hres

end adapter
end concurrency
end EtcdGrove
end Perennial
