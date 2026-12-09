/-
Lean-first (no Rocq counterpart).

# The cache's updates on R2: the release, the owner's `Revoke`, the acquisition (#90, P3)

`notes/lease-timing-scw-proof.md`, Phase 5 ("Session 7", "Session 8"). R2 (`NodeInv.lean`, `ltOwn`) keys the claimed
leases' map `γn.o` by lease id; the owner cache holds the element `L ↪[γn.o] some (k, v)` of its owned entry. The
updates the cache's operations fire on the nodes' invariant:

- `ltOwn_release`: the owner's release first sets its entry to `none` (a fupd on the invariant), and keeps the
  persistent `L ↪[γn.o]□ none`.
- `ltOwn_revoke_released`, `ltNode_revokeAu`: from that persistent element, the boxed update `revoke.law` takes
  (`□ kvAu1 Γ.kv (kvOpStep (.leaseRevoke L)) _`): the revocation keeps the tie (`ltTie_revoke`) and every other
  entry's ownership branch (`ownAt_revoke_other`); `L`'s own entry is `none`.
- `kvOpStep_acq`, `acq_commit`, `ltOwn_claim`, `ltNode_acqAu`: the acquisition's transaction (`get`'s Txn:
  `If(CreateRevision(k/own) = 0).Then(Put(k/own, v0, WithLease(L)), Get(k)).Else(Get(k))`) commits the leased put
  only if the guard holds and `L` is live (`PathsLeaseOk`); there `own/k` was absent (`ownCr`), the put creates it at
  the next revision (not `0`: `kvRoom`), and `ghost_map_insert` adds `L ↦ some (k, v)` with the caller's
  `grantedOnce Γ L` (`grantedOnce_excl` refutes `L` being claimed already). The slot update (a Get's, persistent)
  fires at the value of `k` (`acqOut`: `EvAcquired` (2) if the guard held, else `EvRead` (3)).
- `kvOpStep_oput`, `ownAt_oput_self`, `ownAt_oput_other`, `ltNode_ownPutAu`: the owner's guarded Put
  (`If(LeaseValue(k/own) = L).Then(Put(k, v)).Else(Get(k/own))`): when the guard holds, `k/own` carries `L`, so no
  other lease's ownership branch is of `k`; the owner passes its element in, and gets it back at the new value.
- `realTimeAuthK`, `ltNode_cachedRead`: the cached read, fired where the clock reads (`wp_clockNowAU`'s update, with the
  real time's authority): real time below the owner's promise `X` refutes the expiry branch, so the ownership branch
  gives the base's `k` = the cached value. Its caller needs the clock extension's authority at the KV names' clock
  `Γ.kv.clk` (not yet a fact of the view); the atomic read is `Spec/time/NowAtomic.lean`'s (`Clock.readAU`).

Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.NodeOps

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProofMode Clock
open go_etcd_io.etcd.server.v3.etcdserver etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc

/-! ## Pure part -/

section pure
variable [GooseExts]

/-- An acquisition's output: `EvAcquired` (2) if the guard held, else `EvRead` (3); the value read. -/
def acqOut (ok : Bool) (v : GoString) : Output := ⟨false, if ok then W64 2 else W64 3, v⟩

theorem acqOut_bytes (ok : Bool) (v : GoString) (h : v.length ≤ 256) :
    (outputBytes (acqOut ok v)).length < 2 ^ 63 := by
  cases ok <;> simp [outputBytes, acqOut, encBool, encU64_length, encStr] <;> omega

/-- An acquisition's step (a Get's) at the base's value. -/
theorem baseStep_acq (st : Base) (i : Input) (hk0 : i.Kind' = W64 0) (ok : Bool) (h : (st i.Key').length ≤ 256) :
    baseStep st i (acqOut ok (st i.Key')) st := by
  refine ⟨acqOut_bytes ok _ h, ?_⟩
  rw [if_pos hk0]
  exact ⟨rfl, Or.inr rfl⟩

/-- **The acquisition's transaction** commits the leased put of `k/own` if its guard holds and the lease is live (or
`0`); it changes nothing otherwise (its gets change nothing). -/
theorem kvOpStep_acq (σ : KVState) (t : TxnModel) (k v0 : GoString) (L : w64)
    (ht : ∃ o, t.thenOps = [.put (k ++ go!"/own") v0 L, .get o]) (he : ∃ o, t.elseOps = [.get o]) :
    kvOpStep (.txn t) σ =
      if txn.txnOk σ.kvs t = true ∧ (L = W64 0 ∨ L ∈ σ.leases.ids) then σ.commit [.put (k ++ go!"/own") v0 L]
      else σ := by
  obtain ⟨o1, ht⟩ := ht
  obtain ⟨o2, he⟩ := he
  simp only [kvOpStep]
  cases hok : txn.txnOk σ.kvs t
  · have hb : t.branch false = [.get o2] := by simp [TxnModel.branch, he]
    simp only [txn.srvRunTxn, hok, hb, txn.srvOps_cons, txn.srvOps_nil]
    simp [txn.srvOp, KVState.commit_nil]
  · have hb : t.branch true = [.put (k ++ go!"/own") v0 L, .get o1] := by simp [TxnModel.branch, ht]
    have hc : (txn.PathsIgnOk σ.kvs (t.branch true) ∧ txn.PathsLeaseOk σ.kvs σ.leases.ids (t.branch true)) ↔
        (L = W64 0 ∨ L ∈ σ.leases.ids) := by
      rw [hb]; simp [txn.PathsIgnOk, txn.PathIgnOk, txn.PathsLeaseOk, txn.PathLeaseOk]
    simp only [txn.srvRunTxn, hok, hb, txn.srvOps_cons, txn.srvOps_nil]
    by_cases hL : L = W64 0 ∨ L ∈ σ.leases.ids
    · rw [if_pos (hc.2 hL)]
      simp [txn.srvOp]
      intro h1 h2
      exfalso
      rcases hL with h' | h'
      · exact h1 h'
      · exact h2 h'
    · rw [if_neg (fun h => hL (hc.1 h))]
      simp
      intro h
      exfalso
      rcases h with h' | h'
      · exact hL (Or.inl h')
      · exact hL (Or.inr h')

/-- **The acquisition's commit** (its guard held: `k/own` absent or uncreated, so absent by `ownCr`): the tie is
kept, every ownership branch is kept, and, `L` live, the new entry's ownership branch holds. -/
theorem acq_commit {σ : KVState} {st : Base} (h : ltTie σ st) (k v0 : GoString) (L : w64)
    (hroom : kvRoom σ) (hg : ∀ kv, kvAt σ (k ++ go!"/own") = some kv → kv.createRev = W64 0) :
    ltTie (σ.commit [.put (k ++ go!"/own") v0 L]) st ∧
    (∀ L' k' v', ownAt σ st L' k' v' → ownAt (σ.commit [.put (k ++ go!"/own") v0 L]) st L' k' v') ∧
    (L ∈ σ.leases.ids → ownAt (σ.commit [.put (k ++ go!"/own") v0 L]) st L k (st k)) := by
  have hnone : kvAt σ (k ++ go!"/own") = none := by
    cases hk : kvAt σ (k ++ go!"/own") with
    | none => rfl
    | some kv => exact absurd (hg kv hk) (h.2.2 k kv hk)
  have hcr : (W64 ((σ.rev + 1 : Nat) : Int)) ≠ W64 0 := by
    unfold kvRoom at hroom
    intro he
    have h2 := congrArg BitVec.toNat he
    simp at h2
    omega
  have hother : ∀ k', k' ≠ k ++ go!"/own" →
      kvAt (σ.commit [.put (k ++ go!"/own") v0 L]) k' = kvAt σ k' := by
    intro k' hne
    unfold kvAt
    rw [findKey_commit]
    simp only [mvcc.applyChanges, List.foldl_cons, List.foldl_nil, mvcc.applyChange]
    exact mvcc.findKey_putKv_other σ.kvs_sorted _ k' _ v0 L (Ne.symm hne)
  have hself : kvAt (σ.commit [.put (k ++ go!"/own") v0 L]) (k ++ go!"/own") =
      some { key := k ++ go!"/own", createRev := W64 ((σ.rev + 1 : Nat) : Int),
             modRev := W64 ((σ.rev + 1 : Nat) : Int), version := W64 1, value := v0, lease := L } := by
    have hn := hnone
    unfold kvAt at hn ⊢
    rw [findKey_commit]
    simp only [mvcc.applyChanges, List.foldl_cons, List.foldl_nil, mvcc.applyChange]
    rw [mvcc.findKey_putKv_self_eq σ.kvs_sorted, hn]
  refine ⟨⟨by rw [KVState.commit_leases]; exact h.1, fun k' hk' => ?_, fun k' kv hkv => ?_⟩, ?_, ?_⟩
  · rw [hother k' (fun e => own_notMem_ltRegKeys k (e ▸ hk'))]
    exact h.2.1 k' hk'
  · by_cases he : k' ++ go!"/own" = k ++ go!"/own"
    · rw [he, hself] at hkv
      cases hkv
      exact hcr
    · rw [hother _ he] at hkv
      exact h.2.2 k' kv hkv
  · intro L' k' v' hown
    obtain ⟨hl', ⟨kv, hkv, hkl, hc⟩, hs⟩ := hown
    refine ⟨by rw [KVState.commit_leases]; exact hl', ⟨kv, ?_, hkl, hc⟩, hs⟩
    have hne : k' ++ go!"/own" ≠ k ++ go!"/own" := by
      intro e
      rw [e, hnone] at hkv
      cases hkv
    rw [hother _ hne]
    exact hkv
  · intro hL
    exact ⟨by rw [KVState.commit_leases]; exact hL, ⟨_, hself, rfl, hcr⟩, rfl⟩

/-- **The owner's guarded Put** (`If(LeaseValue(k/own) = L).Then(Put(k, v)).Else(Get(k/own))`) commits the put if its
guard holds, and changes nothing otherwise. -/
theorem kvOpStep_oput (σ : KVState) (t : TxnModel) (k v : GoString)
    (ht : t.thenOps = [.put k v (W64 0)]) (he : ∃ o, t.elseOps = [.get o]) :
    kvOpStep (.txn t) σ = if txn.txnOk σ.kvs t then σ.commit [.put k v (W64 0)] else σ := by
  obtain ⟨o, he⟩ := he
  simp only [kvOpStep]
  cases hok : txn.txnOk σ.kvs t
  · have hb : t.branch false = [.get o] := by simp [TxnModel.branch, he]
    simp only [txn.srvRunTxn, hok, hb, txn.srvOps_cons, txn.srvOps_nil]
    simp [txn.srvOp, KVState.commit_nil]
  · have hb : t.branch true = [.put k v (W64 0)] := by simp [TxnModel.branch, ht]
    have hc : txn.PathsIgnOk σ.kvs (t.branch true) ∧ txn.PathsLeaseOk σ.kvs σ.leases.ids (t.branch true) := by
      rw [hb]; simp [txn.PathsIgnOk, txn.PathIgnOk, txn.PathsLeaseOk, txn.PathLeaseOk]
    rw [if_pos hc]
    simp only [txn.srvRunTxn, hok, hb, txn.srvOps_cons, txn.srvOps_nil]
    simp [txn.srvOp]

/-- **The owner's entry across its Put** (guard held): `k/own` stays, the base's `k` is the new value. -/
theorem ownAt_oput_self {σ : KVState} {st : Base} {L : w64} {k vo v : GoString} (hk : k ∈ ltRegKeys)
    (h : ownAt σ st L k vo) : ownAt (σ.commit [.put k v (W64 0)]) (setB st k v) L k v := by
  obtain ⟨hl, ⟨kv, hkv, hkl, hc⟩, -⟩ := h
  refine ⟨by rw [KVState.commit_leases]; exact hl, ⟨kv, ?_, hkl, hc⟩, by rw [setB_at]⟩
  have hne : k ≠ k ++ go!"/own" := fun e => own_notMem_ltRegKeys k (e ▸ hk)
  unfold kvAt at hkv ⊢
  rw [findKey_commit]
  simp only [mvcc.applyChanges, List.foldl_cons, List.foldl_nil, mvcc.applyChange]
  rw [mvcc.findKey_putKv_other σ.kvs_sorted _ (k ++ go!"/own") k v _ hne]
  exact hkv

/-- **Another lease's entry across the owner's Put** (guard held: `k/own` absent or carrying `L`, so no other lease's
ownership branch is of `k`; absent: `LeaseValue(k/own) = 0` holds of a missing key). -/
theorem ownAt_oput_other {σ : KVState} {st : Base} {L L' : w64} {k v k' v' : GoString} (hk : k ∈ ltRegKeys)
    (hg : kvAt σ (k ++ go!"/own") = none ∨ ∃ kv, kvAt σ (k ++ go!"/own") = some kv ∧ kv.lease = L) (hL : L' ≠ L)
    (h : ownAt σ st L' k' v') :
    ownAt (σ.commit [.put k v (W64 0)]) (setB st k v) L' k' v' := by
  obtain ⟨hl, ⟨kv, hkv, hkl, hc⟩, hs⟩ := h
  have hkk : k' ≠ k := by
    intro e
    rw [e] at hkv
    rcases hg with hg | ⟨kv2, hkv2, hl2⟩
    · rw [hkv] at hg
      cases hg
    rw [hkv] at hkv2
    cases hkv2
    exact hL (hkl.symm.trans hl2)
  refine ⟨by rw [KVState.commit_leases]; exact hl, ⟨kv, ?_, hkl, hc⟩, by rw [setB_ne _ _ hkk]; exact hs⟩
  have hne : k ≠ k' ++ go!"/own" := fun e => own_notMem_ltRegKeys k' (e ▸ hk)
  unfold kvAt at hkv ⊢
  rw [findKey_commit]
  simp only [mvcc.applyChanges, List.foldl_cons, List.foldl_nil, mvcc.applyChange]
  rw [mvcc.findKey_putKv_other σ.kvs_sorted _ (k' ++ go!"/own") k v _ hne]
  exact hkv

/-- A cached read's output: `EvCached` (1) and the cached value. -/
def cachedOut (v : GoString) : Output := ⟨false, W64 1, v⟩

/-- A cached read's step (a Get's) at the base's value. -/
theorem baseStep_cached (st : Base) (i : Input) (hk0 : i.Kind' = W64 0) (h : (st i.Key').length ≤ 256) :
    baseStep st i (cachedOut (st i.Key')) st := by
  refine ⟨?_, ?_⟩
  · simp [outputBytes, cachedOut, encBool, encU64_length, encStr]
    omega
  · rw [if_pos hk0]
    exact ⟨rfl, Or.inr rfl⟩

end pure

/-! ## The updates -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The owner's release** sets its entry to `none`, keeping the persistent element. -/
theorem ltOwn_release (γ : LtNames) (γn : LtNodeNames) (Γ : DistView) (L : w64) (kv : GoString × GoString)
    (E : CoPset) (hE : (↑ltNodeN : CoPset) ⊆ E) :
    inv ltNodeN (ltNodeBody (GF := GF) γ γn Γ) ⊢ L ↪[γn.o] (some kv : Option (GoString × GoString)) ={E}=∗
      L ↪[γn.o]□ (none : Option (GoString × GoString)) := by
  have := hE
  iintro #Hinv Hel
  iinv Hinv with >Hi Hclose
  iunfold ltNodeBody at Hi
  icases Hi with ⟨%σ, %st, Hσ, Hb, %Ht, Ho⟩
  iunfold ltOwn at Ho
  icases Ho with ⟨%M, Ha, Hm⟩
  ihave %hM := ghost_map_lookup $$ Ha Hel
  imod ghost_map_update (none : Option (GoString × GoString)) $$ Ha Hel with ⟨Ha, Hel⟩
  imod ghostMapElem_persist L γn.o _ _ $$ Hel with #Hel
  icases (BigSepM.bigSepM_insert_acc hM) $$ Hm with ⟨Hent, Hback⟩
  iunfold ltOwnEnt at Hent
  icases Hent with ⟨Hg, -⟩
  imod Hclose $$ [Hσ Hb Ha Hg Hback] with -
  · inext
    unfold ltNodeBody
    iexists σ, st
    iframe Hσ Hb
    isplitr
    · ipureintro; exact Ht
    · unfold ltOwn
      iexists M.insert L none
      iframe Ha
      iapply Hback
      unfold ltOwnEnt
      iframe Hg
  imodintro
  iexact Hel

/-- **R2 across the revocation of a released lease**: its entry is `none`, the others keep their branch. -/
theorem ltOwn_revoke_released (γn : LtNodeNames) (Γ : DistView) (σ : KVState) (st : Base) (L : w64) :
    L ↪[γn.o]□ (none : Option (GoString × GoString)) ⊢
      ltOwn (GF := GF) γn Γ σ st -∗ ltOwn γn Γ (kvOpStep (.leaseRevoke L) σ) st := by
  unfold ltOwn
  iintro #Hel ⟨%M, Ha, Hm⟩
  ihave %hM := ghost_map_lookup $$ Ha Hel
  iexists M
  iframe Ha
  iapply (BigSepM.bigSepM_impl) $$ Hm
  imodintro
  iintro %L' %o %hL' Hent
  unfold ltOwnEnt
  icases Hent with ⟨Hg, Ho⟩
  iframe Hg
  cases o with
  | none => itrivial
  | some kv =>
    by_cases hL : L' = L
    · exfalso
      rw [hL] at hL'
      have h2 : M.lookup L = some (some kv) := hL'
      rw [hM] at h2
      cases h2
    · icases Ho with (%Ho | Ho)
      · ileft; ipureintro; exact ownAt_revoke_other L hL Ho
      · iright; iexact Ho

/-- **The owner's `Revoke` update** (`revoke.law`'s, boxed), from its released entry. -/
theorem ltNode_revokeAu (γ : LtNames) (γn : LtNodeNames) (Γ : DistView) (L : w64) :
    inv ltNodeN (ltNodeBody (GF := GF) γ γn Γ) ⊢ L ↪[γn.o]□ (none : Option (GoString × GoString)) -∗
      □ kvAu1 Γ.kv (kvOpStep (.leaseRevoke L)) (fun _ => iprop(True)) := by
  have Hm := ltNodeN_kvMask
  iintro #Hinv #Hel
  imodintro
  unfold kvAu1
  iauintro
  unfold atomic_acc
  iinv Hinv with >Hi Hclose
  iunfold ltNodeBody at Hi
  icases Hi with ⟨%σ, %st, Hσ, Hb, %Ht, Ho⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑ltNodeN from
    Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hclose2 with -
    imod Hclose $$ [Hσ Hb Ho] with -
    · inext
      unfold ltNodeBody
      iexists σ, st
      iframe Hσ Hb Ho
      ipureintro; exact Ht
    imodintro
    itrivial
  · iintro ⟨Hσ, -⟩
    imod Hclose2 with -
    imod Hclose $$ [Hσ Hb Ho] with -
    · inext
      unfold ltNodeBody
      iexists kvOpStep (.leaseRevoke L) σ, st
      iframe Hσ Hb
      isplitr [Ho]
      · ipureintro; exact ltTie_revoke Ht L
      · iapply ltOwn_revoke_released γn Γ σ st L $$ Hel Ho
    imodintro
    itrivial

/-- **A claim of `L`**: across a step that keeps every ownership branch, the map gains `L ↦ some (k, v)` (its
ownership branch given), with the caller's `grantedOnce Γ L` (which refutes `L` claimed already). -/
theorem ltOwn_claim (γn : LtNodeNames) (Γ : DistView) (σ σ' : KVState) (st : Base) (L : w64) (k v : GoString)
    (E : CoPset) (hn : ownAt σ' st L k v) (h : ∀ L' k' v', ownAt σ st L' k' v' → ownAt σ' st L' k' v') :
    ltOwn (GF := GF) γn Γ σ st ∗ grantedOnce Γ L ⊢
      |={E}=> ltOwn γn Γ σ' st ∗ L ↪[γn.o] (some (k, v) : Option (GoString × GoString)) := by
  iintro ⟨Ho, Hg⟩
  ihave Ho := ltOwn_mono γn Γ σ σ' st st h $$ Ho
  unfold ltOwn
  icases Ho with ⟨%M, Ha, Hm⟩
  cases hML : M.lookup L with
  | some o =>
    icases (BigSepM.bigSepM_lookup_acc hML).1 $$ Hm with ⟨Hent, -⟩
    unfold ltOwnEnt
    icases Hent with ⟨Hg2, -⟩
    iexfalso
    iapply grantedOnce_excl Γ L
    isplitl [Hg]
    · iexact Hg
    · iexact Hg2
  | none =>
    imod ghost_map_insert L (some (k, v) : Option (GoString × GoString)) hML $$ Ha with ⟨Ha, Hel⟩
    imodintro
    iframe Hel
    iexists M.insert L (some (k, v))
    iframe Ha
    iapply (BigSepM.bigSepM_insert hML).2
    iframe Hm
    unfold ltOwnEnt
    iframe Hg
    ileft
    ipureintro
    exact hn

/-- **The acquisition's update** (see the file header): fired once (the Txn's write arm), its result at `σ` the slot
update's (a Get's) at the value of `k`, and, if the leased put committed (the guard held and `L` was live), the element
`L ↦ some (k, v)`. -/
theorem ltNode_acqAu (γ : LtNames) (γn : LtNodeNames) (Γ : DistView) (i : Input) (hk0 : i.Kind' = W64 0)
    (hin : ltInOk i) (L : w64) (hL0 : L ≠ W64 0) (v0 : GoString) (t : TxnModel)
    (ht : ∃ o, t.thenOps = [.put (i.Key' ++ go!"/own") v0 L, .get o]) (he : ∃ o, t.elseOps = [.get o])
    (hg : ∀ σ : KVState, txn.txnOk σ.kvs t = true →
      ∀ kv, kvAt σ (i.Key' ++ go!"/own") = some kv → kv.createRev = W64 0)
    (Φ : Output → IProp GF) :
    inv ltNodeN (ltNodeBody (GF := GF) γ γn Γ) ⊢ □ ltLin γ ltEop i Φ -∗ grantedOnce Γ L -∗
      AU <{ ∃∃ (σ : KVState), etcdKV Γ.kv σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV Γ.kv (kvOpStep (.txn t) σ) ∗ ⌜kvRoom σ⌝,
           COMM Φ (acqOut (txn.txnOk σ.kvs t) (kvVal σ i.Key')) ∗
             (⌜txn.txnOk σ.kvs t = true ∧ L ∈ σ.leases.ids⌝ -∗
               L ↪[γn.o] (some (i.Key', kvVal σ i.Key') : Option (GoString × GoString))) }> := by
  have Hm := ltNodeN_kvMask
  unfold ltLin
  rw [ltEop_mask]
  iintro #Hinv #HL Hg
  iauintro
  unfold atomic_acc
  iinv Hinv with >Hi Hclose
  iunfold ltNodeBody at Hi
  icases Hi with ⟨%σ, %st, Hσ, Hb, %Ht, Ho⟩
  ihave HL' := aupd_aacc $$ HL
  unfold atomic_acc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at HL'
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  imod HL' with ⟨%st0, Hb0, HL'⟩
  ihave %Hst := ltBase_agree γ st st0 $$ [Hb Hb0]
  · iframe Hb Hb0
  subst Hst
  imodintro
  iexists σ
  iframe Hσ
  isplit
  · -- abort: the slot update aborts, the invariant is closed as it was
    iintro Hσ
    icases HL' with ⟨HL', -⟩
    imod HL' $$ Hb0 with -
    imod Hclose $$ [Hσ Hb Ho] with -
    · inext
      unfold ltNodeBody
      iexists σ, st0
      iframe Hσ Hb Ho
      ipureintro; exact Ht
    imodintro
    iframe Hg
  · -- commit: the slot update fires at `k`'s value; the claim if the leased put committed
    iintro ⟨Hσ, %hroom⟩
    icases HL' with ⟨-, HL'⟩
    have hreg := Ht.2.1 i.Key' hin.1
    have hv : st0 i.Key' = kvVal σ i.Key' := hreg.1
    by_cases hc : txn.txnOk σ.kvs t = true ∧ L ∈ σ.leases.ids
    · have hstep : kvOpStep (.txn t) σ = σ.commit [.put (i.Key' ++ go!"/own") v0 L] := by
        rw [kvOpStep_acq σ t _ v0 L ht he, if_pos ⟨hc.1, Or.inr hc.2⟩]
      obtain ⟨htie, hmono, hnew⟩ := acq_commit Ht i.Key' v0 L hroom (hg σ hc.1)
      rw [hstep]
      imod ltOwn_claim γn Γ σ _ st0 L i.Key' (kvVal σ i.Key') ∅ (hv ▸ hnew hc.2) hmono $$ [Ho Hg] with ⟨Ho, Hel⟩
      · iframe Ho Hg
      imod HL' $$ %(acqOut (txn.txnOk σ.kvs t) (kvVal σ i.Key')) %st0 [Hb0] with HΦ
      · iframe Hb0
        ipureintro
        rw [← hv]
        exact baseStep_acq st0 i hk0 _ hreg.2.2
      imod Hclose $$ [Hσ Hb Ho] with -
      · inext
        unfold ltNodeBody
        iexists σ.commit [.put (i.Key' ++ go!"/own") v0 L], st0
        iframe Hσ Hb Ho
        ipureintro; exact htie
      imodintro
      iframe HΦ
      iintro %-
      iexact Hel
    · have hstep : kvOpStep (.txn t) σ = σ := by
        rw [kvOpStep_acq σ t _ v0 L ht he, if_neg]
        rintro ⟨h1, h2 | h2⟩
        · exact hL0 h2
        · exact hc ⟨h1, h2⟩
      rw [hstep]
      imod HL' $$ %(acqOut (txn.txnOk σ.kvs t) (kvVal σ i.Key')) %st0 [Hb0] with HΦ
      · iframe Hb0
        ipureintro
        rw [← hv]
        exact baseStep_acq st0 i hk0 _ hreg.2.2
      imod Hclose $$ [Hσ Hb Ho] with -
      · inext
        unfold ltNodeBody
        iexists σ, st0
        iframe Hσ Hb Ho
        ipureintro; exact Ht
      imodintro
      iframe HΦ
      iintro %hc'
      exact absurd hc' hc

/-- **The owner's Put update** (see the file header): fired once (the Txn's write arm), the slot update (a Put's)
fires at the guard's output, and the owner's element follows: the new value if the guard held, else the old. It also
tells, at the state `σ` it fired at, if the guard failed, that `k/own` carries `L` or else that `L` expired (`expiryEvK`, R2's entry of `L`
out of its ownership branch): what refutes the refused Put's panic (`ownLost` before the deadline). -/
theorem ltNode_ownPutAu (γ : LtNames) (γn : LtNodeNames) (Γ : DistView) (i : Input) (hk1 : i.Kind' = W64 1)
    (hin : ltInOk i) (L : w64) (vo : GoString) (t : TxnModel) (ht : t.thenOps = [.put i.Key' i.Val' (W64 0)])
    (he : ∃ o, t.elseOps = [.get o])
    (hg : ∀ σ : KVState, txn.txnOk σ.kvs t = true → kvAt σ (i.Key' ++ go!"/own") = none ∨
      ∃ kv, kvAt σ (i.Key' ++ go!"/own") = some kv ∧ kv.lease = L)
    (Φ : Output → IProp GF) :
    inv ltNodeN (ltNodeBody (GF := GF) γ γn Γ) ⊢ ltLin γ ltEop i Φ -∗
      L ↪[γn.o] (some (i.Key', vo) : Option (GoString × GoString)) -∗
      AU <{ ∃∃ (σ : KVState), etcdKV Γ.kv σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV Γ.kv (kvOpStep (.txn t) σ) ∗ ⌜kvRoom σ⌝,
           COMM Φ (putOut (txn.txnOk σ.kvs t)) ∗
             L ↪[γn.o] (some (i.Key', cond (txn.txnOk σ.kvs t) i.Val' vo) : Option (GoString × GoString)) ∗
             (⌜txn.txnOk σ.kvs t = false⌝ -∗
               ⌜∃ kv, kvAt σ (i.Key' ++ go!"/own") = some kv ∧ kv.lease = L⌝ ∨ expiryEvK Γ.kv L) }> := by
  have Hm := ltNodeN_kvMask
  unfold ltLin
  rw [ltEop_mask]
  iintro #Hinv HL Hel
  iauintro
  unfold atomic_acc
  iinv Hinv with >Hi Hclose
  iunfold ltNodeBody at Hi
  icases Hi with ⟨%σ, %st, Hσ, Hb, %Ht, Ho⟩
  ihave HL := aupd_aacc $$ HL
  unfold atomic_acc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at HL
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  imod HL with ⟨%st0, Hb0, HL⟩
  ihave %Hst := ltBase_agree γ st st0 $$ [Hb Hb0]
  · iframe Hb Hb0
  subst Hst
  imodintro
  iexists σ
  iframe Hσ
  isplit
  · -- abort: the slot update aborts, the invariant is closed as it was
    iintro Hσ
    icases HL with ⟨HL, -⟩
    imod HL $$ Hb0 with HL
    imod Hclose $$ [Hσ Hb Ho] with -
    · inext
      unfold ltNodeBody
      iexists σ, st0
      iframe Hσ Hb Ho
      ipureintro; exact Ht
    imodintro
    iframe HL Hel
  · -- commit
    iintro ⟨Hσ, %-⟩
    icases HL with ⟨-, HL⟩
    iunfold ltOwn at Ho
    icases Ho with ⟨%M, Ha, Hm⟩
    ihave %hM := ghost_map_lookup $$ Ha Hel
    cases hok : txn.txnOk σ.kvs t
    · have hstep : kvOpStep (.txn t) σ = σ := by simp [kvOpStep_oput σ t _ _ ht he, hok]
      rw [hstep]
      imod HL $$ %(putOut false) %st0 [Hb0] with HΦ
      · iframe Hb0
        ipureintro
        simpa using baseStep_put st0 i hk1 false
      icases (BigSepM.bigSepM_lookup_acc hM).1 $$ Hm with ⟨Hent, Hback⟩
      iunfold ltOwnEnt at Hent
      icases Hent with ⟨Hg, #Hor⟩
      ihave #Hev : iprop(⌜∃ kv, kvAt σ (i.Key' ++ go!"/own") = some kv ∧ kv.lease = L⌝ ∨ expiryEvK Γ.kv L) $$ [Hor]
      · icases Hor with (%Ho | #He)
        · ileft
          ipureintro
          obtain ⟨-, ⟨kv, h1, h2, -⟩, -⟩ := Ho
          exact ⟨kv, h1, h2⟩
        · iright
          iexact He
      imod Hclose $$ [Hσ Hb Ha Hback Hg] with -
      · inext
        unfold ltNodeBody
        iexists σ, st0
        iframe Hσ Hb
        isplitr
        · ipureintro; exact Ht
        · unfold ltOwn
          iexists M
          iframe Ha
          iapply Hback
          unfold ltOwnEnt
          iframe Hg
          iexact Hor
      imodintro
      iframe HΦ
      isplitl [Hel]
      · rw [cond_false]
        iexact Hel
      · iintro -
        iexact Hev
    · have hstep : kvOpStep (.txn t) σ = σ.commit [.put i.Key' i.Val' (W64 0)] := by
        simp [kvOpStep_oput σ t _ _ ht he, hok]
      have hgd := hg σ hok
      rw [hstep]
      imod ltBase_put (GF := GF) ∅ γ st0 i.Key' i.Val' $$ [Hb Hb0] with ⟨Hb, Hb0⟩
      · iframe Hb Hb0
      imod HL $$ %(putOut true) %(setB st0 i.Key' i.Val') [Hb0] with HΦ
      · iframe Hb0
        ipureintro
        simpa using baseStep_put st0 i hk1 true
      imod ghost_map_update (some (i.Key', i.Val') : Option (GoString × GoString)) $$ Ha Hel with ⟨Ha, Hel⟩
      icases (BigSepM.bigSepM_delete hM).1 $$ Hm with ⟨Hent, Hrest⟩
      imod Hclose $$ [Hσ Hb Ha Hent Hrest] with -
      · inext
        unfold ltNodeBody
        iexists σ.commit [.put i.Key' i.Val' (W64 0)], setB st0 i.Key' i.Val'
        iframe Hσ Hb
        isplitr
        · ipureintro; exact ltTie_commit_put Ht i.Key' i.Val' hin.2 hin.1
        · unfold ltOwn
          iexists M.insert L (some (i.Key', i.Val'))
          iframe Ha
          iapply BigSepM.bigSepM_insert_delete.2
          isplitl [Hent]
          · unfold ltOwnEnt
            icases Hent with ⟨Hg, Ho⟩
            iframe Hg
            icases Ho with (%Ho | Ho)
            · ileft; ipureintro; exact ownAt_oput_self hin.1 Ho
            · iright; iexact Ho
          · iapply (BigSepM.bigSepM_impl) $$ Hrest
            imodintro
            iintro %L' %o %hL' Hent
            unfold ltOwnEnt
            icases Hent with ⟨Hg, Ho⟩
            iframe Hg
            have hne : L' ≠ L := by
              intro e
              rw [e] at hL'
              exact ((GMap.lookup_delete_Some _ _ _ _).1 hL').1 rfl
            cases o with
            | none => itrivial
            | some kv =>
              icases Ho with (%Ho | Ho)
              · ileft; ipureintro; exact ownAt_oput_other hin.1 hgd hne Ho
              · iright; iexact Ho
      imodintro
      iframe HΦ
      isplitl [Hel]
      · rw [cond_true]
        iexact Hel
      · iintro %hf
        exact absurd hf (by simp)

/-- **The real time is `τ`, at the KV names' clock** (`γk.clk`): the clock's authority at the name `expiryEvK`'s
bounds (`realTimeLbK`) are at. The clock extension lends its authority (`ownRealTime`, at its own `timeName`) to a
reading's update (`wp_clockNowAU`); a caller that knows the two names equal (not yet a fact of the view: the KV names'
clock authority is §10's, `InvRequest.lean`) gets this. -/
def realTimeAuthK (γk : KVNames) (τ : Nat) : IProp GF := realTimeAuth ⟨inferInstance, γk.clk⟩ τ

/-- A real-time bound at the KV names' clock is below its authority. -/
theorem realTimeAuthK_lb (γk : KVNames) (τ : Nat) (X : Rat) :
    realTimeAuthK (GF := GF) γk τ ∗ realTimeLbK γk X ⊢ ⌜X ≤ (τ : Rat)⌝ := by
  unfold realTimeAuthK realTimeAuth realTimeLbK realTimeLbG
  iintro ⟨Ha, ⟨%n, Hl, %hn⟩⟩
  ihave %Hp := monoNatLbOwn_valid _ _ _ _ $$ Ha Hl
  ipureintro
  have h2 : n ≤ τ := Hp.2
  exact Rat.le_trans hn (by exact_mod_cast h2)

/-- **The cached read** (see the file header): at a moment the real time `τ` is below the owner's promise `X` (the
clock's reading before the cache's deadline, `deadlineOk`), the owner's entry cannot be in its expiry branch (the
expiry evidence would put real time at `X`), so its ownership branch holds: the base's `k` is the cached `v`, and the
slot update (a Get's) fires at `v`. -/
theorem ltNode_cachedRead (γ : LtNames) (γn : LtNodeNames) (Γ : DistView) (i : Input) (hk0 : i.Kind' = W64 0)
    (hin : ltInOk i) (L : w64) (v : GoString) (X : Rat) (τ : Nat) (hτ : (τ : Rat) < X) (Φ : Output → IProp GF) :
    inv ltNodeN (ltNodeBody (GF := GF) γ γn Γ) ⊢ □ ltLin γ ltEop i Φ -∗
      L ↪[γn.o] (some (i.Key', v) : Option (GoString × GoString)) -∗ validUntilK Γ.kv L X -∗
      realTimeAuthK Γ.kv τ ={⊤}=∗
      realTimeAuthK Γ.kv τ ∗ L ↪[γn.o] (some (i.Key', v) : Option (GoString × GoString)) ∗ Φ (cachedOut v) := by
  have hsub : (⊤ \ ltEop : CoPset) ⊆ ⊤ \ ↑ltNodeN := by
    intro p hp
    simp only [ltEop, CoPset.in_diff, CoPset.in_union, not_or] at hp ⊢
    exact ⟨hp.1, hp.2.2⟩
  unfold ltLin
  iintro #Hinv #HL Hel #Hv Ht
  iinv Hinv with >Hi Hclose
  iunfold ltNodeBody at Hi
  icases Hi with ⟨%σ, %st, Hσ, Hb, %Htie, Ho⟩
  iunfold ltOwn at Ho
  icases Ho with ⟨%M, Ha, Hm⟩
  ihave %hM := ghost_map_lookup $$ Ha Hel
  icases (BigSepM.bigSepM_lookup_acc hM).1 $$ Hm with ⟨Hent, Hback⟩
  iunfold ltOwnEnt at Hent
  icases Hent with ⟨Hg, Hor⟩
  icases Hor with (%Hown | He)
  · imod (fupd_mask_subseteq hsub) with Hcl
    ihave HL' := aupd_aacc $$ HL
    unfold atomic_acc
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at HL'
    imod HL' with ⟨%st0, Hb0, HL'⟩
    ihave %Hst := ltBase_agree γ st st0 $$ [Hb Hb0]
    · iframe Hb Hb0
    subst Hst
    icases HL' with ⟨-, HL'⟩
    have hst : st0 i.Key' = v := Hown.2.2
    imod HL' $$ %(cachedOut v) %st0 [Hb0] with HΦ
    · iframe Hb0
      ipureintro
      rw [← hst]
      exact baseStep_cached st0 i hk0 (Htie.2.1 i.Key' hin.1).2.2
    imod Hcl with -
    imod Hclose $$ [Hσ Hb Ha Hback Hg] with -
    · inext
      unfold ltNodeBody
      iexists σ, st0
      iframe Hσ Hb
      isplitr
      · ipureintro; exact Htie
      · unfold ltOwn
        iexists M
        iframe Ha
        iapply Hback
        unfold ltOwnEnt
        iframe Hg
        ileft
        ipureintro
        exact Hown
    imodintro
    iframe Ht Hel HΦ
  · iunfold expiryEvK at He
    ihave Hrt := He $$ %X Hv
    ihave %hX := realTimeAuthK_lb Γ.kv τ X $$ [Ht Hrt]
    · iframe Ht Hrt
    exfalso
    exact (Rat.not_le.2 hτ) hX

end defs

end leasetiming
end EtcdGrove
end Perennial
