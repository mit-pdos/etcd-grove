/- Lean-first (no Rocq counterpart).

# The cache workload's store over the extended model (kvscw-cache, #84, 2026-12-06)

The cache workload's writers' Puts go to the client machines (`kvremote.Node.specT`, B1) at the store
`kvR cacheG (kvSysT γk (cacheT γc)) kvEop` (`cacheR`), where:

- `cacheG x`: the writers' inputs, a Put with no flags (`Input{Kind: KPut, Key, Val}`: `cachePutM`).
- `cacheT γc σ`: the extension of the KV state the cache keeps (B1's `T`): the authority of the change
  list `γc` at `σ.changes` (the cache's model of etcd, `client.etcdModelOfKV`, reads it through
  `monoListLbOwn γc`), every revision empty or one put with no lease (`ChangesPut`), `σ` never
  compacted, its base the boot's (`BootForm`), and its revision below `2 ^ 63` (so that the store's
  `w64` revision, `gstOf`'s, tells it).
- `cacheT_law`: B1's law, `cacheT γc σ ∗ ⌜kvRoom σ⌝ ==∗ cacheT γc (srvStep x σ)` for a writer's input `x`:
  the server's step of a Put with no options appends its one change (`kvOpStep_putKeyOp_changes`) and keeps
  the compaction and the base (and the revision's bound, from `kvRoom`).
- `cacheInOk w id i`: `cacheGen w`'s inputs (lintest's `inOk`), as an `IProp` (an `Input` holds slices).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NodeUpd
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CacheGenIn
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.WritesKM
public import Perennial.Ghost.MonoList

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
open EtcdGrove.etcd_txnlin go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section pure
variable [GooseExts]

/-- **The writers' inputs** (see the file header). -/
def cacheG (x : InM) : Prop := x.kind = W64 1 ∧ x.ign = W64 0

theorem cacheG_put {k v : GoString} : cacheG (cachePutM k v) := ⟨rfl, rfl⟩

/-- The boot state's store (no key). -/
def cacheBootBase : KVStore := storeOf (mvcc.stateAt [[], []] 0)

/-- **The store's pinned fields**: nothing compacted, the boot's base. -/
def BootForm (σ : KVState) : Prop := σ.compacted = 0 ∧ σ.base = cacheBootBase

theorem BootForm.rev {σ : KVState} (h : BootForm σ) : σ.rev = σ.changes.length := by
  simp only [KVState.rev, h.1, Nat.zero_add]

/-- **Every revision empty, or one put with no lease.** -/
def ChangesPut (σ : KVState) : Prop :=
  ∀ i (h : i < σ.changes.length), σ.changes[i] = [] ∨ ∃ k v, σ.changes[i] = [mvcc.Change.put k v (W64 0)]

/-- A writer's server step is the put of its key and value with no options. -/
theorem srvStep_cache (x : InM) (hx : cacheG x) (σ : KVState) :
    srvStep x σ = kvOpStep (.put (client.putKeyOp x.key x.val)) σ := by
  rw [srvStep_put x hx.1, hx.2]
  rfl

/-- The put of `k ↦ v` with no options keeps the compaction and the base. -/
theorem kvOpStep_putKeyOp_pins (k v : GoString) (σ : KVState) :
    (kvOpStep (.put (client.putKeyOp k v)) σ).compacted = σ.compacted ∧
      (kvOpStep (.put (client.putKeyOp k v)) σ).base = σ.base := by
  have hnp : txn.needsPrev (txn.putOpOf k v (W64 0) false false false) = false := by
    simp [txn.needsPrev, txn.putOpOf]
  have hlm : ¬ σ.leaseMissing (txn.putOpOf k v (W64 0) false false false).leaseID := by
    simp [txn.putOpOf, KVState.leaseMissing]
  simp only [client.putKeyOp, kvOpStep, hlm, hnp, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    KVState.commit, List.cons_ne_nil]
  simp

/-- **A writer's step keeps the pinned fields and the puts' shape**, appending its one change. -/
theorem cache_step (x : InM) (hx : cacheG x) (σ : KVState) (hb : BootForm σ) (hc : ChangesPut σ) :
    (srvStep x σ).changes = σ.changes ++ [[mvcc.Change.put x.key x.val (W64 0)]] ∧
      BootForm (srvStep x σ) ∧ ChangesPut (srvStep x σ) := by
  rw [srvStep_cache x hx]
  have hch := etcdstart.kvOpStep_putKeyOp_changes x.key x.val σ
  obtain ⟨h1, h2⟩ := kvOpStep_putKeyOp_pins x.key x.val σ
  refine ⟨hch, ⟨h1.trans hb.1, h2.trans hb.2⟩, ?_⟩
  intro i hi
  have hi' := hi
  simp only [hch, List.length_append, List.length_singleton] at hi'
  rcases Nat.lt_or_ge i σ.changes.length with hl | hl
  · have e : (kvOpStep (.put (client.putKeyOp x.key x.val)) σ).changes[i] = σ.changes[i] := by
      simp only [hch, List.getElem_append_left hl]
    rw [e]; exact hc i hl
  · have hi2 : i = σ.changes.length := by omega
    subst hi2
    right
    refine ⟨x.key, x.val, ?_⟩
    simp only [hch, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem_cons_zero]

end pure

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]

/-- **The cache's extension of the KV state** (see the file header). -/
def cacheT (γc : GName) (σ : KVState) : IProp GF :=
  iprop(monoListAuthOwn γc 1 σ.changes ∗ ⌜ChangesPut σ ∧ BootForm σ ∧ σ.rev < 2 ^ 63⌝)

instance cacheT_timeless (γc : GName) (σ : KVState) : Timeless (cacheT (GF := GF) γc σ) := by
  unfold cacheT monoListAuthOwn; infer_instance

/-- **B1's law at the cache's extension** (see the file header). -/
theorem cacheT_law (γc : GName) (x : InM) (hx : cacheG x) (σ : KVState) :
    cacheT (GF := GF) γc σ ∗ iprop(⌜kvRoom σ⌝) ⊢ |==> cacheT γc (srvStep x σ) := by
  iintro ⟨Ht, %Hroom⟩
  iunfold cacheT at Ht
  icases Ht with ⟨Ha, %Hok⟩
  obtain ⟨hch, hb, hc⟩ := cache_step x hx σ Hok.2.1 Hok.1
  have hrev : (srvStep x σ).rev = σ.rev + 1 := by
    rw [hb.rev, Hok.2.1.rev, hch, List.length_append, List.length_singleton]
  unfold cacheT
  rw [hch]
  imod monoListAuthOwn_update_app (GF := GF) (γ := γc)
    [[mvcc.Change.put x.key x.val (W64 0)]] $$ Ha with ⟨Ha, -⟩
  imodintro
  iframe Ha
  ipureintro
  refine ⟨hc, hb, ?_⟩
  rw [hrev]
  unfold kvRoom at Hroom
  omega

end ghost

section inputs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- **The cache workload's input of client `id`, of `w` writers** (lintest's `inOk` for `cacheGen w`; an
`IProp`, as an `Input`'s model is in the memory its slices point to, `inOwn`): a boxed `Input` holding an
input `Gen` may return, a writer's (`id < w`) a Put with no flags (`cacheG`), a reader's a range of one key
with no options (`cacheRangeM`). -/
def cacheInOk (w : Nat) (id : w64) (i : GoInterface) : IProp GF :=
  iprop(∃ (x : Input) (m : InM), ⌜i = boxIn x ∧ GenIn m ∧
    (if sint.Z id < (w : Int) then cacheG m else ∃ k, m = cacheRangeM k)⌝ ∗ inOwn x m)

instance cacheInOk_persistent (w : Nat) (id : w64) (i : GoInterface) :
    Persistent (cacheInOk (GF := GF) w id i) := by
  unfold cacheInOk; infer_instance

/-- An `Input` whose slices are nil holds the model input of its scalar fields (`cacheGen`'s literals). -/
theorem inOwn_cacheLeaf (x : Input) (m : InM) (hc : x.Cmps' = slice.nil) (ht : x.Then' = slice.nil)
    (he : x.Else' = slice.nil) (hs : x.Subs' = slice.nil)
    (hm : m = ⟨x.Kind', x.Key', x.Val', x.End', x.Ign', x.Opt', [], [], [], [], x.Prev'⟩) :
    ⊢ inOwn (GF := GF) x m := by
  subst hm
  unfold inOwn
  rw [hc, ht, he, hs]
  iintro
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  isplitl []
  · iapply ownSlice_nil
  isplitl []
  · iapply ownSlice_nil
  isplitl []
  · iapply ownSlice_nil
  iexists []
  isplitl []
  · iapply ownSlice_nil
  iapply BigSepL2.bigSepL2_nil.2; iempintro

end inputs

end etcd_dist_client
end EtcdGrove
end Perennial
