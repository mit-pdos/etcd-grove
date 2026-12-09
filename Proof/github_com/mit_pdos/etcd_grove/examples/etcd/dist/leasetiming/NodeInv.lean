/-
Lean-first (no Rocq counterpart).

# The lease-timing nodes' invariant: the base's other half, tied to the KV (#90, P3)

`notes/lease-timing-scw-proof.md`, "The invariant `ltInv`"; ledger 2026-12-09 ("lease-timing's nodes get the base's
other half"). The orchestrator's side (`LtInv.lean`) keeps half of the base `ltBase γ st` in `ltCtx γ`; the slot
update `ltUpd γ Eop i Φ` (`ltLin`) is an atomic update over that base. A node fires it where the KV linearizes its
call (inside the KV's atomic update, `kvAu1`'s mask `(⊤ ∖ srvRaftN) ∖ kvN`), so the base's other half lives in an
invariant of the nodes, beside the clients' KV half:

- `ltNodeN`, `ltEop`: the nodes' invariant's namespace, and the mask the slot update leaves out (the KV's commit,
  `srvRaftN ∪ kvN`, and the nodes' invariant): `ltUpd γ ltEop` is the nodes' service's slot update (`client/Shares.lean`).
- `ltTie σ st`: every register key (`ltRegKeys`, `Gen`'s keys `lt/k0` .. `lt/k2`) has in the KV state `σ` the base's
  value (`""` if absent; at most 256 bytes, `Gen`'s values: a read's reply fits), and no lease (so no lease's expiry or revocation changes it); and no lease of the table is
  `NoLease` (`0`: a revocation of `0` would delete the register keys; grants never add it, `leaseGrantOk`). The KV
  steps that keep it are `TieLemmas.lean`'s.
- `ltNodeBody γ γn Γ`: the clients' KV half `etcdKV Γ.kv σ` (whole: no other workload of a T deployment writes the KV;
  as `kvHalfInv`'s), the base's other half `ltBase γ st`, `ltTie σ st`. `γn` names the node side's own ghost state (the
  ownership of cached entries, R2: not yet; `LtNodeNames` is to grow, the share's statement does not change).
- `ltNodeShare γ Γ`: `∃ γn, inv ltNodeN (ltNodeBody γ γn Γ)`, persistent: the node's share's part `N Γ`
  (`ltNodePre`), what `CacheOp`/`WriterOp` fire the slot update from.
- `ltNodeShare_alloc`: class T's start allocates it from the start's KV half at the boot state (no key) and the base
  half `lt_alloc` gives.

Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.LtInv
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DistViewDef

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProofMode
open go_etcd_io.etcd.server.v3.etcdserver etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

/-! ## Masks -/

/-- The nodes' invariant's namespace. -/
def ltNodeN : Namespace := nroot.@"ltNode"

/-- **The mask the nodes' slot update leaves out** (see the file header). -/
def ltEop : CoPset := ↑srvRaftN ∪ ↑kvN ∪ ↑ltNodeN

/-- The orchestrator's invariants (`ltN`) are apart from `ltEop`. -/
theorem ltN_ltEop : (↑ltN : CoPset) ⊆ ⊤ \ ltEop := by
  intro p hp
  change p ∈ (↑(nroot.@"ltPend") : CoPset) at hp
  simp only [ltEop, CoPset.in_diff, CoPset.in_union, not_or]
  refine ⟨CoPset.mem_full, ⟨?_, ?_⟩, ?_⟩
  · intro h
    exact ndot_ne_disjoint nroot (show "ltPend" ≠ "raft_commit" by decide) p ⟨hp, h⟩
  · intro h
    exact ndot_ne_disjoint nroot (show "ltPend" ≠ "server_kv" by decide) p ⟨hp, h⟩
  · intro h
    change p ∈ (↑(nroot.@"ltNode") : CoPset) at h
    exact ndot_ne_disjoint nroot (show "ltPend" ≠ "ltNode" by decide) p ⟨hp, h⟩

/-- The nodes' invariant can be opened inside a KV client's atomic update (`kvAu1`'s mask). -/
theorem ltNodeN_kvMask : (↑ltNodeN : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvN := by
  intro p hp
  change p ∈ (↑(nroot.@"ltNode") : CoPset) at hp
  simp only [CoPset.in_diff]
  refine ⟨⟨CoPset.mem_full, ?_⟩, ?_⟩
  · intro h
    exact ndot_ne_disjoint nroot (show "ltNode" ≠ "raft_commit" by decide) p ⟨hp, h⟩
  · intro h
    exact ndot_ne_disjoint nroot (show "ltNode" ≠ "server_kv" by decide) p ⟨hp, h⟩

/-! ## The tie -/

section pure
variable [GooseExts]

/-- The key-value of `k` in the current store of `σ`, if any. -/
def kvAt (σ : KVState) (k : GoString) : Option EtcdKv := mvcc.findKey k σ.kvs

/-- **The tie** (see the file header). -/
def ltTie (σ : KVState) (st : Base) : Prop :=
  W64 0 ∉ σ.leases.ids ∧ ∀ k ∈ ltRegKeys, st k = ((kvAt σ k).map EtcdKv.value).getD [] ∧
    (∀ kv, kvAt σ k = some kv → kv.lease = W64 0) ∧ (st k).length ≤ 256

/-- At an empty store with no lease, the empty base is tied. -/
theorem ltTie_empty (σ : KVState) (h : σ.kvs = []) (hl : σ.leases = []) : ltTie σ (baseOf []) := by
  refine ⟨by simp [hl, LeaseTable.ids], fun k _ => ?_⟩
  simp [kvAt, h, baseOf, mvcc.findKey]

end pure

/-! ## The invariant -/

/-- The node side's ghost names (see the file header: to grow with R2). -/
structure LtNodeNames where
  o : GName

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics] [raftAsm : go_etcd_io.raft.v3.Assumptions]

include Gg

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The nodes' invariant's contents** (see the file header). -/
def ltNodeBody (γ : LtNames) (_γn : LtNodeNames) (Γ : DistView) : IProp GF :=
  iprop(∃ (σ : KVState) (st : Base), etcdKV Γ.kv σ ∗ ltBase γ st ∗ ⌜ltTie σ st⌝)

/-- **The node's share at the view `Γ`** (persistent; see the file header). -/
def ltNodeShare (γ : LtNames) (Γ : DistView) : IProp GF :=
  iprop(∃ γn : LtNodeNames, inv ltNodeN (ltNodeBody γ γn Γ))

instance ltNodeShare_persistent (γ : LtNames) (Γ : DistView) : Persistent (ltNodeShare (GF := GF) γ Γ) := by
  unfold ltNodeShare; infer_instance

omit raftAsm in
/-- **Class T's start allocates the nodes' invariant** (see the file header). -/
theorem ltNodeShare_alloc (γ : LtNames) (Γ : DistView) (γk : KVNames) (hk : Γ.kv = γk) (σ : KVState)
    (hσ : σ.kvs = []) (hl : σ.leases = []) (E : CoPset) :
    ⊢ etcdKV (GF := GF) γk σ -∗ ltBase γ (baseOf []) ={E}=∗ ltNodeShare γ Γ := by
  subst hk
  iintro Hk Hb
  unfold ltNodeShare
  iexists ⟨0⟩
  iapply inv_alloc ltNodeN E
  inext
  unfold ltNodeBody
  iexists σ, baseOf []
  iframe Hk Hb
  ipureintro
  exact ltTie_empty σ hσ hl

end defs

end leasetiming
end EtcdGrove
end Perennial
