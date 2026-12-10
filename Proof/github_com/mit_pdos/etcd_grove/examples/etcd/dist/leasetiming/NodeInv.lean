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
  `NoLease` (`0`: a revocation of `0` would delete the register keys; grants never add it, `leaseGrantOk`); and every
  ownership key present was created (`ownCr`: its create revision is not `0`). The KV
  steps that keep it are `TieLemmas.lean`'s.
- `ltNodeBody γ γn Γ`: the clients' KV half `etcdKV Γ.kv σ` (whole: no other workload of a T deployment writes the KV;
  as `kvHalfInv`'s), the base's other half `ltBase γ st`, `ltTie σ st`, and R2, `ltOwn γn Γ σ st` (session 7,
  2026-12-09; `notes/lease-timing-scw-proof.md`, Phase 5): the claimed leases' map `γn.o : w64 → Option (k, v)`, its
  authority here; per claimed `L` its `grantedOnce Γ L` (`grantPromise.law`'s, kept forever, so `L` is claimed at most
  once), and per owned entry `L ↦ some (k, v)` its ownership branch `ownAt σ st L k v` (`L` live, `k/own` created with
  lease `L`, the base's `k` is `v`) or `L`'s expiry evidence `expiryEvK Γ.kv L`. The owner cache holds the element.
  `ltOwn_mono`, `ltOwn_expire`: R2 across a step that keeps every ownership branch, and across `L`'s revocation told the
  evidence.
- `ltNodeShare γ Γ`: `∃ γn, inv ltNodeN (ltNodeBody γ γn Γ)` and the clock tie's mirror at the view's KV names
  `clockTieInv Γ.kv` (`ClockMirror.lean`; session 17, ledger 2026-12-10, "the client machine's share carries the clock
  instances"), persistent: the node's share's part `N Γ` (`ltNodePre`), what `CacheOp`/`WriterOp` fire the slot update
  from, and what discharges `Node.specSvc`'s tie premise (`ltNodeShare_tie`). Stated under the clock extension's
  instances, as the mirror is.
- `ltNodeShare_alloc`: class T's start allocates it from the start's KV half at the boot state (no key), the base
  half `lt_alloc` gives and the start's mirror at the KV names (`leasetiming.clusterStartDC_tie`).

Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.LtInv
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DistViewDef
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseValidUntil
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ClockMirror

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

/-- **Every ownership key present was created** (session 8, 2026-12-09): its create revision is not `0`, so the
writers' guard `CreateRevision(k/own) = 0` fails while it is present, and an acquisition's guard holds only when it is
absent (its put then creates it at the next revision). -/
def ownCr (σ : KVState) : Prop :=
  ∀ (k : GoString) (kv : EtcdKv), kvAt σ (k ++ go!"/own") = some kv → kv.createRev ≠ W64 0

/-- **The tie** (see the file header). -/
def ltTie (σ : KVState) (st : Base) : Prop :=
  W64 0 ∉ σ.leases.ids ∧ (∀ k ∈ ltRegKeys, st k = ((kvAt σ k).map EtcdKv.value).getD [] ∧
    (∀ kv, kvAt σ k = some kv → kv.lease = W64 0) ∧ (st k).length ≤ 256) ∧ ownCr σ

/-- **An entry's ownership branch** (R2): lease `L` is live, the ownership key `k/own` carries it (created, so the
writers' guard `CreateRevision(k/own) = 0` fails), and the base's value of `k` is the cached `v`. -/
def ownAt (σ : KVState) (st : Base) (L : w64) (k v : GoString) : Prop :=
  L ∈ σ.leases.ids ∧ (∃ kv, kvAt σ (k ++ go!"/own") = some kv ∧ kv.lease = L ∧ kv.createRev ≠ W64 0) ∧ st k = v

/-- At an empty store with no lease, the empty base is tied. -/
theorem ltTie_empty (σ : KVState) (h : σ.kvs = []) (hl : σ.leases = []) : ltTie σ (baseOf []) := by
  refine ⟨by simp [hl, LeaseTable.ids], fun k _ => ?_, fun k kv hkv => ?_⟩
  · simp [kvAt, h, baseOf, mvcc.findKey]
  · simp [kvAt, h, mvcc.findKey] at hkv

end pure

/-! ## The invariant -/

/-- The node side's ghost names: `o`, the claimed leases' map (R2). -/
structure LtNodeNames where
  o : GName

/-- R2's map: a claimed lease id to its owned entry `(k, v)` (`some`) or `none` once released. -/
abbrev OwnMap := GMap w64 (Option (GoString × GoString))

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics] [raftAsm : go_etcd_io.raft.v3.Assumptions]

include Gg

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **R2, one claimed lease** `L`: its grant-once token, kept forever (a second claim of `L` meets it), and, while the
entry is owned (`some (k, v)`), its ownership branch or the lease's expiry evidence (every promise of `L` is past). -/
def ltOwnEnt (Γ : DistView) (σ : KVState) (st : Base) (L : w64) (o : Option (GoString × GoString)) : IProp GF :=
  iprop(grantedOnce Γ L ∗ match o with
    | none => True
    | some kv => ⌜ownAt σ st L kv.1 kv.2⌝ ∨ expiryEvK Γ.kv L)

/-- **R2**: the claimed leases' map `γn.o`, its authority here, the owner cache holding the element of an owned
entry. -/
def ltOwn (γn : LtNodeNames) (Γ : DistView) (σ : KVState) (st : Base) : IProp GF :=
  iprop(∃ M : OwnMap, ghostMapAuth γn.o 1 M ∗ [∗map] L ↦ o ∈ M, ltOwnEnt Γ σ st L o)

omit raftAsm in
/-- **R2 is kept by a step that keeps every ownership branch.** -/
theorem ltOwn_mono (γn : LtNodeNames) (Γ : DistView) (σ σ' : KVState) (st st' : Base)
    (h : ∀ L k v, ownAt σ st L k v → ownAt σ' st' L k v) :
    ltOwn (GF := GF) γn Γ σ st ⊢ ltOwn γn Γ σ' st' := by
  unfold ltOwn
  iintro ⟨%M, Ha, Hm⟩
  iexists M
  iframe Ha
  iapply (BigSepM.bigSepM_mono_of_forall ?_) $$ Hm
  intro L o
  unfold ltOwnEnt
  iintro ⟨Hg, Ho⟩
  iframe Hg
  cases o with
  | none => itrivial
  | some kv =>
    icases Ho with (%Ho | Ho)
    · ileft; ipureintro; exact h L kv.1 kv.2 Ho
    · iright; iexact Ho

omit raftAsm in
/-- **R2 across a revocation of `id` told the expiry evidence**: the entries of `id` take the evidence, the others keep
their branch. -/
theorem ltOwn_expire (γn : LtNodeNames) (Γ : DistView) (σ σ' : KVState) (st : Base) (id : w64)
    (h : ∀ L k v, L ≠ id → ownAt σ st L k v → ownAt σ' st L k v) :
    expiryEvK (GF := GF) Γ.kv id ⊢ ltOwn γn Γ σ st -∗ ltOwn γn Γ σ' st := by
  unfold ltOwn
  iintro #He ⟨%M, Ha, Hm⟩
  iexists M
  iframe Ha
  iapply (BigSepM.bigSepM_impl) $$ Hm
  imodintro
  iintro %L %o %- Hent
  unfold ltOwnEnt
  icases Hent with ⟨Hg, Ho⟩
  iframe Hg
  cases o with
  | none => itrivial
  | some kv =>
    by_cases hL : L = id
    · subst hL; iright; iexact He
    · icases Ho with (%Ho | Ho)
      · ileft; ipureintro; exact h L kv.1 kv.2 hL Ho
      · iright; iexact Ho

/-- **The nodes' invariant's contents** (see the file header). -/
def ltNodeBody (γ : LtNames) (γn : LtNodeNames) (Γ : DistView) : IProp GF :=
  iprop(∃ (σ : KVState) (st : Base), etcdKV Γ.kv σ ∗ ltBase γ st ∗ ⌜ltTie σ st⌝ ∗ ltOwn γn Γ σ st)

end defs

section share
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

include Gg

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The node's share at the view `Γ`** (persistent; see the file header). -/
def ltNodeShare (γ : LtNames) (Γ : DistView) : IProp GF :=
  iprop((∃ γn : LtNodeNames, inv ltNodeN (ltNodeBody γ γn Γ)) ∗ clockTieInv Γ.kv)

instance ltNodeShare_persistent (γ : LtNames) (Γ : DistView) : Persistent (ltNodeShare (GF := GF) γ Γ) := by
  unfold ltNodeShare; infer_instance

omit raftAsm in
/-- **The node's share carries the clock tie's mirror** at the view's KV names (`Node.specSvc`'s premise). -/
theorem ltNodeShare_tie (γ : LtNames) (Γ : DistView) : ltNodeShare (GF := GF) γ Γ ⊢ clockTieInv Γ.kv := by
  unfold ltNodeShare
  iintro ⟨-, #H⟩
  iexact H

omit raftAsm in
/-- **Class T's start allocates the nodes' invariant** (see the file header). -/
theorem ltNodeShare_alloc (γ : LtNames) (Γ : DistView) (γk : KVNames) (hk : Γ.kv = γk) (σ : KVState)
    (hσ : σ.kvs = []) (hl : σ.leases = []) (E : CoPset) :
    ⊢ clockTieInv γk -∗ etcdKV (GF := GF) γk σ -∗ ltBase γ (baseOf []) ={E}=∗ ltNodeShare γ Γ := by
  subst hk
  iintro #Ht Hk Hb
  unfold ltNodeShare
  iframe Ht
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := Option (GoString × GoString)) with ⟨%o, Ho⟩
  iexists ⟨o⟩
  iapply inv_alloc ltNodeN E
  inext
  unfold ltNodeBody
  iexists σ, baseOf []
  iframe Hk Hb
  isplitr
  · ipureintro
    exact ltTie_empty σ hσ hl
  · unfold ltOwn
    iexists ∅
    iframe Ho
    iapply (BigSepM.bigSepM_empty_intro (P := iprop(True)))
    try itrivial

end share

end leasetiming
end EtcdGrove
end Perennial
