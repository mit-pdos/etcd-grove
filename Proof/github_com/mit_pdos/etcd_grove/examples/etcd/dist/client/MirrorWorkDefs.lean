/- Lean-first (no Rocq counterpart).

# The mirror workload of `examples/etcd/dist/client`: its vocabulary (#102 item 8, 2026-12-22)

`RunMirror` runs on its orchestrator machine against every member's client endpoint, at the cluster's view `Γ`, owning
the prefix `mi/` of the cluster's shared KV (`etcd_dist.kvPfxH`, `KVPfxDist.lean`) beside the other workloads' prefixes.
Its argument needs nothing of who writes `mi/` (its writer and the rounds' own puts): the copy is compared with etcd's
own past, which never changes.

- **What a read learns** (`mirSeen γh σ₀ σ`, persistent; the read update `mirReadAu`, of `SyncBase`'s pages, the watch
  and the checks' `Get`s): the state read extends the start's (`KVExt σ₀`), and its changes are a lower bound of the
  KV's. Two such states have changes one of which extends the other's, so they agree at every revision both have
  reached (`mirSeen_at`): `client/v3/mirror`'s `mirrorReadLaw` (`mirSeen_law`).
- **The copy at a revision** (`mirAt γh σ₀ M r`, persistent): the map `M` is the prefix's copy (`MirOk`) in a state read
  that has reached `r`, at `r`.
- **Its invariant** (`mirInv γ`, namespace `kvClientN.@"mi"`) keeps only the owner's half of `pfxView mi/`, for its
  writes' updates (`mirPutAu`, `mirDeleteAu`), whose results say nothing.

**The share** (what the start supplies; global): `mirrorShare eps`: a view `Γ` with auth off, every endpoint serving a
member of it (`membersAt`), the prefix `mi/` owned with no discipline from a start state of revision at least `1`, and
the owner's half at `[]`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVPfxHist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MirrorModel
public import Proof.go_etcd_io.etcd.client.v3.WatchStateDefs
public import Proof.go_etcd_io.etcd.client.v3.KeyOps
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.client.v3.InvOp
public import Proof.go_etcd_io.etcd.client.v3.mirror.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.client (mirrorKV)

/-! ## Pure part -/

section pure
variable [GooseExts]

/-- The mirror workload's prefix (`mirrorPrefix`). -/
abbrev mirrorPfx : GoString := go!"mi/"

theorem mirrorPfx_ne : mirrorPfx ≠ [] := by decide

/-- A delete of one key under `p` is local to `p`. -/
theorem pfxLocal_deleteKey (p k : GoString) (hk : p <+: k) :
    PfxLocal p (kvOpStep (.deleteRange (deleteWireOf (opDeleteModel k [])))) := by
  apply pfxLocal_deleteRange
  intro s c hc
  unfold txn.delChanges at hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
  have hin := (List.mem_filter.1 hv).2
  have : v.key = k := by
    simpa [inRange, deleteWireOf, opDeleteModel, opFold, OpFull.deleteInit, OpFull.newOp, OpModel.zero] using hin
  simpa [mvcc.Change.key, this] using hk

/-- The syncer's copy of the prefix is the prefix's key-values. -/
theorem mirrorKvs_pfx (s : KVStore) :
    mirror.mirrorKvs mirrorPfx s = s.kvs.filter fun v => decide (mirrorPfx <+: v.key) := by
  unfold mirror.mirrorKvs
  apply List.filter_congr
  intro v _
  by_cases h : mirrorPfx <+: v.key
  · have h1 : v.key ≠ [] := by
      intro h0; rw [h0] at h; exact mirrorPfx_ne (List.prefix_nil.1 h)
    simp [h, h1]
  · simp [h]

end pure

/-! ## The invariant and the updates -/

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The workload's invariant**: the owner's half of its prefix's key-values. -/
def mirInv (γ : GName) : IProp GF :=
  inv (client.kvClientN .@ "mi") iprop(∃ v : List EtcdKv, ghostVar γ (1 : Qp).half v ∗ emp)

instance mirInv_persistent (γ : GName) : Persistent (mirInv (GF := GF) γ) := by
  unfold mirInv; infer_instance

/-- **The workload's hold on the shared KV** (persistent): its prefix, and its invariant. -/
def mirKV (γk : KVNames) (γh : GName) (σ₀ : KVState) : IProp GF :=
  iprop(∃ γ : GName, kvPfxH γk mirrorPfx γ (fun _ => True) γh σ₀ ∗ mirInv γ ∗ ⌜1 ≤ σ₀.rev⌝)

instance mirKV_persistent (γk : KVNames) (γh : GName) (σ₀ : KVState) :
    Persistent (mirKV (GF := GF) γk γh σ₀) := by
  unfold mirKV; infer_instance

/-- **What a read learns** (see the file header). -/
def mirSeen (γh : GName) (σ₀ σ : KVState) : IProp GF :=
  iprop(⌜KVExt σ₀ σ ∧ 1 ≤ σ.rev⌝ ∗ monoListLbOwn γh σ.changes)

instance mirSeen_persistent (γh : GName) (σ₀ σ : KVState) : Persistent (mirSeen (GF := GF) γh σ₀ σ) := by
  unfold mirSeen; infer_instance

/-- **Two states read agree at the revisions both have reached.** -/
theorem mirSeen_at (γh : GName) (σ₀ σ₁ σ₂ : KVState) (r : Nat) :
    ⊢ mirSeen (GF := GF) γh σ₀ σ₁ -∗ mirSeen γh σ₀ σ₂ -∗
      ⌜r ≤ σ₁.rev → r ≤ σ₂.rev → σ₁.at r = σ₂.at r⌝ := by
  iintro H1 H2
  iunfold mirSeen at H1
  iunfold mirSeen at H2
  icases H1 with ⟨%h1, #Hl1⟩
  icases H2 with ⟨%h2, #Hl2⟩
  ihave %Hp := mono_list_lb_valid γh σ₁.changes σ₂.changes $$ Hl1 Hl2
  ipureintro
  intro hr1 hr2
  rcases Hp with hp | hp
  · exact KVExt.at_eq h1.1 h2.1 hp r hr1
  · exact (KVExt.at_eq h2.1 h1.1 hp r hr2).symm

/-- **The states read are of one history** (`SyncBase`'s premise). -/
theorem mirSeen_law (γh : GName) (σ₀ : KVState) :
    ⊢ □ (∀ σ : KVState, □ mirSeen (GF := GF) γh σ₀ σ -∗ ⌜1 ≤ σ.rev⌝) ∗
      □ (∀ (σ₁ σ₂ : KVState) (r : Nat), □ mirSeen γh σ₀ σ₁ -∗ □ mirSeen γh σ₀ σ₂ -∗
        ⌜r ≤ σ₁.rev → r ≤ σ₂.rev → σ₁.at r = σ₂.at r⌝) := by
  isplitl []
  · iintro !> %σ #H
    iunfold mirSeen at H
    icases H with ⟨%h, -⟩
    ipureintro; exact h.2
  · iintro !> %σ₁ %σ₂ %r #H1 #H2
    iapply mirSeen_at γh σ₀ σ₁ σ₂ r $$ H1 H2

/-- **A read update** from a lower bound `l0` of the history, which the state read extends. -/
theorem mirReadAu (γk : KVNames) (γh : GName) (σ₀ : KVState) (l0 : List (List mvcc.Change))
    (Q : KVState → IProp GF) :
    mirKV (GF := GF) γk γh σ₀ ∗ monoListLbOwn γh l0 ∗
        □ (∀ σ, ⌜l0 <+: σ.changes⌝ -∗ mirSeen γh σ₀ σ -∗ □ Q σ) ⊢ kvReadAu γk Q := by
  iintro ⟨#H, #Hl0, #HQ⟩
  iunfold mirKV at H
  icases H with ⟨%γ, #Hp, #Hi, %h1⟩
  iunfold mirInv at Hi
  iapply (kvPfx_readAuH γk mirrorPfx γ (fun _ => True) γh σ₀ "mi" (by decide) (fun _ => iprop(emp)) l0 Q)
  isplitr
  · iexact Hp
  isplitr
  · iexact Hi
  isplitr
  · iexact Hl0
  iintro !> %σ %Hh #Hlb HW
  imodintro
  iframe HW
  iapply HQ
  · ipureintro; exact Hh.1
  iunfold mirSeen
  iframe Hlb
  ipureintro
  exact ⟨Hh.2.1, Nat.le_trans h1 Hh.2.1.rev_le⟩

/-- `mirReadAu` from no bound. -/
theorem mirReadAu0 (γk : KVNames) (γh : GName) (σ₀ : KVState) :
    mirKV (GF := GF) γk γh σ₀ ⊢ |==> kvReadAu γk (mirSeen γh σ₀) := by
  iintro #H
  imod (monoListLbOwn_nil (GF := GF) (A := List mvcc.Change) γh) with #Hl0
  imodintro
  iapply mirReadAu γk γh σ₀ []
  iframe #
  iintro !> %σ - #Hs !>
  iexact Hs

/-- **The update of one of the workload's writes** (local to its prefix), whose result says nothing. -/
theorem mirWriteAu (γk : KVNames) (γh : GName) (σ₀ : KVState) (f : KVState → KVState)
    (hf : PfxLocal mirrorPfx f) :
    mirKV (GF := GF) γk γh σ₀ ⊢
      AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γk (f σ) ∗ ⌜kvRoom σ⌝, COMM iprop(True) }> := by
  iintro #H
  iunfold mirKV at H
  icases H with ⟨%γ, #Hp, #Hi, -⟩
  iunfold mirInv at Hi
  iapply (kvPfx_au1H γk mirrorPfx γ (fun _ => True) γh σ₀ "mi" (by decide) (fun _ => iprop(emp)) f hf
    (fun _ _ _ _ _ _ _ => trivial) (fun _ => iprop(True)))
  isplitr
  · iexact Hp
  isplitr
  · iexact Hi
  iintro %σ - - HW
  imodintro
  iframe HW

/-- **The map `M` is the prefix's copy at the revision `r`** (see the file header). -/
def mirAt (γh : GName) (σ₀ : KVState) (M : GMap GoString mirrorKV) (r : Nat) : IProp GF :=
  iprop(∃ σ : KVState, mirSeen γh σ₀ σ ∗ ⌜r ≤ σ.rev ∧ MirOk M mirrorPfx (σ.at r).kvs⌝)

instance mirAt_persistent (γh : GName) (σ₀ : KVState) (M : GMap GoString mirrorKV) (r : Nat) :
    Persistent (mirAt (GF := GF) γh σ₀ M r) := by
  unfold mirAt; infer_instance

/-- The copy at `r` is so in any state read that has reached `r`. -/
theorem mirAt_in (γh : GName) (σ₀ : KVState) (M : GMap GoString mirrorKV) (r : Nat) (σ : KVState)
    (hr : r ≤ σ.rev) :
    ⊢ mirAt (GF := GF) γh σ₀ M r -∗ mirSeen γh σ₀ σ -∗ ⌜MirOk M mirrorPfx (σ.at r).kvs⌝ := by
  iintro H Hs
  iunfold mirAt at H
  icases H with ⟨%σ', Hs', %h⟩
  ihave %He := mirSeen_at γh σ₀ σ' σ r $$ Hs' Hs
  ipureintro
  rw [← He h.1 hr]; exact h.2

/-- **The copy `SyncBase` gives**: its key-values, inserted in an empty map. -/
theorem mirAt_base (γh : GName) (σ₀ : KVState) (R : w64) (kvs : List EtcdKv) :
    (∃ σ : KVState, □ mirSeen (GF := GF) γh σ₀ σ ∗ ⌜1 ≤ sint.Z R ∧ sint.Z R ≤ (σ.rev : Int) ∧ kvRevFits σ.rev ∧
        kvs = mirror.mirrorKvs mirrorPfx (σ.at (sint.nat R))⌝) ⊢
      ⌜1 ≤ sint.Z R⌝ ∗ mirAt γh σ₀ (mirIns ∅ kvs) (sint.nat R) := by
  iintro ⟨%σ, #Hs, %h⟩
  obtain ⟨h1, h2, -, rfl⟩ := h
  isplitl []
  · ipureintro; exact h1
  iunfold mirAt
  iexists σ
  iframe Hs
  ipureintro
  refine ⟨by have : sint.nat R = (sint.Z R).toNat := rfl; omega, ?_⟩
  rw [mirrorKvs_pfx]
  exact mirOk_base mirrorPfx _ (KVStore.kvs_sorted _)

end ghost

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The workload's hold on the KV, allocated** from its prefix and the owner's half. -/
theorem mirKV_alloc (γk : KVNames) (γ γh : GName) (σ₀ : KVState) (h1 : 1 ≤ σ₀.rev) (E : CoPset) :
    kvPfxH (Gg := hG.goose_globalGS) (GF := GF) γk mirrorPfx γ (fun _ => True) γh σ₀ ∗
      ghostVar (GF := GF) γ (1 : Qp).half ([] : List EtcdKv) ={E}=∗
      mirKV (Gg := hG.goose_globalGS) γk γh σ₀ := by
  iintro ⟨#Hp, Hh⟩
  imod (inv_alloc (client.kvClientN .@ "mi") E
      iprop(∃ v : List EtcdKv, ghostVar (GF := GF) γ (1 : Qp).half v ∗ emp)) $$ [Hh] with #Hinv
  · inext; iexists []; iframe Hh
  imodintro
  iunfold mirKV
  iexists γ
  iframe Hp
  isplitl []
  · iunfold mirInv; iexact Hinv
  ipureintro; exact h1

end alloc

/-! ## The orchestrator's share (global) -/

section shares
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

/-- **mirror's orchestrator share at the endpoints `eps`** (`RunMirror.spec`'s; see the file header). -/
def mirrorShare (eps : List GoString) : IProp GF :=
  iprop(∃ (Γ : DistView) (γ γh : GName) (σ₀ : KVState),
    ⌜Γ.auth = false ∧ 1 ≤ σ₀.rev⌝ ∗ membersAt eps Γ ∗
    kvPfxH Γ.kv mirrorPfx γ (fun _ => True) γh σ₀ ∗ ghostVar γ (1 : Qp).half ([] : List EtcdKv))

end shares

end etcd_dist_client
end EtcdGrove
end Perennial

end
