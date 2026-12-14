/-
Lean-first (no Rocq counterpart).

# The lease-timing machines' share and their operations' laws, parametric in the slot update

`Node`'s structure (`notes/lease-timing-scw-proof.md`, "The node side"), over the service `ltSvc (upd Γ)` (`Wire.lean`)
whose slot update `upd` is a parameter until the node's invariant can define it (its KV half is blocked, #90):

- `ltClient Γ eps V cl`: what `NewClients` gives a machine of its client `cl` of the endpoints `eps`, with the start's
  address facts of them (`membersAt`): what the operations' proofs build their client facts from (`leaseClientAtL`,
  `kvClientAt`).
- `ltNodePre upd N addr eps`: a machine's share of the start, as kvremote's `kvNodePre`: for some view `Γ` of the
  cluster (auth off, revocable lease mode, the members' lessor names distinct), its endpoints members of `Γ`
  (`membersAt`), its address serving `ltSvc (upd Γ)` (`svcAddr`) and the node side's share `N Γ` at the same view
  (class T's: the nodes' invariant `ltNodeShare γ Γ`, `NodeInv.lean`); the pure facts `NewClients` and the client's
  calls take (plain endpoints, `EtcdError` an `errors.As` target, a watch environment).
- `newCacheAt cl c m`: `Node`'s fresh cache, `&cache{cli: cl, ents: make(map)}`.

The operations' facts are `CacheOp.spec upd N` and `WriterOp.spec upd N` (`Spec/.../leasetiming/{CacheOp,WriterOp}.lean`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Wire
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ClientLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KvDefs
public import Perennial.Proof.errors.Base
public import GooseLang.Ext.Net.Impl

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Net client etcd_dist
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

/-- A slot update of the machines' service at each view (see the file header). -/
abbrev LtUpd (GF : BundledGFunctors) [GooseExts] := DistView → Input → (Output → IProp GF) → IProp GF

section view
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]

/-- **The view's premises** of the client laws (`ClientLaws.lean`) and the client's calls. -/
def ltViewOk (Γ : DistView) : Prop :=
  Γ.auth = false ∧ Γ.kv.lm = .revocable ∧ (∀ a b : w64, Γ.ls a = Γ.ls b → a = b) ∧
    errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty ∧
    -- (#90 D1 (a) P3b) the cluster uncapped (the start's `c.γk.lt.cap = false`): `Grant`'s TTL is free
    Γ.kv.lt.cap = false

end view

section share
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- **A machine's client** (see the file header; persistent). -/
def ltClient (Γ : DistView) (eps : List GoString) (V : WEnv GF) (cl : Loc) : IProp GF :=
  iprop(isNewClient cl eps V ∗ clientNoProxy cl ∗ membersAt (Gg := hG.goose_globalGS) eps Γ)

instance ltClient_persistent (Γ : DistView) (eps : List GoString) (V : WEnv GF) (cl : Loc) :
    Persistent (ltClient (hG := hG) Γ eps V cl) := by
  unfold ltClient; infer_instance

/-- **A machine's share** (see the file header), at the global ghost state only. -/
def ltNodePre (upd : LtUpd GF) (N : DistView → IProp GF) (addr : GoString) (eps : List GoString) : IProp GF :=
  iprop(∃ Γ : DistView, ⌜ltViewOk Γ ∧ plainEndpoints eps ∧ Nonempty (WEnv GF)⌝ ∗
    membersAt (Gg := hG.goose_globalGS) eps Γ ∗
    svcAddr (Gg := hG.goose_globalGS) (ltSvc (upd Γ)).toRSvc addr ∗ N Γ)

/-- **`Node`'s fresh cache** (see the file header). -/
def newCacheAt (cl c : Loc) (m : GoMap) : IProp GF :=
  iprop(c ↦ ({ cli' := cl, ents' := m } : cache) ∗ m ↦$ (∅ : GMap GoString Loc))

private theorem mem_rotateL' {α : Type} [Inhabited α] {xs : List α} {i : Nat} {x : α}
    (h : x ∈ rotateL xs i) : x ∈ xs := by
  unfold rotateL at h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  have hlen : 0 < xs.length := by have := List.mem_range.1 hj; omega
  have hk : (i + j) % xs.length < xs.length := Nat.mod_lt _ hlen
  rw [getElem!_pos xs ((i + j) % xs.length) hk]; exact List.getElem_mem hk

/-- The members' address facts at a rotation of their addresses. -/
theorem membersAt_rotateL' (Γ : DistView) (eps : List GoString) (i : Nat) :
    membersAt (Gg := hG.goose_globalGS) eps Γ ⊢ membersAt (Gg := hG.goose_globalGS) (rotateL eps i) Γ := by
  unfold membersAt
  refine intuitionistically_of_intuitionistic.2.trans (BigSepL.bigSepL_intro fun k x hx => ?_)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (mem_rotateL' (List.mem_of_getElem? hx))
  exact intuitionistically_elim.trans (BigSepL.bigSepL_lookup hj)

/-- A rotation of plain endpoints is plain. -/
theorem plainEndpoints_rotateL' {eps : List GoString} (h : plainEndpoints eps) (c : Nat) :
    plainEndpoints (rotateL eps c) := by
  obtain ⟨hne, hpl⟩ := h
  refine ⟨fun h => ?_, fun ep hep => hpl ep (mem_rotateL' hep)⟩
  have := congrArg List.length h
  rw [rotateL_length] at this
  exact hne (List.eq_nil_of_length_eq_zero this)

end share

end leasetiming
end EtcdGrove
end Perennial
