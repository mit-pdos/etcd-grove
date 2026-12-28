/-
**The members' health addresses in a cluster's start** (Lean-first, #102 item 9, 2026-12-22). A member that serves its
health endpoints does so at an address of its own (`Member.health`), whose HTTP protocol the start sets, as it sets the
client addresses' tables: `healthAddrAt`, for a member that keeps a KV floor the protocol tied to the floor
(`healthProto`, with its request table), for one that keeps none the plain one. `withHealth Addr` is a start's client
address facts `Addr` with each member's health address fact.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.HealthProto
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DeploymentDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ClusterStart

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.Std Iris.ProofMode Net go_etcd_io.etcd.server.v3.etcdserver etcdstart

section pure
variable [GooseExts]

/-- The health address of the member of `d` with the id `mid` (empty: it serves none). -/
def healthOf (d : Deployment) (mid : w64) : GoString :=
  (((d.ids.zip d.members).lookup mid).map Member.health).getD []

private theorem lookup_zip_map {α β : Type _} [BEq β] [LawfulBEq β] (f : α → β) (l : List α) (h : (l.map f).Nodup)
    (a : α) (ha : a ∈ l) : ((l.map f).zip l).lookup (f a) = some a := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons b l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    rcases List.mem_cons.1 ha with rfl | hl
    · simp
    · have hne : f a ≠ f b := fun e => h.1 (e ▸ List.mem_map_of_mem hl)
      rw [beq_eq_false_iff_ne.2 hne]
      exact ih h.2 hl

theorem healthOf_member (d : Deployment) (hnd : d.ids.Nodup) (m : Member) (hm : m ∈ d.members) :
    healthOf d (memberId (go!"http://" ++ m.peer) d.token) = m.health := by
  have h := lookup_zip_map (fun m : Member => memberId (go!"http://" ++ m.peer) d.token) d.members hnd m hm
  unfold healthOf
  rw [show d.ids = d.members.map (fun m : Member => memberId (go!"http://" ++ m.peer) d.token) from rfl, h]
  rfl

/-- **Whether a serializable health check of the member with the id `mid` may fail**: with auth on (a check reads as
root), or at a member that may stop (its store is closed then). -/
def healthFl (d : Deployment) (mid : w64) : Bool :=
  d.cfg.auth || (((d.ids.zip d.members).lookup mid).map Member.mayStop).getD false

theorem healthFl_member (d : Deployment) (hnd : d.ids.Nodup) (m : Member) (hm : m ∈ d.members) :
    healthFl d (memberId (go!"http://" ++ m.peer) d.token) = (d.cfg.auth || m.mayStop) := by
  have h := lookup_zip_map (fun m : Member => memberId (go!"http://" ++ m.peer) d.token) d.members hnd m hm
  unfold healthFl
  rw [show d.ids = d.members.map (fun m : Member => memberId (go!"http://" ++ m.peer) d.token) from rfl, h]
  rfl

end pure

section
variable {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
  [GoGlobalContext] [GoLocalContext] [go.Semantics] [go_etcd_io.raft.v3.Assumptions]
  [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The health address `a` of a member whose KV floor is `g`** (persistent; nothing if the member serves no health
endpoints), `fl` whether its serializable checks may fail (`healthFl`). -/
def healthAddrAt (au : Bool) (a : GoString) (g : Option GName) (γk : KVNames) : IProp GF :=
  match g with
  | none => healthAddrPlain au a
  | some γ => iprop(⌜a ≠ []⌝ → ∃ γt, healthTabAt γt γk ∗ http.httpProtoAtG (Gg := G) a (healthProto au γt (some γ)))

instance healthAddrAt_persistent (au : Bool) (a : GoString) (g : Option GName) (γk : KVNames) :
    Persistent (healthAddrAt (GF := GF) au a g γk) := by
  unfold healthAddrAt; split <;> infer_instance

theorem healthAddrAt_set (au : Bool) (m : Member) (g : Option GName) (γk : KVNames) :
    ⊢ regCtx (Gg := G) -∗ ([∗list] a ∈ m.healthAddrs, addrUnset (Gg := G) a) ={⊤}=∗
      healthAddrAt (GF := GF) au m.health g γk := by
  iintro #Hreg Hu
  by_cases h : m.health = []
  · imodintro
    cases g <;> simp only [healthAddrAt]
    · iunfold healthAddrPlain; iintro %h'; exact absurd h h'
    · iintro %h'; exact absurd h h'
  rw [show m.healthAddrs = [m.health] from if_neg h]
  ihave Hu := BigSepL.bigSepL_singleton.1 $$ Hu
  cases g with
  | none =>
    simp only [healthAddrAt]
    imod (http.http_set_proto (Gg := G) ⊤ m.health (healthProtoOf au (fun _ => iprop(True)))
      (healthProto_srvOk au _) (healthProto_namesOnlyOk au _)) $$ Hreg Hu with #Hp
    imodintro
    iunfold healthAddrPlain; iintro -; iexact Hp
  | some γ =>
    simp only [healthAddrAt]
    imod healthTab_alloc γk ⊤ with ⟨%γt, #Ht⟩
    imod (http.http_set_proto (Gg := G) ⊤ m.health (healthProto au γt (some γ))
      (healthProto_srvOk au _) (healthProto_namesOnlyOk au _)) $$ Hreg Hu with #Hp
    imodintro
    iintro -; iexists γt; iframe Ht Hp

/-- **The client address facts `Addr` with each member's health address**, the members' KV floors `kf`. -/
def withHealth (d : Deployment) (kf : w64 → Option GName) (Addr : ClusterNames → GoString → w64 → IProp GF) :
    ClusterNames → GoString → w64 → IProp GF :=
  fun c a mid => iprop(Addr c a mid ∗ healthAddrAt (healthFl d mid) (healthOf d mid) (kf mid) c.γk)

instance withHealth_persistent (d : Deployment) (kf : w64 → Option GName)
    (Addr : ClusterNames → GoString → w64 → IProp GF) [∀ c a i, Persistent (Addr c a i)] (c : ClusterNames)
    (a : GoString) (mid : w64) : Persistent (withHealth d kf Addr c a mid) := by
  unfold withHealth; infer_instance

theorem withHealth_addr (d : Deployment) (kf : w64 → Option GName)
    (Addr : ClusterNames → GoString → w64 → IProp GF) (c : ClusterNames) (a : GoString) (mid : w64) :
    withHealth d kf Addr c a mid ⊢ Addr c a mid := by
  unfold withHealth; iintro ⟨H, -⟩; iexact H

/-- The members' client address facts, without the health addresses. -/
theorem withHealth_addrs (d : Deployment) (kf : w64 → Option GName)
    (Addr : ClusterNames → GoString → w64 → IProp GF) (c : ClusterNames) (ns : List ClusterMember) :
    ([∗list] n ∈ ns, withHealth d kf Addr c n.client n.id) ⊢ [∗list] n ∈ ns, Addr c n.client n.id :=
  BigSepL.bigSepL_mono fun _ => withHealth_addr d kf Addr c _ _

/-- The health address fact of the member `m`. -/
theorem withHealth_health (d : Deployment) (kf : w64 → Option GName)
    (Addr : ClusterNames → GoString → w64 → IProp GF) (c : ClusterNames) (a : GoString) (hnd : d.ids.Nodup)
    (m : Member) (hm : m ∈ d.members) :
    withHealth d kf Addr c a (memberId (go!"http://" ++ m.peer) d.token) ⊢
      healthAddrAt (d.cfg.auth || m.mayStop) m.health (kf (memberId (go!"http://" ++ m.peer) d.token)) c.γk := by
  unfold withHealth; rw [healthOf_member d hnd m hm, healthFl_member d hnd m hm]; iintro ⟨-, H⟩; iexact H

theorem withHealth_member (d : Deployment) (hnd : d.ids.Nodup) (kf : w64 → Option GName)
    (Addr : ClusterNames → GoString → w64 → IProp GF) (c : ClusterNames) (i : Nat) (m : Member)
    (hm : d.members[i]? = some m) :
    withHealth d kf Addr c m.client (d.ids.getD i (W64 0)) ⊢
      healthAddrAt (d.cfg.auth || m.mayStop) m.health (kf (d.ids.getD i (W64 0))) c.γk := by
  rw [show d.ids.getD i (W64 0) = memberId (go!"http://" ++ m.peer) d.token by
    simp [Deployment.ids, List.getD_eq_getElem?_getD, hm]]
  exact withHealth_health d kf Addr c _ hnd m (List.mem_of_getElem? hm)

/-- **What a member of the deployment `d` gets of the start's address facts** by default: its client address set to
etcd's table at the cluster's view, and its health address, if it has one, to the plain protocol. -/
abbrev memberAddrD [go_etcd_io.etcd.client.v3.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] (c : ClusterNames) (d : Deployment) (i : Nat) :
    IProp GF :=
  withHealth d noFloor (fun c a mid => etcdAddrAt a (c.view d.cfg.auth) mid) c
    ((d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client) (d.ids.getD i (W64 0))

end

end Perennial.EtcdGrove.etcd_dist
