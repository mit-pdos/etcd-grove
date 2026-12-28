/- Lean-first (no Rocq counterpart).

# `etcd/dist`: the full start, for a well-formed deployment with auth off (`notes/etcd-dist-plan.md` §27.2, F8)

`etcd_start`: from the net extension's registry (`regCtx`) and every address of the deployment unset, the remote
library's names `ρ` and every machine's share (`startShares d boot ρ i`, in the order of `machines`):
- member `i`: `∃ c, memberShareD c (lmOf d) d (distPs d) (distCtxs d) boot i`;
- orchestrator `j`: `orchAt d j`, its workload's `wlShare w eps ns` (`client/Shares.lean`) at the members' client
  addresses `eps` and its client machines `ns`;
- client machine `n`: `nodeAt d n`, its `wlNodeShare w (W64 c) a eps` (rotated by `c` inside its arms).
In order (§27.2): the cluster (`clusterStartDC` at `lmOf d` and `cretOf d`), the persistent client facts
(`membersAt`, every member's `leaseMember`, `leaseMembers_of`; the cluster's KV invariant, `kvInv_of_clusterFacts`),
then by the deployment's class (`class_authOff`):
- E, Ls: the lease workloads' shares only (`lease_arm`); (#90) in Ls the KV half in the clients' invariant
  (`kvHalfInv`), the granting workloads' lease right;
- S, kv: M1's `kv_start` over `kvSys_boot` (the store `kvRG kvAll (kvSys γk) kvEop` at the boot state); the client
  machines' `kvNodePre kvAll`;
- S, watch: `watch_start` (the KV half whole, `σ₀.changes = [[]]` at the boot state, `bootSt_facts`; the
  writers' slot map with one call each, `mapCtx_alloc`, every client machine's address set to the writer service);
  the client machines' `writerNodePre`;
- S, cache: `cache_start` (kv-style: the store of the writers' inputs `cacheG`, over the cache's extension
  `cacheT γc` of the KV state at a change list `γc` it allocates at the boot state's changes `[[]]`,
  `bootSt_cache`; with the cache's pending writes `pendH_alloc`); the client machines'
  `∃ γc, kvNodePreT cacheG (cacheT γc)`;
- Locks, Recipes or Leasing share the KV half with health. Only the selected writer gets the right to update it.
- P: `pfx_start` (`kvPfx_alloc` over `pg/`, `du/`, `cw/` with compact's discipline `cwOk`; putget's and durable's
  `kvPfxShare`, compact's `compactShare` once the cluster's retention is `1`, `cretOf_compact`; the later workloads' prefixes `mi/`, `nm/svc/` and `st/` likewise, `pRes`).
The workloads' exclusive shares go to the orchestrators by kind (`distribute`: the kinds are distinct,
`kinds_nodup`); every other workload of a class is a lease workload, whose share is persistent.

The pure premises of the client machines' shares that are not the deployment's (`Nonempty (WEnv GF)`, `EtcdError` an
`errors.As` target) are hypotheses: the linking module has them (M1's `etcdKvBootNC_holds`).

No axiom, no `sorry`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ExpiryCap
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DeploymentClass
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Shares
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.HealthRevStore
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.MembersStart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsStart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.ClusterStartClock

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net client
open etcd_dist.view etcd_dist_client etcd_txnlin
open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
open github_com.mit_pdos.etcd_grove.examples.lib.remote

/-! ## Lists (pure) -/

section pure
variable [GooseExts]

theorem cls_mem_zipIdx_fst {α : Type} : ∀ (l : List α) (s : Nat) (q : α × Nat), q ∈ l.zipIdx s → q.1 ∈ l
  | [], _, _, h => by simp [List.zipIdx] at h
  | a :: l, s, q, h => by
    simp only [List.zipIdx, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (cls_mem_zipIdx_fst l (s + 1) q h)

/-- No client machine when every node list is empty. -/
theorem nodeList_nil {d : Deployment} (h : ∀ ns ∈ d.nodes, ns = []) : d.nodeList = [] := by
  unfold Deployment.nodeList
  rw [List.flatMap_eq_nil_iff]
  intro p hp
  obtain ⟨a, b⟩ := p
  have hb : b = [] := h b (List.of_mem_zip hp).2
  subst hb
  rfl

/-- **A sole writer's client machines** (class S): every client machine is one of the sole writer's. -/
theorem nodeList_sole {d : Deployment} {j : Nat} {s : Workload} {ns : List GoString}
    (hj : d.workloads[j]? = some s) (hns : d.nodes[j]? = some ns)
    (hoth : ∀ (j' : Nat) (ns' : List GoString), d.nodes[j']? = some ns' → j' ≠ j → ns' = [])
    {n : Nat} {w : Workload} {c : Nat} {a : GoString} (hn : d.nodeList[n]? = some (w, c, a)) :
    w = s ∧ a ∈ ns := by
  have hm := List.mem_of_getElem? hn
  unfold Deployment.nodeList at hm
  obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hm
  obtain ⟨q, hq, he⟩ := List.mem_map.1 hq
  simp only [Prod.mk.injEq] at he
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
  obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hi
  by_cases hij : i = j
  · subst hij
    rw [hj] at h1
    rw [hns] at h2
    have e1 : s = p.1 := Option.some.inj h1
    have e2 : ns = p.2 := Option.some.inj h2
    refine ⟨he.1.symm.trans e1.symm, ?_⟩
    rw [← he.2.2, e2]
    exact cls_mem_zipIdx_fst _ _ _ hq
  · have h0 := hoth i p.2 h2 hij
    rw [h0] at hq
    simp at hq

/-- **The boot state's KV**: no key-value, one revision of no change (`σ₀.changes = [[]]`), revision `1`. -/
theorem bootSt_facts (γk : KVNames) (hlog : γk.log0 = [[], []]) (ps : List w64) (bl : List EntryM)
    (hb : srvBootLogOk ps bl) :
    (kvModelSt γk (bootEntries bl)).kvs = [] ∧ (kvModelSt γk (bootEntries bl)).changes = [[]] ∧
      (kvModelSt γk (bootEntries bl)).rev = 1 := by
  have h : kvModel γk (bootEntries bl) = [[], []] := by
    rw [kvModel_bootE _ ps bl hb, hlog]
  unfold kvModelSt
  rw [h]
  refine ⟨?_, rfl, ?_⟩
  · rw [kvStateOf_kvs]; rfl
  · rw [kvStateOf_rev]; rfl

/-- **The boot state is built from its log**, with no lease (the clients' adapter's start). -/
theorem bootSt_kmOk (γk : KVNames) (hlog : γk.log0 = [[], []]) (ps : List w64) (bl : List EntryM)
    (hb : srvBootLogOk ps bl) : client.KMStateOk (kvModelSt γk (bootEntries bl)) := by
  have h : kvModel γk (bootEntries bl) = [[], []] := by
    rw [kvModel_bootE _ ps bl hb, hlog]
  have hl : (kvModelSt γk (bootEntries bl)).leases = [] := congrArg Prod.snd (kvFold_boot γk ps bl hb)
  have e : kvModelSt γk (bootEntries bl) = kvStateOf [[], []] := by
    have e' : kvModelSt γk (bootEntries bl) =
        kvStateOf (kvModel γk (bootEntries bl)) (kvModelSt γk (bootEntries bl)).leases := rfl
    rw [e', h, hl]
  rw [e]
  exact client.kmStateOk_of _ rfl

/-- **The boot state's pinned fields** (the cache's `BootForm`) and its model state (`gSt0`). -/
theorem bootSt_cache (γk : KVNames) (hlog : γk.log0 = [[], []]) (ps : List w64) (bl : List EntryM)
    (hb : srvBootLogOk ps bl) :
    BootForm (kvModelSt γk (bootEntries bl)) ∧ gstOf (kvModelSt γk (bootEntries bl)) = gSt0 ∧
      (kvModelSt γk (bootEntries bl)).leases = [] := by
  have h : kvModel γk (bootEntries bl) = [[], []] := by
    rw [kvModel_bootE _ ps bl hb, hlog]
  refine ⟨⟨?_, ?_⟩, ?_, congrArg Prod.snd (kvFold_boot γk ps bl hb)⟩
  · unfold kvModelSt; exact kvStateOf_compacted _
  · unfold kvModelSt kvStateOf; rw [h]; rfl
  · unfold kvModelSt gstOf gSt0
    rw [h, kvStateOf_kvs, kvStateOf_rev]
    rfl

/-- A list of one empty revision: its revisions are empty. -/
theorem changesPut_boot (σ : KVState) (h : σ.changes = [[]]) : ChangesPut σ := by
  have hl : ∀ l : List (List mvcc.Change), l = [[]] → ∀ i (hi : i < l.length), l[i] = [] := by
    rintro l rfl i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi
    rfl
  exact fun i hi => Or.inl (hl _ h i hi)

/-- The shared KV's disciplines (F5): compact's (`cwOk`) at `cw/`, naming's (`nmChOk`) at `nm/svc/`, none elsewhere. -/
def pfxOk (p : GoString) : mvcc.Change → Prop :=
  if p = compactPfx then cwOk else if p = nmDir then nmChOk else fun _ => True

/-- **The boot state has no store and no compaction** (naming's start, `nmStart`). -/
theorem bootSt_nmStart (γk : KVNames) (hlog : γk.log0 = [[], []]) (ps : List w64) (bl : List EntryM)
    (hb : srvBootLogOk ps bl) : nmStart (kvModelSt γk (bootEntries bl)) := by
  have h : kvModel γk (bootEntries bl) = [[], []] := by
    rw [kvModel_bootE _ ps bl hb, hlog]
  unfold kvModelSt
  rw [h]
  exact ⟨rfl, (kvs_storeOf _ (mvcc.stateAt_sorted _ 0)).trans rfl, fun cs hcs => by simpa using (show cs ∈ [[]] from hcs)⟩

end pure

/-! ## The shares of the start -/

section shares
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext] [GoLocalContext] [sem : go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] [go_etcd_io.raft.v3.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [ρ : RemoteGS]

/-- **Orchestrator `j`'s share**: its workload's `wlShareH` at the members' client and health addresses and its client
machines (`orchShareF d (W64 j)` for `j < 2 ^ 63`). -/
def orchAt (d : Deployment) (j : Nat) : IProp GF :=
  match d.workloads[j]?, d.nodes[j]? with
  | some w, some ns => wlShareH (Gg := Gg) w (d.members.map Member.client) (d.members.map Member.health)
        (d.members.map Member.mayStop) ns
  | _, _ => iprop(True)

/-- **Client machine `n`'s share**: its `wlNodeShare` at its index `c` in its workload, its address, and the
members' client addresses (`nodeShareF d (W64 n)` for `n < 2 ^ 63`). -/
def nodeAt (d : Deployment) (n : Nat) : IProp GF :=
  match d.nodeList[n]? with
  | some (w, c, a) => wlNodeShare (Gg := Gg) w (W64 c) a (d.members.map Member.client)
  | none => iprop(True)

/-- **Every machine's share of the start** (see the file header), in `machines`' order: the members, then the
orchestrators, then the client machines. -/
def startShares (d : Deployment) (boot : List LogEntry) (i : Nat) : IProp GF :=
  if i < d.members.length then
    iprop(∃ c : ClusterNames, authExpiryCap d.cfg.auth c.γk ∗ memberShareD (G := Gg) c (lmOf d) d (distPs d) (distCtxs d) boot i)
  else if i < d.members.length + d.workloads.length then orchAt (Gg := Gg) d (i - d.members.length)
  else nodeAt (Gg := Gg) d (i - d.members.length - d.workloads.length)

theorem orchAt_eq {d : Deployment} {j : Nat} {w : Workload} {ns : List GoString}
    (hw : d.workloads[j]? = some w) (hns : d.nodes[j]? = some ns) :
    orchAt (Gg := Gg) d j =
      wlShareH (Gg := Gg) w (d.members.map Member.client) (d.members.map Member.health)
        (d.members.map Member.mayStop) ns := by
  unfold orchAt; rw [hw, hns]

theorem nodeAt_eq {d : Deployment} {n : Nat} {w : Workload} {c : Nat} {a : GoString}
    (hn : d.nodeList[n]? = some (w, c, a)) :
    nodeAt (Gg := Gg) d n = wlNodeShare (Gg := Gg) w (W64 c) a (d.members.map Member.client) := by
  unfold nodeAt; rw [hn]

theorem W64_nat_bounds (j : Nat) (hj : j < 2 ^ 63) : 0 ≤ sint.Z (W64 (j : Int)) ∧ sint.nat (W64 (j : Int)) = j := by
  have h : sint.Z (W64 (j : Int)) = (j : Int) := by word
  refine ⟨by omega, ?_⟩
  first | (unfold sint.nat; rw [h]; simp) | word

/-- **Orchestrator `j`'s share is the dispatch's** (`orchShareF` at the Go index `W64 j`). -/
theorem orchShareF_at (d : Deployment) (j : Nat) (hj : j < 2 ^ 63) :
    orchShareF (Gg := Gg) d (W64 (j : Int)) = orchAt (Gg := Gg) d j := by
  obtain ⟨h0, hn⟩ := W64_nat_bounds j hj
  unfold orchShareF orchAt
  rw [if_pos h0, hn]
  rcases d.workloads[j]? with _ | w <;> rcases d.nodes[j]? with _ | ns <;> rfl

/-- **Client machine `n`'s share is the dispatch's** (`nodeShareF` at the Go index `W64 n`). -/
theorem nodeShareF_at (d : Deployment) (n : Nat) (hn : n < 2 ^ 63) :
    nodeShareF (Gg := Gg) d (W64 (n : Int)) = nodeAt (Gg := Gg) d n := by
  obtain ⟨h0, hn'⟩ := W64_nat_bounds n hn
  unfold nodeShareF nodeAt
  rw [if_pos h0, hn']
  rcases d.nodeList[n]? with _ | ⟨w, c, a⟩ <;> rfl

theorem startShares_member {d : Deployment} {boot : List LogEntry} {i : Nat} (h : i < d.members.length) :
    startShares (Gg := Gg) d boot i =
      iprop(∃ c : ClusterNames, authExpiryCap d.cfg.auth c.γk ∗ memberShareD (G := Gg) c (lmOf d) d (distPs d) (distCtxs d) boot i) := by
  unfold startShares; rw [if_pos h]

theorem startShares_orch {d : Deployment} {boot : List LogEntry} {j : Nat} (h : j < d.workloads.length) :
    startShares (Gg := Gg) d boot (d.members.length + j) = orchAt (Gg := Gg) d j := by
  unfold startShares
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem startShares_node {d : Deployment} {boot : List LogEntry} (n : Nat) :
    startShares (Gg := Gg) d boot (d.members.length + d.workloads.length + n) = nodeAt (Gg := Gg) d n := by
  unfold startShares
  rw [if_neg (by omega), if_neg (by omega),
    show d.members.length + d.workloads.length + n - d.members.length - d.workloads.length = n by omega]

/-- Workload `j`'s orchestrator share, with its client machines. -/
theorem startShares_orch' {d : Deployment} (Hd : d.WellFormed) {boot : List LogEntry} {j : Nat} {w : Workload}
    (hw : d.workloads[j]? = some w) : ∃ ns, d.nodes[j]? = some ns ∧
      startShares (Gg := Gg) d boot (d.members.length + j) =
        wlShareH (Gg := Gg) w (d.members.map Member.client) (d.members.map Member.health)
        (d.members.map Member.mayStop) ns := by
  have hj : j < d.workloads.length := (List.getElem?_eq_some_iff.1 hw).1
  have hjn : j < d.nodes.length := by rw [wellFormed_nodes_length Hd]; exact hj
  refine ⟨d.nodes[j], List.getElem?_eq_getElem hjn, ?_⟩
  rw [startShares_orch hj, orchAt_eq hw (List.getElem?_eq_getElem hjn)]

end shares

/-! ## The start's pieces -/

section start
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext] [GoLocalContext] [sem : go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] [go_etcd_io.raft.v3.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The workloads' shares, by kind** (pure in the logic): with distinct kinds, the exclusive resources `R k`
of the kinds `K` (distinct) go to the workloads of those kinds, a persistent `P` to the others. -/
theorem distribute {A : Type} (key : A → w64) (R : w64 → IProp GF) (P : IProp GF) [Persistent P] :
    ∀ (l : List A) (K : List w64) (F : Nat → A → IProp GF), K.Nodup → (l.map key).Nodup →
      (∀ k x, l[k]? = some x → key x ∈ K → R (key x) ⊢ F k x) →
      (∀ k x, l[k]? = some x → key x ∉ K → P ⊢ F k x) →
      P ∗ ([∗list] k ∈ K, R k) ⊢ [∗list] k ↦ x ∈ l, F k x
  | [], _, _, _, _, _, _ => by
    iintro ⟨-, -⟩
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | x :: l, K, F, hK, hl, h1, h2 => by
    simp only [List.map_cons] at hl
    obtain ⟨hxl, hl'⟩ := List.nodup_cons.1 hl
    have hne : ∀ k y, l[k]? = some y → key y ≠ key x := fun k y hy e =>
      hxl (e ▸ List.mem_map_of_mem (List.mem_of_getElem? hy))
    by_cases hx : key x ∈ K
    · have hp : K.Perm (key x :: K.erase (key x)) := List.perm_cons_erase hx
      have IH := distribute key R P l (K.erase (key x)) (fun k y => F (k + 1) y) (hK.erase _) hl'
        (fun k y hy hyK => h1 (k + 1) y hy (List.mem_of_mem_erase hyK))
        (fun k y hy hyK => h2 (k + 1) y hy (fun hyK' => hyK ((hK.mem_erase_iff).2 ⟨hne k y hy, hyK'⟩)))
      iintro ⟨#HP, HK⟩
      ihave HK := (BigSepL.bigSepL_perm hp).1 $$ HK
      icases BigSepL.bigSepL_cons.1 $$ HK with ⟨Hx, HK⟩
      iapply BigSepL.bigSepL_cons.2
      isplitl [Hx]
      · iapply (h1 0 x rfl hx)
        iexact Hx
      · iapply IH
        isplitr
        · iexact HP
        · iexact HK
    · have IH := distribute key R P l K (fun k y => F (k + 1) y) hK hl'
        (fun k y hy hyK => h1 (k + 1) y hy hyK) (fun k y hy hyK => h2 (k + 1) y hy hyK)
      iintro ⟨#HP, HK⟩
      iapply BigSepL.bigSepL_cons.2
      isplitr
      · iapply (h2 0 x rfl hx)
        iexact HP
      · iapply IH
        isplitr
        · iexact HP
        · iexact HK

/-- A big separating conjunction indexed only by position, over a list of the same length. -/
theorem cls_bigSepL_idx {A B : Type _} :
    ∀ (Φ : Nat → IProp GF) (l : List A) (l' : List B), l.length = l'.length →
      ([∗list] i ↦ _x ∈ l, Φ i) ⊢ [∗list] i ↦ _y ∈ l', Φ i
  | _, [], [], _ => by
    iintro -
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | Φ, _ :: l, _ :: l', h => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H0, H⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [H0]
    · iexact H0
    iapply (cls_bigSepL_idx (fun i => Φ (i + 1)) l l' (by simpa using h))
    iexact H
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h

theorem slots_members (d : Deployment) (c : ClusterNames) :
    ([∗list] id ∈ d.ids, lease.lessorSlot (GF := GF) (c.ls id)) ⊢
      [∗list] m ∈ d.members, lease.lessorSlot (GF := GF) (c.ls (memberId (go!"http://" ++ m.peer) d.token)) := by
  rw [show d.ids = d.members.map (fun m => memberId (go!"http://" ++ m.peer) d.token) from rfl,
    BigSepL.bigSepL_map] <;> exact .rfl

/-- **Every member's `leaseMember`** (persistent; §27.2 step 3): its client address valid, serving the member at
the view, whose lessor name has its slot. -/
theorem leaseMembers_of (d : Deployment) (Hd : d.WellFormed) (c : ClusterNames) (on : Bool := false) :
    clientSvcFacts (G := Gg) (cmsD d) (c.view on) ∗ ([∗list] id ∈ d.ids, lease.lessorSlot (GF := GF) (c.ls id)) ⊢
      [∗list] a ∈ d.members.map Member.client, leaseMember (Gg := Gg) (c.view on) a := by
  rw [BigSepL.bigSepL_map]
  iintro ⟨#Hcs, #Hsl⟩
  ihave #Hcs := clientSvc_members (G := Gg) d (c.view on) $$ Hcs
  ihave #Hsl := slots_members (GF := GF) d c $$ Hsl
  ihave #H : [∗list] m ∈ d.members,
      (etcdAddrAt (GF := GF) m.client (c.view on) (memberId (go!"http://" ++ m.peer) d.token) ∗
        lease.lessorSlot (GF := GF) (c.ls (memberId (go!"http://" ++ m.peer) d.token))) $$ []
  · iapply BigSepL.bigSepL_sep_eqv.2
    isplitl []
    · iexact Hcs
    · iexact Hsl
  iapply (BigSepL.bigSepL_impl (Ψ := fun (_ : Nat) (m : Member) => leaseMember (Gg := Gg) (c.view on) m.client)) $$ H
  imodintro
  iintro %k %m %hk ⟨#Ha, #Hs⟩
  iunfold leaseMember
  isplitr
  · ipureintro
    apply Hd.addrs.2
    simp only [Deployment.addrs]
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, List.mem_of_getElem? hk, by simp⟩)
  iexists memberId (go!"http://" ++ m.peer) d.token
  rw [show (c.view on).ls = c.ls from rfl]
  isplitl []
  · iapply callerAddrAt_of_addr $$ Ha
  · iexact Hs

/-- **A lease workload's share** (kinds 7-9), from every member's `leaseMember` at a view with the lease mode its
kind needs, injective lessor names and auth off, and (#90, ledger 2026-12-08) for a granting kind (8, 9) the client's
lease right at the view's KV names. -/
theorem lease_arm [ρ : RemoteGS] {w : Workload} {eps ns : List GoString} (Γ : DistView)
    (hk : w.kind = W64 7 ∨ w.kind = W64 8 ∨ w.kind = W64 9)
    (h8 : w.kind = W64 8 → Γ.kv.lm = .revocable) (h9 : w.kind = W64 9 → Γ.kv.lm = .revocable)
    (hinj : ∀ a b : w64, Γ.ls a = Γ.ls b → a = b) (hauth : Γ.auth = false) :
    ([∗list] a ∈ eps, leaseMember (Gg := Gg) Γ a) ∗
      □ (⌜w.kind = W64 8 ∨ w.kind = W64 9⌝ → kvLeaseRight Γ.kv) ⊢ wlShare (Gg := Gg) w eps ns := by
  rcases hk with h | h | h
  · rw [wlShare_leaseRead h]
    unfold leaseShare
    iintro ⟨#H, -⟩
    iexists Γ
    isplitr
    · ipureintro; exact ⟨hauth, trivial⟩
    · iexact H
  · rw [wlShare_leaseCatchup h]
    unfold leaseGrantShare
    iintro ⟨#H, #HR⟩
    iexists Γ
    isplitr
    · ipureintro; exact ⟨hauth, h8 h, hinj⟩
    isplitr
    · iapply HR; ipureintro; exact Or.inl h
    · iexact H
  · rw [wlShare_leaseExpiry h]
    unfold leaseGrantShare
    iintro ⟨#H, #HR⟩
    iexists Γ
    isplitr
    · ipureintro; exact ⟨hauth, h9 h, hinj⟩
    isplitr
    · iapply HR; ipureintro; exact Or.inr h
    · iexact H

theorem budUnits_one [ρ : RemoteGS] (a : GoString) : budUnits (Gg := Gg) a 1 ⊢ budUnit (Gg := Gg) a := by
  show iprop(budUnit (Gg := Gg) a ∗ budUnits (Gg := Gg) a 0) ⊢ _
  iintro ⟨H, -⟩
  iexact H

/-- **The watch (or cache) workload's start** (§24.3, §29.4): the KV half whole at a state with no change after
the boot's, the writers' slot map with one call per writer machine, and every writer machine's address set to the
writer service at the view: the health workload's read update, the orchestrator's `watchShare writersShare eps ns`, every writer address's `svcAddr`. -/
theorem watch_start (Γ : DistView) (σ₀ : KVState) (hσ : σ₀.changes = [[]] ∧ client.KMStateOk σ₀) (hauth : Γ.auth = false)
    (eps ns : List GoString) (hnd : ns.Nodup) :
    ⊢ regCtx (Gg := Gg) -∗ ([∗list] a ∈ ns, addrUnset (Gg := Gg) a) -∗ membersAt (Gg := Gg) eps Γ -∗
      etcdKV (GF := GF) Γ.kv σ₀ ={⊤}=∗
      ∃ ρ : RemoteGS, healthRevUpd Γ.kv ∗ watchShare (Gg := Gg) (writersShare (Gg := Gg) (ρ := ρ)) eps ns ∗
        [∗list] a ∈ ns, svcAddr (Gg := Gg) (ρ := ρ) (writerSvcG (Gg := Gg) Γ) a := by
  iintro #Hreg Hs #Hm Hkv
  imod mapCtx_alloc (Gg := Gg) (I := WN × List etcdstart.wkv) ⊤ ns 1 hnd with ⟨%ρ, -, #Hmc, Hu⟩
  imod addrs_set_proto (Gg := Gg) ⊤ (fun a => reqP (Gg := Gg) (ρ := ρ) (writerSvcG (Gg := Gg) Γ) a)
      (fun _ => repP (Gg := Gg) (ρ := ρ) (writerSvcG (Gg := Gg) Γ)) ns $$ Hreg Hs with #Ha
  imod (kvHalfAt_alloc Γ.kv σ₀ ⊤) $$ Hkv with ⟨%γs, #Hhalf, Hkv⟩
  imodintro
  iexists ρ
  isplitr
  · iapply healthRevUpd_of_half Γ.kv γs; iexact Hhalf
  isplitl [Hkv Hu]
  · iunfold watchShare
    iexists Γ, σ₀
    isplitr
    · ipureintro; exact hσ
    isplitr
    · ipureintro; exact hauth
    isplitr
    · iexact Hm
    isplitl [Hkv]
    · iexists γs; iframe Hhalf Hkv
    iunfold writersShare
    isplitr
    · iexact Hmc
    iapply BigSepL.bigSepL_sep_eqv.2
    isplitr
    · unfold svcAddr; iexact Ha
    · iapply (BigSepL.bigSepL_mono (Φ := fun _ a => budUnits (Gg := Gg) (ρ := ρ) a 1)
        (fun _ => budUnits_one (Gg := Gg) (ρ := ρ) _)) $$ Hu
  · unfold svcAddr; iexact Ha

/-- **The cache workload's start** (#84, kv-style): from the registry, the writer machines' addresses `ns` unset,
the members at the endpoints `eps` and the cluster's KV at a state `σ₀` of one empty revision, nothing compacted,
the boot's base (`BootForm`), at the model's start (`gSt0`): a change list `γc` at `σ₀`'s changes (`[[]]`), the store
of the writers' inputs over the cache's extension `cacheT γc` at the model's start, the slot map with
`nops · readTries` calls per writer machine (`mapCtx_alloc`), the cache's pending writes with their call slots
(`pendH_alloc` at `cacheSlots (2 · len(ns)) nops`), and every writer machine's address set to serve the store: the
orchestrator's `cacheShare eps ns nops`, every writer address's `remoteAddr`. -/
theorem cache_start (Γ : DistView) (hauth : Γ.auth = false) (σ₀ : KVState)
    (hσ : σ₀.changes = [[]] ∧ BootForm σ₀ ∧ gstOf σ₀ = gSt0 ∧ σ₀.leases = []) (eps ns : List GoString)
    (nops : w64)
    (hnd : ns.Nodup) (hrb : receiptBound GF ≤ 2 ^ 63) :
    ⊢ regCtx (Gg := Gg) -∗ ([∗list] a ∈ ns, addrUnset (Gg := Gg) a) -∗ membersAt (Gg := Gg) eps Γ -∗
      etcdKV (GF := GF) Γ.kv σ₀ ={⊤}=∗
      ∃ (ρ : RemoteGS) (γc : GName), healthRevUpd Γ.kv ∗ cacheShare (Gg := Gg) (ρ := ρ) eps ns nops ∗
        [∗list] a ∈ ns,
          remoteAddr (Gg := Gg) (ρ := ρ) (kvRG (GF := GF) cacheG (kvSysT (Gg := Gg) Γ.kv (cacheT γc)) kvEop) a := by
  obtain ⟨hch, hbf, hgst, hl0⟩ := hσ
  iintro #Hreg Hs #Hm Hkv
  imod (mono_list_own_alloc (GF := GF) ([[]] : List (List mvcc.Change))) with ⟨%γc, Ha, #Hlb⟩
  let γkm : client.KMNames := ⟨Γ.kv, γc, γc, fun _ => True⟩
  ihave Hsys : iprop(kvSysT (Gg := Gg) Γ.kv (cacheT γc) gSt0 ∗ ⌜kvGood gSt0⌝) $$ [Hkv Ha]
  · isplitl
    · iunfold kvSysT
      iexists σ₀
      iframe Hkv
      isplitl
      · iunfold cacheT
        rw [hch]
        iframe Ha
        ipureintro
        refine ⟨changesPut_boot σ₀ hch, hbf, ?_⟩
        rw [hbf.rev, hch]
        first | decide | simp
      · ipureintro; exact ⟨hgst, hl0, leaseZ_of_gst0 σ₀ hgst⟩
    · ipureintro
      exact ⟨⟨List.Pairwise.nil, fun e he => by cases he⟩, fun e he => by cases he⟩
  imod mapCtx_alloc (Gg := Gg) (I := VIn cacheG) ⊤ ns (sint.nat nops * readTries) hnd with ⟨%ρ, -, #Hmc, Hu⟩
  have hal : ⊢ iprop(kvSysT (Gg := Gg) Γ.kv (cacheT γc) gSt0 ∗ ⌜kvGood gSt0⌝) -∗
      monoListLbOwn (GF := GF) γc ([[]] : List (List mvcc.Change)) ={⊤}=∗
      ∃ γ : PendHNames, pendCtxH (Gg := Gg) γkm γ ∗ pendLibH (Gg := Gg) γ tSeq.init ∗
        slotsCtx (Gg := Gg) γ (cacheSlots (2 * ns.length) (sint.nat nops)) ∗
        [∗list] k ∈ cacheSlots (2 * ns.length) (sint.nat nops), slotTok (Gg := Gg) γ k.1 k.2 :=
    pendH_alloc (Gg := Gg) γkm (cacheSlots (2 * ns.length) (sint.nat nops)) (cacheSlots_nodup _ _)
  imod hal $$ Hsys Hlb with ⟨%γ, #Hp, Hl, #Hsl, Ht⟩
  imod addrs_set_proto (Gg := Gg) ⊤
      (fun a => reqP (Gg := Gg) (ρ := ρ) (kvRG (GF := GF) cacheG (kvSysT (Gg := Gg) Γ.kv (cacheT γc)) kvEop).svc a)
      (fun _ => repP (Gg := Gg) (ρ := ρ) (kvRG (GF := GF) cacheG (kvSysT (Gg := Gg) Γ.kv (cacheT γc)) kvEop).svc)
      ns $$ Hreg Hs with #Ha
  imodintro
  iexists ρ, γc
  isplitr
  · iapply healthRevUpd_of_pendCtxH γkm γ; iexact Hp
  isplitl [Hl Ht Hu]
  · iunfold cacheShare
    iexists Γ, γkm, γ
    isplitr
    · ipureintro; exact ⟨hauth, rfl, hrb⟩
    isplitr
    · iexact Hm
    isplitr
    · iexact Hlb
    isplitr
    · iexact Hmc
    isplitr
    · iexact Hp
    isplitl [Hl]
    · iexact Hl
    isplitr
    · iexact Hsl
    isplitl [Ht]
    · iexact Ht
    iapply BigSepL.bigSepL_sep_eqv.2
    isplitr
    · unfold remoteAddr svcAddr; iexact Ha
    · iexact Hu
  · unfold remoteAddr svcAddr; iexact Ha

/-- **The shared KV's resources at a kind** (class P): putget's `kvPfxShare pg/` (kind 4), durable's
`kvPfxShare du/` (kind 10), compact's `compactShare` once the cluster's retention is `1` (kind 3), mirror's `mirrorShare`
(kind 16), naming's `namingShare` (kind 15), stm's `stmShare` (kind 20), kube's `kubeShare` (kind 22). -/
def pRes [ρ : RemoteGS] (eps : List GoString) (Γ : DistView) (k : w64) : IProp GF :=
  if k = W64 4 then kvPfxShare (Gg := Gg) putgetPfx eps
  else if k = W64 10 then kvPfxShare (Gg := Gg) durablePfx eps
  else if k = W64 3 then iprop(⌜Γ.kv.cret = 1⌝ -∗ compactShare (Gg := Gg) eps)
  else if k = W64 16 then mirrorShare (Gg := Gg) eps
  else if k = W64 22 then kubeShare (Gg := Gg) eps
  else if k = W64 15 then namingShare (Gg := Gg) eps
  else if k = W64 20 then stmShare (Gg := Gg) eps
  else iprop(True)

theorem pRes_4 [ρ : RemoteGS] (eps : List GoString) (Γ : DistView) :
    pRes (Gg := Gg) eps Γ (W64 4) = kvPfxShare (Gg := Gg) putgetPfx eps := by
  unfold pRes; rw [if_pos rfl]

theorem pRes_10 [ρ : RemoteGS] (eps : List GoString) (Γ : DistView) :
    pRes (Gg := Gg) eps Γ (W64 10) = kvPfxShare (Gg := Gg) durablePfx eps := by
  unfold pRes; rw [if_neg (by decide), if_pos rfl]

theorem pRes_3 [ρ : RemoteGS] (eps : List GoString) (Γ : DistView) :
    pRes (Gg := Gg) eps Γ (W64 3) = iprop(⌜Γ.kv.cret = 1⌝ -∗ compactShare (Gg := Gg) eps) := by
  unfold pRes; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]

theorem pRes_16 [ρ : RemoteGS] (eps : List GoString) (Γ : DistView) :
    pRes (Gg := Gg) eps Γ (W64 16) = mirrorShare (Gg := Gg) eps := by
  unfold pRes; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]

theorem pRes_22 [ρ : RemoteGS] (eps : List GoString) (Γ : DistView) :
    pRes (Gg := Gg) eps Γ (W64 22) = kubeShare (Gg := Gg) eps := by
  unfold pRes
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]

theorem pRes_15 [ρ : RemoteGS] (eps : List GoString) (Γ : DistView) :
    pRes (Gg := Gg) eps Γ (W64 15) = namingShare (Gg := Gg) eps := by
  unfold pRes
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]

theorem pRes_20 [ρ : RemoteGS] (eps : List GoString) (Γ : DistView) :
    pRes (Gg := Gg) eps Γ (W64 20) = stmShare (Gg := Gg) eps := by
  unfold pRes
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]

/-- **The shared KV's start** (class P; §23.4, §26.4): from the KV half at a state with no key-value and no
change, `kvPfx_allocV` over `pg/`, `du/`, `cw/` (compact's discipline `cwOk`), `mi/`, `st/`, `op/` and, with its history,
`nm/svc/` (naming's `nmChOk`), and the members' facts and the KV invariant for compact, naming and stm: the resources of
the kinds 4, 10, 3, 16, 15, 20, 22 (`pRes`). -/
theorem pfx_start [ρ : RemoteGS] (Γ : DistView) (σ₀ : KVState) (h0 : σ₀.kvs = []) (hc0 : σ₀.changes = [[]])
    (hrev : 1 ≤ σ₀.rev) (hnm : nmStart σ₀) (hlog0 : 1 < Γ.kv.log0.length) (γr : ServerRaftNames) (hauth : Γ.auth = false) (eps : List GoString) :
    ⊢ membersAt (Gg := Gg) eps Γ -∗ kvInv (GF := GF) γr Γ.kv -∗ etcdKV (GF := GF) Γ.kv σ₀ ={⊤}=∗
      healthRevUpd Γ.kv ∗
      [∗list] k ∈ [W64 4, W64 10, W64 3, W64 16, W64 22, W64 15, W64 20], pRes (Gg := Gg) eps Γ k := by
  iintro #Hm #Hi Hkv
  imod (kvPfx_allocV (GF := GF) Γ.kv σ₀ h0 (fun cs h => by rw [hc0] at h; simpa using h)
      [go!"pg/", go!"du/", go!"cw/", go!"mi/", go!"st/", go!"op/"] [go!"nm/svc/"] pfxs_apart pfxOk ⊤) $$ Hkv
    with ⟨%γh, %γs, %γs', %hl2, #Hlb, H, H'⟩
  obtain ⟨hl, hl'⟩ := hl2
  rcases γs with _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | ⟨g4, _ | ⟨g7, _ | ⟨g8, _ | ⟨g9, γs⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hl; done)
  rcases γs' with _ | ⟨g5, _ | ⟨g6, γs'⟩⟩ <;> try (simp at hl'; done)
  simp only [List.zip_cons_cons, List.zip_nil_right]
  icases BigSepL.bigSepL_cons.1 $$ H' with ⟨⟨#H5, G5⟩, -⟩
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨#H1, G1⟩, H⟩
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨#H2, G2⟩, H⟩
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨#H3, G3⟩, H⟩
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨#H4, G4⟩, H⟩
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨#H7, G7⟩, H⟩
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨#H8, G8⟩, -⟩
  have hok : ∀ p, p ≠ compactPfx → p ≠ nmDir → ∀ c, pfxOk p c := fun p hp hp' c => by
    unfold pfxOk; rw [if_neg hp, if_neg hp']; trivial
  imodintro
  isplitr
  · iapply healthRevUpd_of_pfx Γ.kv go!"pg/" g1 _ γh σ₀; iexact H1
  iapply BigSepL.bigSepL_cons.2
  isplitl [G1]
  · rw [pRes_4]
    iunfold kvPfxShare
    iexists Γ, g1
    isplitr
    · ipureintro; exact hauth
    isplitr
    · iexact Hm
    isplitr
    · iapply (kvPfx_of_H (GF := GF) Γ.kv go!"pg/" g1 _ γh σ₀ (hok go!"pg/" (by decide) (by decide))) $$ H1
    · iexact G1
  iapply BigSepL.bigSepL_cons.2
  isplitl [G2]
  · rw [pRes_10]
    iunfold kvPfxShare
    iexists Γ, g2
    isplitr
    · ipureintro; exact hauth
    isplitr
    · iexact Hm
    isplitr
    · iapply (kvPfx_of_H (GF := GF) Γ.kv go!"du/" g2 _ γh σ₀ (hok go!"du/" (by decide) (by decide))) $$ H2
    · iexact G2
  iapply BigSepL.bigSepL_cons.2
  isplitl [G3]
  · rw [pRes_3]
    iintro %Hc
    iunfold compactShare
    iexists Γ, γr, g3, γh, σ₀
    isplitr
    · ipureintro; exact ⟨hauth, Hc, hrev⟩
    isplitr
    · iexact Hm
    isplitr
    · iexact Hi
    isplitr
    · iExactEq H3
      unfold pfxOk
      rw [if_pos rfl]
    · iexact G3
  iapply BigSepL.bigSepL_cons.2
  isplitl [G4]
  · rw [pRes_16]
    iunfold mirrorShare
    iexists Γ, g4, γh, σ₀
    isplitr
    · ipureintro; exact ⟨hauth, hrev⟩
    isplitr
    · iexact Hm
    isplitr
    · iExactEq H4
      rw [show pfxOk go!"mi/" = fun _ => True from (if_neg (by decide)).trans (if_neg (by decide))]
    · iexact G4
  iapply BigSepL.bigSepL_cons.2
  isplitl [G8]
  · rw [pRes_22]
    iunfold kubeShare
    iexists Γ, g8, γh, σ₀
    isplitr
    · ipureintro; exact ⟨hauth, hrev, h0⟩
    isplitr
    · iexact Hm
    isplitr
    · iExactEq H8
      rw [show pfxOk go!"op/" = fun _ => True from (if_neg (by decide)).trans (if_neg (by decide))]
    · iexact G8
  iapply BigSepL.bigSepL_cons.2
  isplitl [G5]
  · rw [pRes_15]
    iunfold namingShare
    iexists Γ, γr, g5, γh, σ₀
    isplitr
    · ipureintro; exact ⟨hauth, hnm⟩
    isplitr
    · iexact Hm
    isplitr
    · iexact Hi
    isplitr
    · iExactEq H5
      rw [show pfxOk go!"nm/svc/" = nmChOk from (if_neg (by decide)).trans (if_pos (by decide))]
      rfl
    isplitr
    · iapply (monoListLbOwn_le _ (List.nil_prefix)) $$ Hlb
    · iexact G5
  iapply BigSepL.bigSepL_cons.2
  isplitl [G7]
  · rw [pRes_20]
    iunfold stmShare
    iexists Γ, g7, γh, σ₀, γr
    isplitr
    · ipureintro; exact ⟨hauth, ⟨hnm.1, hnm.2.1, hrev⟩, hlog0⟩
    isplitr
    · iexact Hm
    isplitr
    · iexact Hi
    isplitr
    · iExactEq H7
      rw [show pfxOk go!"st/" = fun _ => True from (if_neg (by decide)).trans (if_neg (by decide))]
    · iexact G7
  iapply BigSepL.bigSepL_nil.2
  iempintro

/-- **The client machines' shares of a sole writer** (class S, persistent): from the members' facts `Q` and each
of the writer's client addresses' fact `X a`, every client machine's share. -/
theorem nodes_of_sole [ρ : RemoteGS] {d : Deployment} (boot : List LogEntry) {j : Nat} {s : Workload}
    {ns : List GoString} (hj : d.workloads[j]? = some s) (hns : d.nodes[j]? = some ns)
    (hoth : ∀ (j' : Nat) (ns' : List GoString), d.nodes[j']? = some ns' → j' ≠ j → ns' = [])
    (Q : IProp GF) (X : GoString → IProp GF)
    (hX : ∀ (c : Nat) (a : GoString), a ∈ ns →
      Q ∗ X a ⊢ wlNodeShare (Gg := Gg) s (W64 c) a (d.members.map Member.client)) :
    □ (Q ∗ [∗list] a ∈ ns, X a) ⊢
      [∗list] n ↦ _x ∈ d.nodeList, startShares (Gg := Gg) d boot (d.members.length + d.workloads.length + n) := by
  refine BigSepL.bigSepL_intro (fun n x hx => ?_)
  obtain ⟨w, c, a⟩ := x
  obtain ⟨hw, ha⟩ := nodeList_sole hj hns hoth hx
  subst hw
  rw [startShares_node, nodeAt_eq hx]
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
  iintro #⟨HQ, HX⟩
  iapply (hX c a ha)
  isplitl []
  · iexact HQ
  · iapply (BigSepL.bigSepL_lookup hi) $$ HX

/-- **The members' shares as the start's** (for any `ρ`). -/
theorem members_shares [ρ : RemoteGS] (d : Deployment) (boot : List LogEntry) (c : ClusterNames) :
    authExpiryCap d.cfg.auth c.γk ∗ ([∗list] i ↦ _m ∈ d.members, memberShareD (G := Gg) c (lmOf d) d (distPs d) (distCtxs d) boot i) ⊢
      [∗list] i ↦ _m ∈ d.members, startShares (Gg := Gg) d boot i := by
  iintro ⟨#Hcap, H⟩
  iapply (BigSepL.bigSepL_impl (Ψ := fun i _ => startShares (Gg := Gg) d boot i)) $$ H
  imodintro
  iintro %k %m %hk Hm
  rw [startShares_member (List.getElem?_eq_some_iff.1 hk).1]
  iexists c
  iframe Hcap Hm

/-- The Maintenance workload uses the same endpoints in each round. -/
def maintCalls (d : Deployment) : IProp GF :=
  iprop(□ (⌜∃ w ∈ d.workloads, w.kind = W64 11 ∨ w.kind = W64 14⌝ → maintShare (Gg := Gg) (d.members.map Member.client)))

instance maintCalls_persistent (d : Deployment) : Persistent (maintCalls (Gg := Gg) d) := by
  unfold maintCalls; infer_instance

/-- **What the health workload (kind 17) needs of the members' addresses**, at the KV `γk` (persistent; vacuous without
it): every member's client endpoint and health address at one floor, and the checks that never answer `503` there. -/
def healthCalls (d : Deployment) (γk : KVNames) : IProp GF :=
  iprop(□ (⌜∃ w ∈ d.workloads, w.kind = W64 17⌝ →
    ([∗list] ep;hep ∈ d.members.map Member.client;d.members.map Member.health, healthPeer (Gg := Gg) γk ep hep) ∗
    [∗list] hep;st ∈ d.members.map Member.health;d.members.map Member.mayStop, healthLocalAt (Gg := Gg) hep st))

instance healthCalls_persistent (d : Deployment) (γk : KVNames) : Persistent (healthCalls (Gg := Gg) d γk) := by
  unfold healthCalls; infer_instance

/-- **What the quota workload (kind 23) alone gets of the start**: the right to disarm the cluster's alarms, and every
member's Maintenance table at the cluster's names. Vacuous without it, so no other workload may disarm. -/
def quotaCalls (d : Deployment) (Γ : DistView) : IProp GF :=
  iprop(⌜∃ w ∈ d.workloads, w.kind = W64 23⌝ -∗
    disarmPend Γ.kv ∗ quotaRegs (Gg := Gg) Γ (d.members.map Member.client))

/-- Keep the registration of each KV node tied to the cluster's names for
    clients that also contact a forwarding service. All slots share one
    revision counter. Other workload kinds require no such registration. -/
def kvNodeRegs [ρ : RemoteGS] (d : Deployment) (γk : KVNames) : IProp GF :=
  iprop(∃ γr : GName, □ ∀ (n : Nat) (w : Workload) (i : Nat) (a : GoString),
    ⌜d.nodeList[n]? = some (w, i, a) ∧ w.kind = W64 0⌝ -∗
    remoteAddr (Gg := Gg) (kvRG (GF := GF) kvAll (kvSysNs (Gg := Gg) γk γr gstOfNs) kvEop) a)

private theorem kvNodeRegs_empty [ρ : RemoteGS] {d : Deployment} (γk : KVNames)
    (h : ∀ (n : Nat) (w : Workload) (i : Nat) (a : GoString),
      d.nodeList[n]? = some (w, i, a) → w.kind ≠ W64 0) :
    ⊢ kvNodeRegs (Gg := Gg) d γk := by
  unfold kvNodeRegs
  iexists (0 : GName)
  iintro !> %n %w %i %a %hw
  exact absurd hw.2 (h n w i a hw.1)

/-- **The stable machines' part of the full start** (`etcd_start` after `clusterStartDC`, for any members' part:
also the crash start's, `etcdBootCOff_holds`): for a well-formed deployment with auth off at the bootstrap log
`boot`, from the registry, the cluster's names `c` with `clusterStartDC`'s facts at lease mode `lmOf d` and the
deployment's retention, and every client machine's address unset, the remote library's names `ρ` and the
orchestrators' and the client machines' shares. -/
theorem etcd_start_stable_regs (d : Deployment) (Hd : d.WellFormed) (ha : d.cfg.auth = false) (boot : List LogEntry)
    (Hbf : BootFacts d boot) (Hrb : receiptBound GF ≤ 2 ^ 60) (hV : Nonempty (client.WEnv GF))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) (c : ClusterNames)
    (Hc : c.γk.log0 = [[], []] ∧ c.γk.lm = lmOf d ∧ c.γk.cret = cretOf d ∧ c.NamesInj) :
    ⊢ regCtx (Gg := Gg) -∗ clusterFactsOf (GF := GF) c false -∗
      etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) -∗
      membersAt (Gg := Gg) (d.members.map Member.client) c.view -∗
      ([∗list] ep ∈ d.members.map Member.client, leaseMember (Gg := Gg) c.view ep) -∗
      maintCalls (Gg := Gg) d -∗
      healthCalls (Gg := Gg) d c.γk -∗
      quotaCalls (Gg := Gg) d c.view -∗
      ([∗list] a ∈ d.nodes.flatten, addrUnset (Gg := Gg) a) ={⊤}=∗
      ∃ ρ : RemoteGS, kvNodeRegs (Gg := Gg) (ρ := ρ) d c.γk ∗
        ([∗list] j ↦ _w ∈ d.workloads, startShares (Gg := Gg) (ρ := ρ) d boot (d.members.length + j)) ∗
        [∗list] n ↦ _x ∈ d.nodeList,
          startShares (Gg := Gg) (ρ := ρ) d boot (d.members.length + d.workloads.length + n) := by
  have Hbc : BootCore (distPs d) (distCtxs d) boot := Hbf
  have hbl := srvBootLogOk_of_BootLog _ _ _ Hbc.boot
  have hknd := kinds_nodup Hd
  have hnd := Hd.addrs.1
  simp only [Deployment.addrs] at hnd
  have hfnd : d.nodes.flatten.Nodup := (List.nodup_append.1 hnd).2.1
  let eps := d.members.map Member.client
  let ρ0 : RemoteGS := ⟨0, fun _ => none, fun _ _ => 0⟩
  iintro #Hreg #Hcf Hetcd #Hmem #Hlm #Hmaint #Hhealth Hqc Hn
  obtain ⟨hlog, hlm, hcret, hinj⟩ := Hc
  obtain ⟨hkvs, hch, hrev⟩ := bootSt_facts c.γk hlog (distPs d) _ hbl
  have hnm := bootSt_nmStart c.γk hlog (distPs d) _ hbl
  ihave #Hkvi := kvInv_of_clusterFacts (G := Gg) c $$ Hcf
  -- the lease workloads' arm, in every class
  have hlease : ∀ [ρ : RemoteGS] (j : Nat) (w : Workload), d.workloads[j]? = some w →
      (w.kind = W64 7 ∨ w.kind = W64 8 ∨ w.kind = W64 9) →
      ([∗list] a ∈ eps, leaseMember (Gg := Gg) c.view a) ∗
        □ (⌜w.kind = W64 8 ∨ w.kind = W64 9⌝ → kvLeaseRight c.view.kv) ⊢
        startShares (Gg := Gg) d boot (d.members.length + j) := by
    intro ρ j w hj hk
    obtain ⟨ns, -, he⟩ := startShares_orch' (Gg := Gg) Hd (boot := boot) hj
    rw [he, wlShareH_ne (by rcases hk with h | h | h <;> rw [h] <;> decide)]
    exact lease_arm c.view hk
      (fun h8 => by show c.γk.lm = _; rw [hlm]; exact lmOf_catchup Hd ⟨w, List.mem_of_getElem? hj, h8⟩)
      (fun h9 => by show c.γk.lm = _; rw [hlm]; exact lmOf_expiry ⟨w, List.mem_of_getElem? hj, h9⟩)
      hinj.1 rfl
  -- a lease read's (kind 7) share needs no lease right
  have hlease7 : ∀ [ρ : RemoteGS] (j : Nat) (w : Workload), d.workloads[j]? = some w → w.kind = W64 7 →
      ([∗list] a ∈ eps, leaseMember (Gg := Gg) c.view a) ⊢
        startShares (Gg := Gg) d boot (d.members.length + j) := by
    intro ρ j w hj hk
    refine .trans ?_ (hlease j w hj (Or.inl hk))
    iintro #H
    isplitl []
    · iexact H
    · imodintro
      iintro %h
      rcases h with h | h <;> (rw [hk] at h; exact absurd h (by decide))
  -- what the workloads beside a class's writers read with; its health update comes from each class's invariant of the
  -- clients' KV half
  let reads := iprop((maintCalls (Gg := Gg) d ∗ healthCalls (Gg := Gg) d c.γk ∗ healthRevUpd c.γk) ∗
    [∗list] a ∈ eps, leaseMember (Gg := Gg) c.view a)
  ihave #Hreads : iprop(□ (healthRevUpd c.γk -∗ reads)) $$ []
  · unfold reads; iintro !> #Hru; iframe Hmaint Hhealth Hru Hlm
  have hmaint : ∀ [ρ : RemoteGS] (j : Nat) (w : Workload), d.workloads[j]? = some w → (w.kind = W64 11 ∨ w.kind = W64 14) →
      reads ⊢ startShares (Gg := Gg) d boot (d.members.length + j) := by
    intro ρ j w hj hk
    obtain ⟨ns, -, he⟩ := startShares_orch' (Gg := Gg) Hd (boot := boot) hj
    rw [he, wlShareH_ne (by rcases hk with h | h <;> rw [h] <;> decide), wlShare_maint hk]
    unfold reads maintCalls
    iintro ⟨⟨#Hm, -⟩, -⟩
    iapply Hm
    ipureintro; exact ⟨w, List.mem_of_getElem? hj, hk⟩
  -- (#102 item 9) the health workload (kind 17)
  have hhealth : ∀ [ρ : RemoteGS] (j : Nat) (w : Workload), d.workloads[j]? = some w → w.kind = W64 17 →
      reads ⊢ startShares (Gg := Gg) d boot (d.members.length + j) := by
    intro ρ j w hj hk
    obtain ⟨ns, -, he⟩ := startShares_orch' (Gg := Gg) Hd (boot := boot) hj
    rw [he, wlShareH_health hk]
    unfold reads healthCalls healthShare
    iintro ⟨⟨-, #Hh, #Hru⟩, -⟩
    iexists c.γk
    iframe Hru
    iapply Hh
    ipureintro; exact ⟨w, List.mem_of_getElem? hj, hk⟩
  -- Backup has no share in the existing KV, lease or maintenance resources.
  have hbackup : ∀ [ρ : RemoteGS] (j : Nat) (w : Workload), d.workloads[j]? = some w → w.kind = W64 24 →
      reads ⊢ startShares (Gg := Gg) d boot (d.members.length + j) := by
    intro ρ j w hj hk
    obtain ⟨ns, -, he⟩ := startShares_orch' (Gg := Gg) Hd (boot := boot) hj
    rw [he, wlShareH_ne (by rw [hk]; decide)]
    simp [wlShare, hk]
    iintro -
    itrivial
  have hread : ∀ [ρ : RemoteGS] (j : Nat) (w : Workload), d.workloads[j]? = some w →
      (w.kind = W64 7 ∨ w.kind = W64 11 ∨ w.kind = W64 14 ∨ w.kind = W64 17 ∨ w.kind = W64 24) →
      reads ⊢ startShares (Gg := Gg) d boot (d.members.length + j) := by
    intro ρ j w hj hk
    rcases hk with hk | hk | hk | hk | hk
    · unfold reads
      iintro ⟨-, H⟩
      iapply hlease7 j w hj hk $$ H
    · exact hmaint j w hj (Or.inl hk)
    · exact hmaint j w hj (Or.inr hk)
    · exact hhealth j w hj hk
    · exact hbackup j w hj hk
  rcases class_authOff Hd ha with ⟨hw0, hn0⟩ | ⟨-, hls, hn0⟩ |
      ⟨j, s, ns, hj, hns, hsk, hoth, hnoth, hsb, hlmn⟩ | ⟨-, hpk, hn0, hlmn⟩ |
      ⟨writer, hwriter, -, hlocks, hn0, hlmr⟩ | ⟨hq23, hqoth, hn0, hlmq⟩
  · -- E: the members only
    have hnl : d.nodeList = [] := nodeList_nil (by rw [hn0]; simp)
    imodintro
    iexists ρ0
    isplitl []
    · iapply kvNodeRegs_empty c.γk
      intro n w i a hx
      simp [hnl] at hx
    rw [hw0, hnl]
    isplitl []
    · iapply BigSepL.bigSepL_nil.2; iempintro
    · iapply BigSepL.bigSepL_nil.2; iempintro
  · -- Ls: the lease workloads; (#90, ledger 2026-12-08) the client's KV half in the clients' invariant, whose
    -- updates are the granting workloads' lease right
    have hnl : d.nodeList = [] := nodeList_nil hn0
    imod (kvHalfInv_allocG c.γk _ ⊤) $$ Hetcd with #Hci
    ihave #Hru := healthRevUpd_of_halfInv c.γk $$ Hci
    ihave #HKR : kvLeaseRight c.view.kv $$ []
    · rw [show c.view.kv = c.γk from rfl]
      iapply kvLeaseRight_of_inv; iexact Hci
    have hleaseR : ∀ (k : Nat) (x : Workload), d.workloads[k]? = some x →
        iprop(reads ∗ kvLeaseRight c.view.kv) ⊢
          startShares (Gg := Gg) (ρ := ρ0) d boot (d.members.length + k) := by
      intro k x hx
      by_cases hl : x.kind = W64 7 ∨ x.kind = W64 8 ∨ x.kind = W64 9
      · refine .trans ?_ (hlease (ρ := ρ0) k x hx hl)
        unfold reads
        iintro ⟨⟨-, #H⟩, #HR⟩
        isplitl []
        · iexact H
        · imodintro
          iintro -
          iexact HR
      have hk := hls x (List.mem_of_getElem? hx)
      iintro ⟨H, -⟩
      iapply hread (ρ := ρ0) k x hx (by grind) $$ H
    imodintro
    iexists ρ0
    isplitl []
    · iapply kvNodeRegs_empty c.γk
      intro n w i a hx
      simp [hnl] at hx
    rw [hnl]
    isplitl []
    · iapply (distribute (·.kind) (fun _ => iprop(True))
        (iprop(reads ∗ kvLeaseRight c.view.kv)) d.workloads [] _
        List.nodup_nil hknd
        (fun k x _ hx => absurd hx (by simp))
        (fun k x hx _ => hleaseR k x hx))
      isplitl []
      · isplitl []
        · iapply Hreads; iexact Hru
        · iexact HKR
      · iapply BigSepL.bigSepL_nil.2; iempintro
    · iapply BigSepL.bigSepL_nil.2; iempintro
  · -- S: the sole writer `s` at `j`, the others read leases or run Maintenance
    have hflat : d.nodes.flatten = ns := cls_flatten_single d.nodes j ns hns hnoth
    have hnsnd : ns.Nodup := hflat ▸ hfnd
    rw [hflat]
    have hsj : ∀ (k : Nat) (x : Workload), d.workloads[k]? = some x → x.kind = s.kind → k = j ∧ x = s := by
      intro k x hx hk
      by_cases hkj : k = j
      · subst hkj
        rw [hj] at hx
        exact ⟨rfl, (Option.some.inj hx).symm⟩
      · have h7 := hoth k x hx hkj
        rcases h7 with h7 | h7 | h7 | h7 | h7 <;> rw [h7] at hk <;>
          rcases hsk with h | h | h <;> rw [h] at hk <;> exact absurd hk (by decide)
    -- the orchestrators: the sole writer's share to `j`, the lease shares to the others
    have hS1 : ∀ [ρ : RemoteGS] (k : Nat) (x : Workload), d.workloads[k]? = some x → x.kind ∈ [s.kind] →
        wlShare (Gg := Gg) s eps ns ⊢ startShares (Gg := Gg) d boot (d.members.length + k) := by
      intro ρ k x hx hk
      obtain ⟨rfl, rfl⟩ := hsj k x hx (List.mem_singleton.1 hk)
      obtain ⟨ns', hns', he⟩ := startShares_orch' (Gg := Gg) Hd (boot := boot) hx
      rw [hns] at hns'
      cases hns'
      rw [he, wlShareH_ne (by rcases hsk with h | h | h <;> rw [h] <;> decide)]
    have hS2 : ∀ [ρ : RemoteGS] (k : Nat) (x : Workload), d.workloads[k]? = some x → x.kind ∉ [s.kind] →
        reads ⊢
          startShares (Gg := Gg) d boot (d.members.length + k) := by
      intro ρ k x hx hk
      have hkj : k ≠ j := by
        rintro rfl
        rw [hj] at hx
        cases hx
        exact hk (List.mem_singleton.2 rfl)
      exact hread k x hx (hoth k x hx hkj)
    rcases hsk with hk0 | hk12
    · -- kv: M1's start of the store
      ihave Hsys := kvSysNs_boot (Gg := Gg) kvAll c.γk hlog (distPs d) _ hbl $$ Hetcd
      imod (kvSysNs_upInit (Gg := Gg) kvAll c.γk) $$ Hsys with ⟨%γr, Hsys⟩
      imod (kv_startS (Gg := Gg) (kvSysNs (Gg := Gg) c.γk γr gstOfNs) ns s.ops hnsnd
          ⟨by omega, hsb.1, hsb.2.2.1, hsb.2.2.2.2 hk0⟩) $$ Hreg Hn Hsys
        with ⟨%ρ, Ho, #Ha⟩
      icases (persistent_entails_right (healthRevUpd_of_kvOrch (Gg := Gg) (ρ := ρ) c.γk γr ns s.ops)) $$ Ho with ⟨#Hru, Ho⟩
      imodintro
      iexists ρ
      isplitl []
      · iunfold kvNodeRegs
        iexists γr
        iintro !> %n %w %i %a %hw
        obtain ⟨j', hj'⟩ := List.getElem?_of_mem (nodeList_sole hj hns hnoth hw.1).2
        iapply (BigSepL.bigSepL_lookup hj') $$ Ha
      isplitl [Ho]
      · iapply (distribute (·.kind) (fun _ => wlShare (Gg := Gg) (ρ := ρ) s eps ns)
          (reads) d.workloads [s.kind] _
          (by simp) hknd (hS1 (ρ := ρ)) (hS2 (ρ := ρ)))
        isplitl []
        · iapply Hreads; iexact Hru
        iapply BigSepL.bigSepL_singleton.2
        rw [wlShare_kv hk0]
        iunfold kvOrchPreNs
        iexists c.view, γr
        isplitr
        · ipureintro; rfl
        rw [show c.view.kv = c.γk from rfl]
        iframe Ho
        iexact Hmem
      · have hX : ∀ (c' : Nat) (a : GoString), a ∈ ns →
            membersAt (Gg := Gg) eps c.view ∗
                remoteAddr (Gg := Gg) (kvRG (GF := GF) kvAll (kvSysNs (Gg := Gg) c.γk γr gstOfNs) kvEop) a ⊢
              wlNodeShare (Gg := Gg) (ρ := ρ) s (W64 c') a eps := by
          intro c' a _
          rw [wlNodeShare_kv hk0]
          iintro ⟨#Hm', #Ha'⟩
          iunfold kvNodePreNs
          iexists c.view, γr
          isplitr
          · ipureintro; exact ⟨rfl, rotateL_plain Hd _, hAs, hV⟩
          isplitl []
          · iapply (membersAt_sub c.view (fun a h => mem_rotateL h)) $$ Hm'
          · rw [show c.view.kv = c.γk from rfl]
            iexact Ha'
        iapply (nodes_of_sole (ρ := ρ) boot hj hns hnoth (membersAt (Gg := Gg) eps c.view)
          (fun a => remoteAddr (Gg := Gg) (kvRG (GF := GF) kvAll (kvSysNs (Gg := Gg) c.γk γr gstOfNs) kvEop) a) hX)
        imodintro
        isplitl []
        · iexact Hmem
        · iexact Ha
    · rcases hk12 with hk1 | hk2
      · -- watch: the KV half whole, the writers' service
        have hws := watch_start (Gg := Gg) c.view _ ⟨hch, bootSt_kmOk c.γk hlog (distPs d) _ hbl⟩ rfl eps ns hnsnd
        rw [show c.view.kv = c.γk from rfl] at hws
        imod hws $$ Hreg Hn Hmem Hetcd with ⟨%ρ, #Hru, Hw, #Ha⟩
        imodintro
        iexists ρ
        isplitl []
        · iapply kvNodeRegs_empty c.γk
          intro n w i a hx
          rw [(nodeList_sole hj hns hnoth hx).1, hk1]
          decide
        isplitl [Hw]
        · iapply (distribute (·.kind) (fun _ => wlShare (Gg := Gg) (ρ := ρ) s eps ns)
            (reads) d.workloads [s.kind] _
            (by simp) hknd (hS1 (ρ := ρ)) (hS2 (ρ := ρ)))
          isplitl []
          · iapply Hreads; iexact Hru
          iapply BigSepL.bigSepL_singleton.2
          rw [wlShare_watch hk1]
          iexact Hw
        · have hX : ∀ (c' : Nat) (a : GoString), a ∈ ns →
              membersAt (Gg := Gg) eps c.view ∗ svcAddr (Gg := Gg) (ρ := ρ) (writerSvcG (Gg := Gg) c.view) a ⊢
                wlNodeShare (Gg := Gg) (ρ := ρ) s (W64 c') a eps := by
            intro c' a _
            rw [wlNodeShare_watch hk1]
            iintro ⟨#Hm', #Ha'⟩
            iunfold writerNodePre
            iexists c.view
            isplitr
            · ipureintro; rfl
            isplitl []
            · iapply (membersAt_sub c.view (fun a h => mem_rotateL h)) $$ Hm'
            · iexact Ha'
          iapply (nodes_of_sole (ρ := ρ) boot hj hns hnoth (membersAt (Gg := Gg) eps c.view)
            (fun a => svcAddr (Gg := Gg) (ρ := ρ) (writerSvcG (Gg := Gg) c.view) a) hX)
          imodintro
          isplitl []
          · iexact Hmem
          · iexact Ha
      · -- cache: the store of Put inputs at the boot state (kv-style), the cache's pending writes
        obtain ⟨hbf, hgst, hl0⟩ := bootSt_cache c.γk hlog (distPs d) _ hbl
        have hcs := cache_start (Gg := Gg) c.view rfl _ ⟨hch, hbf, hgst, hl0⟩ eps ns s.ops hnsnd
          (by omega)
        rw [show c.view.kv = c.γk from rfl] at hcs
        imod hcs $$ Hreg Hn Hmem Hetcd with ⟨%ρ, %γc, #Hru, Ho, #Ha⟩
        imodintro
        iexists ρ
        isplitl []
        · iapply kvNodeRegs_empty c.γk
          intro n w i a hx
          rw [(nodeList_sole hj hns hnoth hx).1, hk2]
          decide
        isplitl [Ho]
        · iapply (distribute (·.kind) (fun _ => wlShare (Gg := Gg) (ρ := ρ) s eps ns)
            (reads) d.workloads [s.kind] _
            (by simp) hknd (hS1 (ρ := ρ)) (hS2 (ρ := ρ)))
          isplitl []
          · iapply Hreads; iexact Hru
          iapply BigSepL.bigSepL_singleton.2
          rw [wlShare_cache hk2]
          iexact Ho
        · have hX : ∀ (c' : Nat) (a : GoString), a ∈ ns →
              membersAt (Gg := Gg) eps c.view ∗
                  remoteAddr (Gg := Gg) (kvRG (GF := GF) cacheG (kvSysT (Gg := Gg) c.γk (cacheT γc)) kvEop) a ⊢
                wlNodeShare (Gg := Gg) (ρ := ρ) s (W64 c') a eps := by
            intro c' a _
            rw [wlNodeShare_cache hk2]
            iintro ⟨#Hm', #Ha'⟩
            iexists γc
            iunfold kvNodePreT
            iexists c.view
            isplitr
            · ipureintro; exact ⟨rfl, rotateL_plain Hd _, hAs, hV⟩
            isplitl []
            · iapply callerMembersAt_of_members
              iapply (membersAt_sub c.view (fun a h => mem_rotateL h)) $$ Hm'
            · rw [show c.view.kv = c.γk from rfl]
              iexact Ha'
          iapply (nodes_of_sole (ρ := ρ) boot hj hns hnoth (membersAt (Gg := Gg) eps c.view)
            (fun a => remoteAddr (Gg := Gg) (kvRG (GF := GF) cacheG (kvSysT (Gg := Gg) c.γk (cacheT γc)) kvEop) a) hX)
          imodintro
          isplitl []
          · iexact Hmem
          · iexact Ha
  · -- P: putget, durable and compact share the KV
    have hps := pfx_start (Gg := Gg) (ρ := ρ0) c.view _ hkvs hch (by omega) hnm
      (by rw [show c.view.kv = c.γk from rfl, hlog]; decide) ⟨c.γ, [], W64 0⟩ rfl eps
    rw [show c.view.kv = c.γk from rfl] at hps
    imod hps $$ Hmem Hkvi Hetcd
      with ⟨#Hru, HP⟩
    have hP1 : ∀ (k : Nat) (x : Workload), d.workloads[k]? = some x → x.kind ∈ [W64 4, W64 10, W64 3, W64 16, W64 22, W64 15, W64 20] →
        pRes (Gg := Gg) (ρ := ρ0) eps c.view x.kind ⊢
          startShares (Gg := Gg) (ρ := ρ0) d boot (d.members.length + k) := by
      intro k x hx hk
      obtain ⟨ns', -, he⟩ := startShares_orch' (Gg := Gg) (ρ := ρ0) Hd (boot := boot) hx
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hk
      rw [he, wlShareH_ne (by rcases hk with h | h | h | h | h | h | h <;> rw [h] <;> decide)]
      rcases hk with h | h | h | h | h | h | h
      · rw [h, pRes_4, wlShare_putget h]
      · rw [h, pRes_10, wlShare_durable h]
      · rw [h, pRes_3, wlShare_compact h]
        iintro H
        iapply H
        ipureintro
        show c.γk.cret = 1
        rw [hcret, cretOf_compact ⟨x, List.mem_of_getElem? hx, h⟩]
      · rw [h, pRes_16, wlShare_mirror h]
      · rw [h, pRes_22, wlShare_kube h]
      · rw [h, pRes_15, wlShare_naming h]
      · rw [h, pRes_20, wlShare_stm h]
    have hP2 : ∀ (k : Nat) (x : Workload), d.workloads[k]? = some x → x.kind ∉ [W64 4, W64 10, W64 3, W64 16, W64 22, W64 15, W64 20] →
        reads ⊢
          startShares (Gg := Gg) (ρ := ρ0) d boot (d.members.length + k) := by
      intro k x hx hk
      rcases hpk x (List.mem_of_getElem? hx) with h | h | h | h | h | h | h | h | h | h | h | h
      · exact absurd (by rw [h]; decide) hk
      · exact absurd (by rw [h]; decide) hk
      · exact hread (ρ := ρ0) k x hx (Or.inl h)
      · exact absurd (by rw [h]; decide) hk
      · exact absurd (by rw [h]; decide) hk
      · exact absurd (by rw [h]; decide) hk
      · exact absurd (by rw [h]; decide) hk
      · exact hmaint (ρ := ρ0) k x hx (Or.inl h)
      · exact hmaint (ρ := ρ0) k x hx (Or.inr h)
      · exact hhealth (ρ := ρ0) k x hx h
      · exact absurd (by rw [h]; decide) hk
      · exact hbackup (ρ := ρ0) k x hx h
    imodintro
    iexists ρ0
    isplitl []
    · iapply kvNodeRegs_empty c.γk
      intro n w i a hx
      simp [nodeList_nil hn0] at hx
    rw [nodeList_nil hn0]
    isplitl [HP]
    · iapply (distribute (·.kind) (pRes (Gg := Gg) (ρ := ρ0) eps c.view)
        (reads) d.workloads [W64 4, W64 10, W64 3, W64 16, W64 22, W64 15, W64 20] _
        (by decide) hknd hP1 hP2)
      isplitl []
      · iapply Hreads; iexact Hru
      · iexact HP
    · iapply BigSepL.bigSepL_nil.2; iempintro

  · -- Locks, Recipes or Leasing updates the KV half. Health observes its revision from the same invariant.
    imod (kvHalfAt_alloc c.γk _ ⊤) $$ Hetcd with ⟨%γs, #Hhalf, Hstep⟩
    ihave #Hru := healthRevUpd_of_half c.γk γs $$ Hhalf
    have hL1 : ∀ (k : Nat) (x : Workload), d.workloads[k]? = some x → x.kind ∈ [writer] →
        locksShare (Gg := Gg) eps ⊢
          startShares (Gg := Gg) (ρ := ρ0) d boot (d.members.length + k) := by
      intro k x hx hk
      obtain ⟨ns', -, he⟩ := startShares_orch' (Gg := Gg) (ρ := ρ0) Hd (boot := boot) hx
      have h := List.mem_singleton.mp hk
      rcases hwriter with h13 | h19 | h21
      · have h13' := h.trans h13
        rw [he, wlShareH_ne (by rw [h13']; decide), wlShare_locks h13']
      · have h19' := h.trans h19
        rw [he, wlShareH_ne (by rw [h19']; decide), wlShare_recipes h19']
      · have h21' := h.trans h21
        rw [he, wlShareH_ne (by rw [h21']; decide), wlShare_leasing h21']
    have hL2 : ∀ (k : Nat) (x : Workload), d.workloads[k]? = some x → x.kind ∉ [writer] →
        reads ⊢ startShares (Gg := Gg) (ρ := ρ0) d boot (d.members.length + k) := by
      intro k x hx hk
      rcases hlocks x (List.mem_of_getElem? hx) with h | h
      · exact absurd (List.mem_singleton.mpr h) hk
      exact hread (ρ := ρ0) k x hx h
    imodintro
    iexists ρ0
    isplitl []
    · iapply kvNodeRegs_empty c.γk
      intro n w i a hx
      simp [nodeList_nil hn0] at hx
    rw [nodeList_nil hn0]
    isplitl [Hstep]
    · iapply (distribute (·.kind) (fun _ => locksShare (Gg := Gg) eps)
        reads d.workloads [writer] _ (by simp) hknd hL1 hL2)
      isplitl []
      · iapply Hreads; iexact Hru
      iapply BigSepL.bigSepL_singleton.2
      unfold locksShare
      iexists c.view, (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))), γs
      isplitr
      · ipureintro; exact ⟨rfl, hlm.trans hlmr, hinj.1, hch, bootSt_kmOk c.γk hlog (distPs d) _ hbl⟩
      iframe Hmem Hstep
      iExactEq Hhalf; rfl
    · iapply BigSepL.bigSepL_nil.2; iempintro
  · -- Quota steps the KV half, and alone has the right to disarm. Health observes its revision from the same invariant.
    imod (kvHalfAt_alloc c.γk _ ⊤) $$ Hetcd with ⟨%γs, #Hhalf, Hstep⟩
    ihave #Hru := healthRevUpd_of_half c.γk γs $$ Hhalf
    iunfold quotaCalls at Hqc
    ihave ⟨Hdar, #Hregs⟩ := Hqc $$ %hq23
    have hL1 : ∀ (k : Nat) (x : Workload), d.workloads[k]? = some x → x.kind ∈ [W64 23] →
        quotaShare (Gg := Gg) eps ⊢
          startShares (Gg := Gg) (ρ := ρ0) d boot (d.members.length + k) := by
      intro k x hx hk
      obtain ⟨ns', -, he⟩ := startShares_orch' (Gg := Gg) (ρ := ρ0) Hd (boot := boot) hx
      have h := List.mem_singleton.mp hk
      rw [he, wlShareH_ne (by rw [h]; decide), wlShare_quota h]
    have hL2 : ∀ (k : Nat) (x : Workload), d.workloads[k]? = some x → x.kind ∉ [W64 23] →
        reads ⊢ startShares (Gg := Gg) (ρ := ρ0) d boot (d.members.length + k) := by
      intro k x hx hk
      rcases hqoth x (List.mem_of_getElem? hx) with h | h
      · exact absurd (List.mem_singleton.mpr h) hk
      exact hread (ρ := ρ0) k x hx h
    imodintro
    iexists ρ0
    isplitl []
    · iapply kvNodeRegs_empty c.γk
      intro n w i a hx
      simp [nodeList_nil hn0] at hx
    rw [nodeList_nil hn0]
    isplitl [Hstep Hdar]
    · iapply (distribute (·.kind) (fun _ => quotaShare (Gg := Gg) eps)
        reads d.workloads [W64 23] _ (by simp) hknd hL1 hL2)
      isplitl []
      · iapply Hreads; iexact Hru
      iapply BigSepL.bigSepL_singleton.2
      unfold quotaShare
      iexists c.view, ⟨c.γ, [], W64 0⟩, γs, (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))
      isplitr
      · ipureintro
        refine ⟨rfl, hcret.trans (cretOf_quota (fun w hw h3 => ?_) hq23), ⟨hnm.1, hnm.2.1, by rw [hrev]; exact Nat.le_refl 1⟩, hkvs, hch,
          bootSt_kmOk c.γk hlog (distPs d) _ hbl⟩
        rcases hqoth w hw with h | h | h | h | h | h <;> (rw [h] at h3; exact absurd h3 (by decide))
      iframe Hmem Hregs Hstep Hdar
      isplitl []
      · iExactEq Hkvi; rfl
      iExactEq Hhalf; rfl
    · iapply BigSepL.bigSepL_nil.2; iempintro

theorem etcd_start_stable (d : Deployment) (Hd : d.WellFormed) (ha : d.cfg.auth = false) (boot : List LogEntry)
    (Hbf : BootFacts d boot) (Hrb : receiptBound GF ≤ 2 ^ 60) (hV : Nonempty (client.WEnv GF))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) (c : ClusterNames)
    (Hc : c.γk.log0 = [[], []] ∧ c.γk.lm = lmOf d ∧ c.γk.cret = cretOf d ∧ c.NamesInj) :
    ⊢ regCtx (Gg := Gg) -∗ clusterFactsOf (GF := GF) c false -∗
      etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) -∗
      membersAt (Gg := Gg) (d.members.map Member.client) c.view -∗
      ([∗list] ep ∈ d.members.map Member.client, leaseMember (Gg := Gg) c.view ep) -∗
      maintCalls (Gg := Gg) d -∗
      healthCalls (Gg := Gg) d c.γk -∗
      quotaCalls (Gg := Gg) d c.view -∗
      ([∗list] a ∈ d.nodes.flatten, addrUnset (Gg := Gg) a) ={⊤}=∗
      ∃ ρ : RemoteGS,
        ([∗list] j ↦ _w ∈ d.workloads, startShares (Gg := Gg) (ρ := ρ) d boot (d.members.length + j)) ∗
        [∗list] n ↦ _x ∈ d.nodeList,
          startShares (Gg := Gg) (ρ := ρ) d boot (d.members.length + d.workloads.length + n) := by
  iintro #Hreg #Hcf Hetcd #Hmem #Hlm #Hmaint #Hhealth Hqc Hn
  imod (etcd_start_stable_regs d Hd ha boot Hbf Hrb hV hAs c Hc)
    $$ Hreg Hcf Hetcd Hmem Hlm Hmaint Hhealth Hqc Hn with ⟨%ρ, -, Ho, Hnodes⟩
  imodintro
  iexists ρ
  iframe Ho Hnodes

/-- The original service table suffices when no orchestrator invokes Maintenance (nor moves the leader: #101
item 10's `moveLeader` calls the Maintenance table's `Status` and `MoveLeader`), nor asks the members' health endpoints
(#102 item 9: kind 17 needs every member's `Range` at its floor, the Maintenance start's), nor lists the alarms
(#102 item 16: kind 23), nor requests a Snapshot for backup (kind 24). -/
def Deployment.NoMaint (d : Deployment) : Prop :=
  ¬ ∃ w ∈ d.workloads, w.kind = W64 11 ∨ w.kind = W64 14 ∨ w.kind = W64 17 ∨ w.kind = W64 23 ∨ w.kind = W64 24

theorem Deployment.NoMaint.noBackup {d : Deployment} (h : d.NoMaint) :
    ∀ w ∈ d.workloads, w.kind ≠ W64 24 :=
  fun w hw hk => h ⟨w, hw, .inr (.inr (.inr (.inr hk)))⟩

theorem etcd_start_stable_legacy (d : Deployment) (hlegacy : d.NoMaint) (Hd : d.WellFormed) (ha : d.cfg.auth = false) (boot : List LogEntry)
    (Hbf : BootFacts d boot) (Hrb : receiptBound GF ≤ 2 ^ 60) (hV : Nonempty (client.WEnv GF))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) (c : ClusterNames)
    (Hc : c.γk.log0 = [[], []] ∧ c.γk.lm = lmOf d ∧ c.γk.cret = cretOf d ∧ c.NamesInj) :
    ⊢ regCtx (Gg := Gg) -∗ clusterFactsOf (GF := GF) c false -∗
      etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) -∗
      clientSvcFacts (cmsD d) c.view -∗
      ([∗list] id ∈ d.ids, lease.lessorSlot (GF := GF) (c.ls id)) -∗
      ([∗list] a ∈ d.nodes.flatten, addrUnset (Gg := Gg) a) ={⊤}=∗
      ∃ ρ : RemoteGS,
        ([∗list] j ↦ _w ∈ d.workloads, startShares (Gg := Gg) (ρ := ρ) d boot (d.members.length + j)) ∗
        [∗list] n ↦ _x ∈ d.nodeList,
          startShares (Gg := Gg) (ρ := ρ) d boot (d.members.length + d.workloads.length + n) := by
  iintro #Hreg #Hcf Hetcd #Hcs #Hsl Hn
  ihave #Hmem : membersAt (Gg := Gg) (d.members.map Member.client) c.view $$ []
  · iapply membersAt_of_members
    rw [clusterMembersOf_eq]
    iexact Hcs
  ihave #Hlm := leaseMembers_of (Gg := Gg) d Hd c $$ [Hcs Hsl]
  · isplitl []
    · iexact Hcs
    · iexact Hsl
  ihave #Hm0 : maintCalls (Gg := Gg) d $$ []
  · iunfold maintCalls
    iintro !> %hw
    obtain ⟨w, hm, hk⟩ := hw
    exact absurd ⟨w, hm, hk.imp_right Or.inl⟩ hlegacy
  ihave #Hh0 : healthCalls (Gg := Gg) d c.γk $$ []
  · iunfold healthCalls
    iintro !> %hw
    obtain ⟨w, hm, hk⟩ := hw
    exact absurd ⟨w, hm, Or.inr (Or.inr (Or.inl hk))⟩ hlegacy
  ihave Hq0 : quotaCalls (Gg := Gg) d c.view $$ []
  · iunfold quotaCalls
    iintro %hw
    obtain ⟨w, hm, hk⟩ := hw
    exact absurd ⟨w, hm, Or.inr (Or.inr (Or.inr (Or.inl hk)))⟩ hlegacy
  iapply (etcd_start_stable d Hd ha boot Hbf Hrb hV hAs c Hc) $$ Hreg Hcf Hetcd Hmem Hlm Hm0 Hh0 Hq0 Hn

-- (#90 pg26, S7a) the start allocates the clock tie's mirror (`clusterStartDC_tie`: the lease mode is revocable)
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] in
/-- **The full start** (see the file header): for a well-formed deployment with auth off at the bootstrap log
`boot` (`BootFacts`) and a receipt budget of at most `2 ^ 60`, from the registry and every address of the deployment
unset, the remote library's names `ρ` and every machine's share: the members', the orchestrators' and the client
machines' (`startShares`, indexed as `machines`: `startShares_member`/`_orch`/`_node`). `clusterStartDC_tie` (its tie dropped), then
`etcd_start_stable`. -/
theorem etcd_start_legacy (d : Deployment) (hlegacy : d.NoMaint) (Hd : d.WellFormed) (ha : d.cfg.auth = false) (boot : List LogEntry)
    (Hbf : BootFacts d boot) (Hrb : receiptBound GF ≤ 2 ^ 60) (hV : Nonempty (client.WEnv GF))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) :
    ⊢ regCtx (Gg := Gg) -∗ ([∗list] a ∈ d.addrs, addrUnset (Gg := Gg) a) ={⊤}=∗
      ∃ ρ : RemoteGS,
        ([∗list] i ↦ _m ∈ d.members, startShares (Gg := Gg) (ρ := ρ) d boot i) ∗
        ([∗list] j ↦ _w ∈ d.workloads, startShares (Gg := Gg) (ρ := ρ) d boot (d.members.length + j)) ∗
        [∗list] n ↦ _x ∈ d.nodeList,
          startShares (Gg := Gg) (ρ := ρ) d boot (d.members.length + d.workloads.length + n) := by
  iintro #Hreg Hs
  simp only [Deployment.addrs]
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hm, Hn⟩
  imod (EtcdGrove.leasetiming.clusterStartDC_tie (G := Gg) d Hd boot Hbf Hrb (lmOf d) (lmOf_revocable_apart Hd)
      (cretOf d) (cretOf_bootCfg Hd) (cretOf_auth Hd)) $$ Hreg Hm
    with ⟨%c, -, %Hc, #Hcf, Hetcd, -, #Hcs, #Hsl, Hms⟩
  isimp only [ha] at Hcs
  isimp only [ha] at Hcf
  isimp only [ha, Bool.false_eq_true, ↓reduceIte] at Hetcd
  imod (etcd_start_stable_legacy d hlegacy Hd ha boot Hbf Hrb hV hAs c Hc) $$ Hreg Hcf Hetcd Hcs Hsl Hn with ⟨%ρ, HO, HN⟩
  imodintro
  iexists ρ
  iframe HO HN
  iapply (members_shares (ρ := ρ) d boot c) $$ [Hms]
  iframe Hms
  simp only [ha]
  iunfold authExpiryCap
  iintro !> %hf
  exact absurd hf Bool.false_ne_true

end start

end etcd_dist
end EtcdGrove
end Perennial

end
