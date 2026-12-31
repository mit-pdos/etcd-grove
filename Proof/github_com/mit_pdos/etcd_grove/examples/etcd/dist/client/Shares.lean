/- Lean-first (no Rocq counterpart).

# `etcd/dist/client`: the machines' shares of the full dispatch (F8, `notes/etcd-dist-plan.md` §27.2 "The shares")

What the start hands each client-side machine of a deployment, at the global ghost state (`[Gg : GooseGlobalGS]`,
the boot's), under the net extension's registry `π` and the remote library's names `ρ`:
- `wlShare w eps ns`: workload `w`'s orchestrator machine, `eps` the members' client addresses (in the members'
  order), `ns` the workload's client machines' addresses. By `w.kind` (the Go switch's `w.Kind == k`):

  | Kind | Share |
  |---|---|
  | 0 `kv` | `kvOrchPre ns w.ops` (M1) |
  | 1 `watch` | `watchShare writersShare eps ns` (N10a) |
  | 2 `cache` | `cacheShare eps ns w.ops` (`client/CacheShareH.lean`; kv-style over `PendH`, #84) |
  | 3 `compact` | `compactShare eps` (F5) |
  | 4 `putget` | `putgetShare eps` (N9a) |
  | 5 `auth` | `authShare eps ns` (`client/AuthShares.lean`; F7 S14) |
  | 6 `authLease` | `authLeaseShare eps` (`client/AuthShares.lean`; F7 fork, K-6) |
  | 7 `leaseRead` | `∃ Γ, [∗list] a ∈ eps, leaseMember Γ a` |
  | 8 `leaseCatchup` | the same with `Γ.kv.lm = .revocable` and `Γ.ls` injective |
  | 9 `leaseExpiry` | the same at `.revocable` |
  | 11 `maint` | `maintShare eps` (the three registered calls with one hash relation) |
  | 10 `durable` | `durableShare eps` (N9a) |
  | 17 `health` | `healthShare eps heps sts`, `sts` which members may stop, `heps` the members' health addresses (`client/HealthDefs.lean`; #102 item 9; |
  | | in `wlShareH`, not in `wlShare`: only it reads `heps`) |
  | 12 `authAdmin` | `authAdminShare eps` (`client/AuthShares.lean`; #101 item 6) |
  | 13 `locks` | the right to update the shared KV half for both contenders and their leases |
  | 14 `moveLeader` | `maintShare eps` for Status and MoveLeader |
  | 21 `leasing` | `locksShare eps`: the right to update the KV half, for both leasing KVs (#102 item 14) |
  | 15 `naming` | `namingShare eps` (`client/NamingRunDefs.lean`; #102 item 7) |
  | 16 `mirror` | `mirrorShare eps` (`client/MirrorWorkDefs.lean`; #102 item 8) |
  | 20 `stm` | `stmShare eps` (`client/StmWorkDefs.lean`; #102 item 13) |
  | 22 `kube` | `kubeShare eps` (`client/KubeAu.lean`; #102 item 15) |
  | 23 `quota` | `quotaShare eps` (`client/QuotaDefs.lean`; #102 item 16) |
  | other | `True` |

- `wlNodeShare w c addr eps`: client machine `c` of workload `w`, at `addr`, `eps` the members' client addresses
  (not rotated; F7 S13), `eps'` those rotated by `c`: `kv` `kvNodePre kvAll c addr eps'` (M1); `cache`
  `∃ γc, kvNodePreT cacheG (cacheT γc) c addr eps'` (its writer machines are `kvremote.Node` too, serving the
  cache's store of the writers' inputs, over the cache's extension of the KV state at a change list `γc`,
  `client/CacheStore.lean`; #84); `watch` `writerNodePre addr eps'` (the writer machine's share: `nodeWatchPre` without its
  machine-local and pure parts, `nodeWatchPre_of`); `auth` `authNodePre addr eps` (`client/AuthShares.lean`, at the endpoints unrotated, as
  `NodeMain` hands them to `principalOp`; F7 S13, linked by `wp_NodeMainAuth`); other kinds `True` (they have no client machine: `NodeMain` returns).
- `orchShareF d j`, `nodeShareF d n`: those at the arguments the dispatch computes from the deployment (as M1's
  `orchShare`/`nodeShare`, `client/KvDefs.lean`), with their `_eq` laws.

The pure facts the arms' callees take beyond the shares are not in them: the boot discharges the machine-level
ones (`Nonempty (WEnv GF)`, the thread bound, `EtcdError` an `errors.As` target), and the dispatch derives the
deployment-level ones from `d.WellFormed` (`wellFormed_wlPure`: the workload's bounds; `members_plain`,
`rotateL_plain`: the endpoints are plain).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintService
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KvDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RotateLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.WriterWire
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.WatchWorkDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CacheWorkDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CacheShareH
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CompactWorkDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MirrorWorkDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KubeAu
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QuotaDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.StmWorkDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingRunDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KVWorkDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LeaseDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthShares
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.HealthDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AddrPlain
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Orch
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Node
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsShares

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net client
open etcd_dist.view etcd_dist_client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
open github_com.mit_pdos.etcd_grove.examples.lib.remote

/-! ## The deployment-level pure facts -/

section pure
variable [GooseExts]

/-- **What the dispatch needs of a workload** beyond its share, from a well-formed deployment
(`wellFormed_wlPure`): its client machines fewer than `2 ^ 31` (`NodeMain`'s `Rotate`); watch's and cache's
operation counts (`RunWatch`, `RunCache`: `len(nodes) * nops` within `int`); durable's client count not negative
(`RunDurable`). -/
def wlPure (w : Workload) : Prop :=
  0 ≤ sint.Z w.goNodeCount ∧ sint.Z w.goNodeCount < 2 ^ 31 ∧
  ((w.kind = W64 1 ∨ w.kind = W64 2) → 0 ≤ sint.Z w.ops ∧ sint.Z w.clients * sint.Z w.ops < 2 ^ 62) ∧
  (w.kind = W64 10 → 0 ≤ sint.Z w.clients) ∧
  (w.kind = W64 21 → sint.Z w.clients < 2 ^ 31)

private theorem wellFormed_wlPure_counts {d : Deployment} (hw : d.WellFormed) {w : Workload} (hm : w ∈ d.workloads) :
    0 ≤ sint.Z w.goNodeCount ∧ sint.Z w.goNodeCount < 2 ^ 31 ∧
      ((w.kind = W64 1 ∨ w.kind = W64 2) → 0 ≤ sint.Z w.ops ∧ sint.Z w.clients * sint.Z w.ops < 2 ^ 62) ∧
      (w.kind = W64 10 → 0 ≤ sint.Z w.clients) := by
  obtain ⟨t, he, hwf⟩ := hw
  obtain ⟨-, -, -, hws, -⟩ := he
  have hb : ∀ tw ∈ t.workloads, tw.BoundsOk := by grind [typed.Deployment.WellFormed]
  obtain ⟨tw, htw, henc⟩ := forall₂_mem_right hws w hm
  have hbw := hb tw htw
  cases tw with
  | kv c o =>
    obtain ⟨hk, hc, ho⟩ := henc
    simp only [typed.Workload.BoundsOk] at hbw
    have hn : w.goNodeCount = w.clients := by simp [Workload.goNodeCount, hk]
    refine ⟨by rw [hn]; omega, by rw [hn]; omega, fun h => ?_, fun h => ?_⟩
    · rcases h with h | h <;> rw [hk] at h <;> exact absurd h (by decide)
    · rw [hk] at h; exact absurd h (by decide)
  | watch c o =>
    obtain ⟨hk, hc, ho⟩ := henc
    simp only [typed.Workload.BoundsOk] at hbw
    have hn : w.goNodeCount = w.clients := by simp [Workload.goNodeCount, hk]
    refine ⟨by rw [hn]; omega, by rw [hn]; omega, fun _ => ⟨by omega, ?_⟩, fun h => ?_⟩
    · rw [hc, ho]; exact_mod_cast hbw.2
    · rw [hk] at h; exact absurd h (by decide)
  | cache c o =>
    obtain ⟨hk, hc, ho⟩ := henc
    simp only [typed.Workload.BoundsOk] at hbw
    have hn : w.goNodeCount = w.clients := by simp [Workload.goNodeCount, hk]
    refine ⟨by rw [hn]; omega, by rw [hn]; omega, fun _ => ⟨by omega, ?_⟩, fun h => ?_⟩
    · rw [hc, ho]; exact_mod_cast hbw.2
    · rw [hk] at h; exact absurd h (by decide)
  | maint c o =>
    obtain ⟨hk, -, -⟩ := henc
    have hn : w.goNodeCount = W64 0 := by simp [Workload.goNodeCount, hk]
    refine ⟨by rw [hn]; decide, by rw [hn]; decide, fun h => ?_, fun h => ?_⟩
    · rcases h with h | h <;> rw [hk] at h <;> exact absurd h (by decide)
    · rw [hk] at h; exact absurd h (by decide)
  | downgrade o =>
    obtain ⟨hk, -⟩ := henc
    have hn : w.goNodeCount = W64 0 := by simp [Workload.goNodeCount, hk]
    refine ⟨by rw [hn]; decide, by rw [hn]; decide, fun h => ?_, fun h => ?_⟩
    · rcases h with h | h <;> rw [hk] at h <;> exact absurd h (by decide)
    · rw [hk] at h; exact absurd h (by decide)
  | moveLeader c o =>
    obtain ⟨hk, -, -⟩ := henc
    have hn : w.goNodeCount = W64 0 := by simp [Workload.goNodeCount, hk]
    refine ⟨by rw [hn]; decide, by rw [hn]; decide, fun h => ?_, fun h => ?_⟩
    · rcases h with h | h <;> rw [hk] at h <;> exact absurd h (by decide)
    · rw [hk] at h; exact absurd h (by decide)
  | health c o =>
    obtain ⟨hk, -, -⟩ := henc
    have hn : w.goNodeCount = W64 0 := by simp [Workload.goNodeCount, hk]
    refine ⟨by rw [hn]; decide, by rw [hn]; decide, fun h => ?_, fun h => ?_⟩
    · rcases h with h | h <;> rw [hk] at h <;> exact absurd h (by decide)
    · rw [hk] at h; exact absurd h (by decide)
  | stm c o =>
    obtain ⟨hk, -, -⟩ := henc
    have hn : w.goNodeCount = W64 0 := by simp [Workload.goNodeCount, hk]
    refine ⟨by rw [hn]; decide, by rw [hn]; decide, fun h => ?_, fun h => ?_⟩
    · rcases h with h | h <;> rw [hk] at h <;> exact absurd h (by decide)
    · rw [hk] at h; exact absurd h (by decide)
  | leasing c o =>
    obtain ⟨hk, -, -⟩ := henc
    have hn : w.goNodeCount = W64 0 := by simp [Workload.goNodeCount, hk]
    refine ⟨by rw [hn]; decide, by rw [hn]; decide, fun h => ?_, fun h => ?_⟩
    · rcases h with h | h <;> rw [hk] at h <;> exact absurd h (by decide)
    · rw [hk] at h; exact absurd h (by decide)
  | durable c =>
    obtain ⟨hk, hc⟩ := henc
    have hn : w.goNodeCount = W64 0 := by simp [Workload.goNodeCount, hk]
    refine ⟨by rw [hn]; decide, by rw [hn]; decide, fun h => ?_, fun _ => by omega⟩
    rcases h with h | h <;> rw [hk] at h <;> exact absurd h (by decide)
  | auth =>
    have hk : w.kind = W64 5 := henc
    have hn : w.goNodeCount = W64 4 := by simp [Workload.goNodeCount, hk]
    refine ⟨by rw [hn]; decide, by rw [hn]; decide, fun h => ?_, fun h => ?_⟩
    · rcases h with h | h <;> rw [hk] at h <;> exact absurd h (by decide)
    · rw [hk] at h; exact absurd h (by decide)
  | _ =>
    have hk := henc
    simp only [typed.Workload.Encodes] at hk
    have hn : w.goNodeCount = W64 0 := by simp [Workload.goNodeCount, hk]
    refine ⟨by rw [hn]; decide, by rw [hn]; decide, fun h => ?_, fun h => ?_⟩
    · rcases h with h | h <;> rw [hk] at h <;> exact absurd h (by decide)
    · rw [hk] at h; exact absurd h (by decide)

/-- **A well-formed deployment's workloads** satisfy `wlPure`: from their typed encodings and `BoundsOk`. -/
theorem wellFormed_wlPure {d : Deployment} (hw : d.WellFormed) {w : Workload} (hm : w ∈ d.workloads) :
    wlPure w := by
  obtain ⟨h1, h2, h3, h4⟩ := wellFormed_wlPure_counts hw hm
  refine ⟨h1, h2, h3, h4, fun h => ?_⟩
  obtain ⟨t, he, hwf⟩ := hw
  obtain ⟨-, -, -, hws, -⟩ := he
  have hb : ∀ tw ∈ t.workloads, tw.BoundsOk := by grind [typed.Deployment.WellFormed]
  obtain ⟨tw, htw, henc⟩ := forall₂_mem_right hws w hm
  have hbw := hb tw htw
  cases tw with
  | leasing c o =>
    obtain ⟨-, hc, -⟩ := henc
    simp only [typed.Workload.BoundsOk] at hbw
    omega
  | _ =>
    exfalso
    simp only [typed.Workload.Encodes, h] at henc
    revert henc; try decide
    try (intro henc; exact absurd henc.1 (by decide))

/-- The client addresses of a well-formed deployment's members are plain endpoints. -/
theorem members_plain {d : Deployment} (Hd : d.WellFormed) :
    plainEndpoints (d.members.map Member.client) := by
  obtain ⟨hne, -⟩ := Hd.members
  refine ⟨fun h => hne (List.map_eq_nil_iff.1 h), fun ep hep => ?_⟩
  obtain ⟨m, hm', rfl⟩ := List.mem_map.1 hep
  apply addrOk_plainEndpoint
  apply Hd.addrs.2
  simp only [Deployment.addrs]
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, hm', by simp⟩)

/-- The rotated client addresses of a well-formed deployment are plain endpoints. -/
theorem rotateL_plain {d : Deployment} (Hd : d.WellFormed) (c : Nat) :
    plainEndpoints (rotateL (d.members.map Member.client) c) :=
  plainEndpoints_rotateL (members_plain Hd) c

end pure

/-! ## The shares -/

section shares
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.raft.v3.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [ρ : RemoteGS]

/-- **A lease workload's share**: a view `Γ` of the cluster whose lease facts hold at every client address
(`leaseMember`), with auth off (#84 part 2, group L: the lease entries of `etcdSvc` are the auth-off ones). -/
def leaseShare (P : DistView → Prop) (eps : List GoString) : IProp GF :=
  iprop(∃ Γ : DistView, ⌜Γ.auth = false ∧ P Γ⌝ ∗ [∗list] a ∈ eps, leaseMember (Gg := Gg) Γ a)

/-- **A granting lease workload's share** (kinds 8, 9; #90, ledger 2026-12-08): `leaseShare`'s, with the client's
lease right at the view's KV names (`kvLeaseRight`, the auth-off grant's: what the start's clients' invariant
`kvHalfInv` gives). -/
def leaseGrantShare (P : DistView → Prop) (eps : List GoString) : IProp GF :=
  iprop(∃ Γ : DistView, ⌜Γ.auth = false ∧ P Γ⌝ ∗ kvLeaseRight Γ.kv ∗
    [∗list] a ∈ eps, leaseMember (Gg := Gg) Γ a)

/-- **A writer machine's share** (watch's client machines, at the global ghost state): a view `Γ`
with auth off whose members serve every endpoint, and `addr` serving the writer service at `Γ`. The machine's
local and pure parts of `nodeWatchPre` are the boot's (`nodeWatchPre_of`). -/
def writerNodePre (addr : GoString) (eps : List GoString) : IProp GF :=
  iprop(∃ Γ : DistView, ⌜Γ.auth = false⌝ ∗ membersAt (Gg := Gg) eps Γ ∗
    svcAddr (Gg := Gg) (writerSvcG (Gg := Gg) Γ) addr)

/-- One cluster-wide hash relation and the actual Maintenance table at
each endpoint. Each concurrent loop can borrow the same registrations. -/
def maintShare (eps : List GoString) : IProp GF :=
  iprop(∃ (Γ : DistView) (H : w64 → w64 → w32 → IProp GF),
    ⌜Γ.auth = false ∧ eps ≠ [] ∧ ∀ ep ∈ eps, addrOk ep = true⌝ ∗
    (∀ _ : GooseLocalGS GF, maintHashAgree H) ∗ [∗list] ep ∈ eps, ∃ (mid : w64) (fl : Nat → IProp GF), etcdAddrAtMaintW ep Γ none mid H fl)

/-- Health can observe revisions through the shared half. Locks alone
receives the right to update that half for both sessions. -/
def locksShare (eps : List GoString) : IProp GF :=
  iprop(∃ (Γ : DistView) (σ : KVState) (γs : GName),
    ⌜Γ.auth = false ∧ Γ.kv.lm = .revocable ∧ (∀ a b : w64, Γ.ls a = Γ.ls b → a = b) ∧
      σ.changes = [[]] ∧ KMStateOk σ⌝ ∗ membersAt (Gg := Gg) eps Γ ∗
      kvHalfAt (Gg := Gg) Γ.kv γs ∗ ghostVar γs (1 : Qp).half σ)

/-- **Workload `w`'s orchestrator share** (see the file header). -/
def wlShare (w : Workload) (eps ns : List GoString) : IProp GF :=
  if w.kind = W64 0 then kvOrchPreNs (Gg := Gg) eps ns w.ops
  else if w.kind = W64 1 then watchShare (Gg := Gg) (writersShare (Gg := Gg)) eps ns
  else if w.kind = W64 2 then cacheShare (Gg := Gg) eps ns w.ops
  else if w.kind = W64 3 then compactShare (Gg := Gg) eps
  else if w.kind = W64 4 then putgetShare (Gg := Gg) eps
  else if w.kind = W64 5 then authShare (Gg := Gg) eps ns
  else if w.kind = W64 6 then authLeaseShare (Gg := Gg) eps
  else if w.kind = W64 7 then leaseShare (Gg := Gg) (fun _ => True) eps
  else if w.kind = W64 8 then
    leaseGrantShare (Gg := Gg) (fun Γ => Γ.kv.lm = .revocable ∧ ∀ a b : w64, Γ.ls a = Γ.ls b → a = b) eps
  else if w.kind = W64 9 then
    leaseGrantShare (Gg := Gg) (fun Γ => Γ.kv.lm = .revocable ∧ ∀ a b : w64, Γ.ls a = Γ.ls b → a = b) eps
  else if w.kind = W64 10 then durableShare (Gg := Gg) eps
  -- (#101 item 10) the moveLeader workload's share is Maintenance's: every member's endpoint at the Maintenance
  -- table, which serves `Status` and `MoveLeader` too; (#102 item 10) so is the downgrade workload's, for `Status`
  -- and `Downgrade`
  else if w.kind = W64 11 ∨ w.kind = W64 14 ∨ w.kind = W64 18 then maintShare (Gg := Gg) eps
  else if w.kind = W64 12 then authAdminShare (Gg := Gg) eps
  else if w.kind = W64 19 then locksShare (Gg := Gg) eps
  else if w.kind = W64 21 then locksShare (Gg := Gg) eps
  else if w.kind = W64 13 then locksShare (Gg := Gg) eps
  else if w.kind = W64 16 then mirrorShare (Gg := Gg) eps
  else if w.kind = W64 15 then namingShare (Gg := Gg) eps
  else if w.kind = W64 20 then stmShare (Gg := Gg) eps
  else if w.kind = W64 22 then kubeShare (Gg := Gg) eps
  else if w.kind = W64 23 then quotaShare (Gg := Gg) eps
  else iprop(True)

/-- **Workload `w`'s orchestrator share at the members' health addresses `heps`** and graceful stops `sts` too (in the members'
order; #102 item 9): the health workload's `healthShare`, every other's `wlShare`. -/
def wlShareH (w : Workload) (eps heps : List GoString) (sts : List Bool) (ns : List GoString) : IProp GF :=
  if w.kind = W64 17 then healthShare (Gg := Gg) eps heps sts else wlShare (Gg := Gg) w eps ns

theorem wlShareH_health {w : Workload} {eps heps ns : List GoString} {sts : List Bool} (h : w.kind = W64 17) :
    wlShareH (Gg := Gg) w eps heps sts ns = healthShare (Gg := Gg) eps heps sts := by
  unfold wlShareH; rw [if_pos h]

theorem wlShareH_ne {w : Workload} {eps heps ns : List GoString} {sts : List Bool} (h : w.kind ≠ W64 17) :
    wlShareH (Gg := Gg) w eps heps sts ns = wlShare (Gg := Gg) w eps ns := by
  unfold wlShareH; rw [if_neg h]

/-- **Client machine `c`'s share in workload `w`** (see the file header), at the members' client addresses `eps`
**not rotated** (F7 S13, W-6's rotation gap): the kv and writer arms at `eps` rotated by `c` (what `NodeMain` hands
their machines); the auth arm `authNodePre addr eps` at `eps` itself (what `NodeMain` hands `principalOp`;
`NodeMainAuth`, linked in `DispatchLinked`). -/
def wlNodeShare (w : Workload) (c : w64) (addr : GoString) (eps : List GoString) : IProp GF :=
  if w.kind = W64 0 then kvNodePreNs (Gg := Gg) kvAll c addr (rotateL eps (sint.nat c))
  else if w.kind = W64 1 then writerNodePre (Gg := Gg) addr (rotateL eps (sint.nat c))
  else if w.kind = W64 2 then
    iprop(∃ γc : GName, kvNodePreT (Gg := Gg) cacheG (cacheT γc) c addr (rotateL eps (sint.nat c)))
  else if w.kind = W64 5 then authNodePre (Gg := Gg) addr eps
  else iprop(True)

/-! ### The arms (each a law, so that no caller unfolds the chain) -/

section arms
variable {w : Workload} {eps ns : List GoString}

theorem wlShare_kv (h : w.kind = W64 0) : wlShare (Gg := Gg) w eps ns = kvOrchPreNs (Gg := Gg) eps ns w.ops := by
  unfold wlShare; rw [if_pos h]

theorem wlShare_watch (h : w.kind = W64 1) :
    wlShare (Gg := Gg) w eps ns = watchShare (Gg := Gg) (writersShare (Gg := Gg)) eps ns := by
  unfold wlShare; rw [if_neg (by rw [h]; decide), if_pos h]

theorem wlShare_cache (h : w.kind = W64 2) :
    wlShare (Gg := Gg) w eps ns = cacheShare (Gg := Gg) eps ns w.ops := by
  unfold wlShare; rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_pos h]

theorem wlShare_compact (h : w.kind = W64 3) : wlShare (Gg := Gg) w eps ns = compactShare (Gg := Gg) eps := by
  unfold wlShare; rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_pos h]

theorem wlShare_putget (h : w.kind = W64 4) : wlShare (Gg := Gg) w eps ns = putgetShare (Gg := Gg) eps := by
  unfold wlShare; rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_pos h]

theorem wlShare_auth (h : w.kind = W64 5) : wlShare (Gg := Gg) w eps ns = authShare (Gg := Gg) eps ns := by
  unfold wlShare; rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_pos h]

theorem wlShare_authLease (h : w.kind = W64 6) : wlShare (Gg := Gg) w eps ns = authLeaseShare (Gg := Gg) eps := by
  unfold wlShare; rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_pos h]

theorem wlShare_leaseRead (h : w.kind = W64 7) :
    wlShare (Gg := Gg) w eps ns = leaseShare (Gg := Gg) (fun _ => True) eps := by
  unfold wlShare; rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_pos h]

theorem wlShare_leaseCatchup (h : w.kind = W64 8) :
    wlShare (Gg := Gg) w eps ns =
      leaseGrantShare (Gg := Gg) (fun Γ => Γ.kv.lm = .revocable ∧ ∀ a b : w64, Γ.ls a = Γ.ls b → a = b) eps := by
  unfold wlShare; rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_pos h]

theorem wlShare_leaseExpiry (h : w.kind = W64 9) :
    wlShare (Gg := Gg) w eps ns =
      leaseGrantShare (Gg := Gg) (fun Γ => Γ.kv.lm = .revocable ∧ ∀ a b : w64, Γ.ls a = Γ.ls b → a = b) eps := by
  unfold wlShare; rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_pos h]

theorem wlShare_durable (h : w.kind = W64 10) : wlShare (Gg := Gg) w eps ns = durableShare (Gg := Gg) eps := by
  unfold wlShare; rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_pos h]

theorem wlShare_maint (h : w.kind = W64 11 ∨ w.kind = W64 14 ∨ w.kind = W64 18) :
    wlShare (Gg := Gg) w eps ns = maintShare (Gg := Gg) eps := by
  rcases h with h | h | h <;> simp [wlShare, h]

theorem wlShare_authAdmin (h : w.kind = W64 12) :
    wlShare (Gg := Gg) w eps ns = authAdminShare (Gg := Gg) eps := by
  simp [wlShare, h]

theorem wlShare_locks (h : w.kind = W64 13) :
    wlShare (Gg := Gg) w eps ns = locksShare (Gg := Gg) eps := by
  simp [wlShare, h]

theorem wlShare_recipes (h : w.kind = W64 19) :
    wlShare (Gg := Gg) w eps ns = locksShare (Gg := Gg) eps := by
  simp [wlShare, h]

theorem wlShare_leasing (h : w.kind = W64 21) :
    wlShare (Gg := Gg) w eps ns = locksShare (Gg := Gg) eps := by
  simp [wlShare, h]

theorem wlShare_mirror (h : w.kind = W64 16) : wlShare (Gg := Gg) w eps ns = mirrorShare (Gg := Gg) eps := by
  simp [wlShare, h]

theorem wlShare_naming (h : w.kind = W64 15) : wlShare (Gg := Gg) w eps ns = namingShare (Gg := Gg) eps := by
  simp [wlShare, h]

theorem wlShare_stm (h : w.kind = W64 20) : wlShare (Gg := Gg) w eps ns = stmShare (Gg := Gg) eps := by
  simp [wlShare, h]

theorem wlShare_kube (h : w.kind = W64 22) : wlShare (Gg := Gg) w eps ns = kubeShare (Gg := Gg) eps := by
  simp [wlShare, h]

theorem wlShare_quota (h : w.kind = W64 23) : wlShare (Gg := Gg) w eps ns = quotaShare (Gg := Gg) eps := by
  simp [wlShare, h]

theorem wlShare_other (h : ¬ kindKnown w.kind) : wlShare (Gg := Gg) w eps ns = iprop(True) := by
  unfold wlShare
  iterate 11 rw [if_neg (fun he => h (by rw [he]; decide))]
  rw [if_neg (fun he => h (by rcases he with he | he | he <;> (rw [he]; decide)))]
  repeat' rw [if_neg (fun he => h (by rw [he]; decide))]

variable {c : w64} {addr : GoString}

theorem wlNodeShare_kv (h : w.kind = W64 0) :
    wlNodeShare (Gg := Gg) w c addr eps = kvNodePreNs (Gg := Gg) kvAll c addr (rotateL eps (sint.nat c)) := by
  unfold wlNodeShare; rw [if_pos h]

theorem wlNodeShare_watch (h : w.kind = W64 1) :
    wlNodeShare (Gg := Gg) w c addr eps = writerNodePre (Gg := Gg) addr (rotateL eps (sint.nat c)) := by
  unfold wlNodeShare
  rw [if_neg (by rw [h]; decide), if_pos h]

theorem wlNodeShare_cache (h : w.kind = W64 2) :
    wlNodeShare (Gg := Gg) w c addr eps =
      iprop(∃ γc : GName, kvNodePreT (Gg := Gg) cacheG (cacheT γc) c addr (rotateL eps (sint.nat c))) := by
  unfold wlNodeShare
  rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_pos h]

theorem wlNodeShare_auth (h : w.kind = W64 5) :
    wlNodeShare (Gg := Gg) w c addr eps = authNodePre (Gg := Gg) addr eps := by
  unfold wlNodeShare
  rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_pos h]

theorem wlNodeShare_other (h0 : w.kind ≠ W64 0) (h1 : w.kind ≠ W64 1) (h2 : w.kind ≠ W64 2)
    (h5 : w.kind ≠ W64 5) : wlNodeShare (Gg := Gg) w c addr eps = iprop(True) := by
  unfold wlNodeShare; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h5]

end arms

/-- **The orchestrator machine `j`'s share**: `wlShareH` of workload `j` at the members' client and health addresses and the
workload's client machines, when the deployment has a workload `j` (otherwise the program returns at once). -/
def orchShareF (d : Deployment) (j : w64) : IProp GF :=
  if 0 ≤ sint.Z j then
    match d.workloads[sint.nat j]?, d.nodes[sint.nat j]? with
    | some w, some ns => wlShareH (Gg := Gg) w (d.members.map Member.client) (d.members.map Member.health)
        (d.members.map Member.mayStop) ns
    | _, _ => iprop(True)
  else iprop(True)

/-- **The `n`-th client machine's share**: `wlNodeShare` at its workload, its index `c` in it, its address,
and the members' client addresses (`wlNodeShare` rotates them by `c` where its arm needs it), when the deployment
has an `n`-th client machine (otherwise the program returns at once). -/
def nodeShareF (d : Deployment) (n : w64) : IProp GF :=
  if 0 ≤ sint.Z n then
    match d.nodeList[sint.nat n]? with
    | some (w, c, a) => wlNodeShare (Gg := Gg) w (W64 c) a (d.members.map Member.client)
    | none => iprop(True)
  else iprop(True)

/-- **Law**: workload `j`'s share, when the deployment has a workload `j`. -/
theorem orchShareF_eq (d : Deployment) (j : w64) (w : Workload) (ns : List GoString) (h0 : 0 ≤ sint.Z j)
    (hw : d.workloads[sint.nat j]? = some w) (hns : d.nodes[sint.nat j]? = some ns) :
    orchShareF (Gg := Gg) d j =
      wlShareH (Gg := Gg) w (d.members.map Member.client) (d.members.map Member.health)
        (d.members.map Member.mayStop) ns := by
  unfold orchShareF; rw [if_pos h0, hw, hns]

/-- **Law**: the `n`-th client machine's share, when the deployment has an `n`-th client machine. -/
theorem nodeShareF_eq (d : Deployment) (n : w64) (w : Workload) (c : Nat) (a : GoString) (h0 : 0 ≤ sint.Z n)
    (hn : d.nodeList[sint.nat n]? = some (w, c, a)) :
    nodeShareF (Gg := Gg) d n = wlNodeShare (Gg := Gg) w (W64 c) a (d.members.map Member.client) := by
  unfold nodeShareF; rw [if_pos h0, hn]

end shares

/-! ## A writer machine's share, with its local and pure parts -/

section onMachine
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- **`nodeWatchPre` from the writer machine's share** and the machine's level token, at the boot's pure
facts. -/
theorem nodeWatchPre_of (addr : GoString) (eps : List GoString) (hV : Nonempty (WEnv GF))
    (htb : threadBound GF ≤ 2 ^ 30) (hpl : plainEndpoints eps)
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) :
    levelTok 0 ∗ writerNodePre (Gg := hG.goose_globalGS) addr eps ⊢ nodeWatchPre addr eps := by
  iintro ⟨Hlt, Hw⟩
  iunfold writerNodePre at Hw
  icases Hw with ⟨%Γ, %Hauth, #Hm, #Ha⟩
  iunfold nodeWatchPre
  iframe Hlt
  iexists Γ
  isplitr
  · ipureintro; exact ⟨Hauth, hV, htb, hpl, hAs⟩
  isplitl []
  · iexact Hm
  · iexact Ha

end onMachine

end etcd_dist
end EtcdGrove
end Perennial

end
