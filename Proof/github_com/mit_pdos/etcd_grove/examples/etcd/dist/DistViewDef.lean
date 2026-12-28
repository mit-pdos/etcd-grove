/- Lean-first (no Rocq counterpart).

**The cluster's view** (`DistView`; trusted text, moved from `S2Interim.lean` unchanged, #84 part 2 AO3): below the
auth-on table's entries (`SvcOnDefs.lean`), which are written over it and which `S2Interim.lean`'s table imports.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net

/-! ## The view (O1, option B: `notes/etcd-dist-plan.md` §18.3) -/

/-- **What a client's statements read of the cluster** (O1, option B, `notes/etcd-dist-plan.md` §18.3): a
Lean value the deployment's start chooses before any machine runs, never stored in ghost state, so no
member publishes anything and nothing about it changes across a restart.

* `kv`: the cluster's KV names (`ClusterNames.γk`, `clusterAllocN`'s). Every incarnation of every member
  has KV names `kvCongr` to them (a first start's by `memberBoot_of_slice`, a restart's by
  `restartNames`), and `Serve_dist` serves the table at `Γ` only for such a member.
* `ls mid`: member `mid`'s lessor history name. `Serve_dist` serves the table at `Γ` only for a member whose
  lessor is at `Γ.ls mid` (`memberUpL`/`memberUpOnL`, F7 step 3, 2026-11-26: `NewServer_dist` takes the name from
  the start, P-L1); the lease contracts read it. The starts that allocate no lessor slot set it to a constant
  (`ClusterNames.lsNone`).
* `auth`: the cluster's auth mode. `etcdSvc` has etcd's KV entries (never refusing: a write is sent at
  most once) for `auth = false` only (interim, until nomode N4); `Serve_dist` serves a member whose auth mode
  is the view's (`memberUpL` with auth off, `memberUpOnL` with auth on).
* `au mid`: member `mid`'s auth names (F7, 2026-11-26, the approved design's P-A1, `notes/etcd-dist-f7.md`).
  No axiom reads it yet: the auth-on drafts (`AuthViewDist.lean`) read it, sound because `Serve_dist` requires
  the member's auth store at `Γ.au mid` with auth on (`memberUpOnL`, F7 step 3, 2026-11-26; the review
  `notes/axiom-review/f7-a.md`); the starts without auth names set it to a constant (`ofKV`, `auNone`).
* `lp L g` (#90 S5, 2026-12-07, coordinator-E #90 7468010031; per grant since coordinator-E's phase-2 decision 1,
  2026-12-07): the promise names of lease `L`'s grant `g` (the `g`-th grant of the id `L` in the cluster's applied
  history, counted from 0), a mono-list of real times per grant (`validUntil Γ L g X`, `LeaseValidUntil.lean`). No axiom reads it yet: `etcdLeaseGrantSpecLiveW`'s
  promise (approved (a), to land with the etcd pin bump to stage B's fix) will, with the start allocating the
  names (one mono-list per lease); the starts that allocate none set it to a constant (`ofKV`, `view`).
* `rt L g` (#90, 2026-12-07, coordinator-E #90 7469419173; per grant, phase-2 decision 1): the revoke right of lease
  `L`'s grant `g`, an exclusive token (`revokeTok Γ L g`, `LeaseValidUntil.lean`) minted by that grant's success and
  consumed by `Revoke`'s spec. Per grant, not per id: etcd grants an id again once its lease is gone, and a per-id
  token minted at each grant would exist twice. No axiom reads it yet; the starts set it to a constant until they
  allocate one token per grant. -/
structure DistView [GooseExts] where
  kv : KVNames
  ls : w64 → GName
  auth : Bool
  au : w64 → EtcdGrove.auth.AuthNames
  lp : w64 → Nat → GName := fun _ _ => 0
  rt : w64 → Nat → GName := fun _ _ => 0
  /-- (#84 Part T2, coordinator-E 7727465826, option (a′); `Option`, #84 7727556924) **The cluster's raft cluster**,
  whose committed log (fillers included) a token's physical index is read in (`tokCmtV`, `TokCmt.lean`):
  `ClusterNames.view` sets it to `some c.γ.cl`. Every incarnation of every member has raft names
  `{ c.γ with reg := r }` (first start and restart), so its committed log is at this name; `Serve_dist` takes the tie
  `Γ.cl = some ρ.rd.raft.raft.cl` with auth on. `none` (the default) at a start that allocates no cluster: such a view
  binds no token. On the view, not on `KVNames`, which must stay countable (`SrvLate`'s slot) where `Cluster` is
  not. -/
  cl : Option Cluster := none

/-- **The auth-off view at the KV names `γk`**, its lessor names a constant until P-L1 and its auth names a
constant until P-A1's start (no contract reads either yet): a start's view (`ClusterNames.view`). -/
def DistView.ofKV [GooseExts] (γk : KVNames) : DistView :=
  ⟨γk, fun _ => 0, false, fun _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, fun _ _ => 0, fun _ _ => 0, none⟩


end etcd_dist
end EtcdGrove
end Perennial
