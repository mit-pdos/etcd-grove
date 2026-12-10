/-
**The cluster's peer URLs, as the request path needs them** (lease 7(b), Phase A, 2026-12-09; ledger
"2026-12-09 — lease 7(b)", coordinator-E #84 7554080062, 7554089587). Lean-first.
* `srvClusterDir cl dir` (persistent): the cluster `cl` at members' URLs `U` (`isRaftClusterU`) that are the
  directory's (`U k = some us → us = dir k`). `Finalize` makes the cluster's lock invariant at exactly that `U`
  (the first start's `bootGo.memMap`, a restart's image `mem'`); `bootOk`/`bootOkR` keep it (`#Hrcd`).
* `srvPeerUrlsPlain cl` (persistent): the cluster at members' URLs that are all `types.plainPeerURL`
  (`http://` and a host:port, no path): `srvPeersOk`'s, for the forwarding loops of `EtcdServer.LeaseRenew` and
  `EtcdServer.PromoteMember` (through `waitLeader`). From `srvClusterDir` and the directory's `netDirOk`.
  (Phase B, after the one-triple: the `γn` form, with `peerAddrsOk`.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Defs
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The cluster's members' peer URLs are the directory's** (persistent): the cluster `cl` at the URLs `U`,
each member's the directory's. -/
def srvClusterDir (cl : Loc) (dir : w64 → List GoString) : IProp GF :=
  iprop(∃ U, membership.isRaftClusterU cl U ∗ ⌜∀ k us, U k = some us → us = dir k⌝)

instance srvClusterDir_persistent (cl : Loc) (dir : w64 → List GoString) :
    Persistent (srvClusterDir (GF := GF) cl dir) := by
  unfold srvClusterDir; infer_instance

/-- **The cluster's members' peer URLs are plain** (persistent): the cluster `cl` at the URLs `U`, every one a
`types.plainPeerURL`. -/
def srvPeerUrlsPlain (cl : Loc) : IProp GF :=
  iprop(∃ U, membership.isRaftClusterU cl U ∗
    ⌜∀ k us u, U k = some us → u ∈ us → types.plainPeerURL u⌝)

instance srvPeerUrlsPlain_persistent (cl : Loc) :
    Persistent (srvPeerUrlsPlain (GF := GF) cl) := by
  unfold srvPeerUrlsPlain; infer_instance

/-- **Plain from the directory's**: a directory whose URLs are plain (`netDirOk`'s third conjunct) makes the
cluster's plain. -/
theorem srvPeerUrlsPlain_of_dir (cl : Loc) (dir : w64 → List GoString)
    (hd : ∀ (id : w64) (s : GoString), s ∈ dir id → types.plainPeerURL s) :
    srvClusterDir (GF := GF) cl dir ⊢ srvPeerUrlsPlain cl := by
  iunfold srvClusterDir
  iunfold srvPeerUrlsPlain
  iintro ⟨%U, #Hc, %HU⟩
  iexists U
  iframe Hc
  ipureintro
  intro k us u hk hu
  rw [HU k us hk] at hu
  exact hd k u hu

/-- **The cluster, forgetting its URLs**. -/
theorem srvClusterDir_isRaftCluster (cl : Loc) (dir : w64 → List GoString) :
    srvClusterDir (GF := GF) cl dir ⊢ membership.isRaftCluster cl := by
  iunfold srvClusterDir
  iintro ⟨%U, #Hc, -⟩
  iunfold membership.isRaftCluster
  iexists U
  iexact Hc

end defs

end EtcdGrove
end Perennial

end
