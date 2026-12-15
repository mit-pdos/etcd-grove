/-
**What etcd's peer routes' constructors read of a started server** (#85 S2, 2026-12-05,
`notes/newpeerhandler-assembly.md` §2's last paragraph). Lean-first (no Rocq counterpart). No trusted text:
a definition and proved laws.

`srvPeerServeOk s E ρ` (sealed, persistent): the one persistent footprint `etcdhttp.NewPeerHandler(lg, s)`
takes beyond its request view (`NewPeerHandler_dist.spec`'s precondition), so that the statement names this, not
the member's whole `memberUpL`:
* `srvRunPool s E ρ.rd`: the gRPC run pool (level 3), which the hashKV and downgrade routes borrow from
  per request (the pool's item is their `mvccReaders E.γ 1 ∗ srvReadReader s ρ.rd ∗ srvBemuReader s`);
* `srvVerPool s E` gives the version route a reader slot paired with the backend's live flag.
* `srvLessorRd s γl ∗ lease.lessorRdPool γl` at the server's lessor name `γl = mvccLeases E.γ`: what
  `leasehttp.NewHandler` takes of the lessor (inside `s.LeaseHandler()`);
* `isServerReadM on s E ρ.rd` (some auth mode `on`): what `s.ApplyWaitCommit` takes (`NewHandler`'s `waitch`);
* `hkvSrvOk s E.γ`: what `s.HashKVHandler()` takes (the cluster's id, the KV);
* `dgSrvOk s ρ.rd F` (some read-side state function `F`): what `s.DowngradeEnabledHandler()` takes;
* `etcdhttp.verSrvOk s` (#85 h36, 2026-12-05): what the `/version` route's handler reads, the cluster field and its
  `Version()` contract (`clusterVersionMono`, which `NewServer` proves and `clusterVersionOk` carries).
`srvPeerServeOk_intro` builds it from a started server's request and read views, its lessor's reader side, the
run pool and `clusterVersionOk s` (all in `etcdstart.memberUpL`/`memberUpLK`/`memberUpOnL`); one elimination law per
conjunct. Not here: the `/members` route's cluster contract (`rcClusterOk`, on the `peermembers` branch).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVHandlerDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServe
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseCheck
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.VersionDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **What etcd's peer routes' constructors read of the started server `s`** (sealed; persistent; see the file
header). -/
@[no_expose] def srvPeerServeOk (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) : IProp GF :=
  iprop(srvRunPool s E ρ.rd ∗ srvVerPool s E ∗
    srvLessorRd s (mvcc.api.mvccLeases E.γ) ∗ lease.lessorRdPool (mvcc.api.mvccLeases E.γ) ∗
    (∃ on : Bool, isServerReadM on s E ρ.rd) ∗
    hkvSrvOk s E.γ ∗ (∃ F : List EntryModel → KVState, dgSrvOk s ρ.rd F) ∗
    etcdhttp.verSrvOk s)

instance srvPeerServeOk_persistent (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    Persistent (srvPeerServeOk (GF := GF) s E ρ) := by
  unfold srvPeerServeOk; infer_instance

/-- **`srvPeerServeOk` from a started server's views** (`memberUp*_req`): the request and read views at one auth
mode `on`, the lessor's reader side, the run pool, and the server's `clusterVersionOk` (#85 h36). -/
theorem srvPeerServeOk_intro (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isServerReqM (GF := GF) on s E ρ ∗ isServerReadM on s E ρ.rd ∗
      srvLessorRd s (mvcc.api.mvccLeases E.γ) ∗ lease.lessorRdPool (mvcc.api.mvccLeases E.γ) ∗
      srvRunPool s E ρ.rd ∗ srvVerPool s E ∗ clusterVersionOk s ⊢
    srvPeerServeOk s E ρ := by
  iintro ⟨#Hreq, #Hrd, #Hlr, #Hlp, #Hpool, #Hvpool, #Hcvo⟩
  ihave #Hreq' := (isServerReqM_split on s E ρ).1 $$ Hreq
  icases Hreq' with ⟨⟨%v, #Hf⟩, -⟩
  iunfold srvReqFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, -, -, -, -, #Het, #Htm, -, -, -, -, -, -, #Hcl, -, #Hpeers, -⟩
  iunfold srvPeersOk at Hpeers
  icases Hpeers with ⟨#Hcid, #Hrc, -⟩
  ihave #Hrd' := Hrd
  iunfold isServerReadM at Hrd'
  icases Hrd' with ⟨%rv, #Hrf⟩
  iunfold srvReadFieldsAtM at Hrf
  icases Hrf with ⟨#Hra, #Hrn, #Hkva, #Hmvcc, -⟩
  iunfold srvPeerServeOk
  iframe Hpool Hvpool Hlr Hlp
  isplitr
  · iexists on; iexact Hrd
  iunfold clusterVersionOk at Hcvo
  icases Hcvo with ⟨%clv, #Hclv, #Hcvm, -⟩
  isplitr
  · iunfold hkvSrvOk
    iexists v.cluster, v.cid, rv.kv
    iframe Hcl Hcid Hkva Hmvcc
  isplitr
  · iexists kvStM on ρ.rd.kv
    iunfold dgSrvOk
    iexists v.cluster, v.cid, v.electionTicks, v.tickMs, rv.read
    iframe Hcl Hrc Hcid Het Htm Hra Hrn
  iunfold etcdhttp.verSrvOk
  iexists clv
  iframe Hclv Hcvm

/-- The gRPC run pool, out of `srvPeerServeOk`. -/
theorem srvPeerServeOk_runPool (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    srvPeerServeOk (GF := GF) s E ρ ⊢ srvRunPool s E ρ.rd := by
  iintro #H
  iunfold srvPeerServeOk at H
  icases H with ⟨#H, -⟩
  iexact H

/-- The `/version` live-`bemu` pool, out of `srvPeerServeOk` (`/version` Stage C). -/
theorem srvPeerServeOk_verPool (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    srvPeerServeOk (GF := GF) s E ρ ⊢ srvVerPool s E := by
  iintro #H
  iunfold srvPeerServeOk at H
  icases H with ⟨-, #Hv, -⟩
  iexact Hv

/-- The lessor's reader side (`leasehttp.NewHandler`'s premises), out of `srvPeerServeOk`. -/
theorem srvPeerServeOk_lessor (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    srvPeerServeOk (GF := GF) s E ρ ⊢
      srvLessorRd s (mvcc.api.mvccLeases E.γ) ∗ lease.lessorRdPool (mvcc.api.mvccLeases E.γ) := by
  iintro #H
  iunfold srvPeerServeOk at H
  icases H with ⟨-, -, #Hl, #Hp, -⟩
  iframe Hl Hp

/-- The read view (`ApplyWaitCommit`'s premise), out of `srvPeerServeOk`. -/
theorem srvPeerServeOk_read (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    srvPeerServeOk (GF := GF) s E ρ ⊢ ∃ on : Bool, isServerReadM on s E ρ.rd := by
  iintro #H
  iunfold srvPeerServeOk at H
  icases H with ⟨-, -, -, -, #Hr, -⟩
  iexact Hr

/-- The hashKV handler's server facts (`HashKVHandler`'s premise), out of `srvPeerServeOk`. -/
theorem srvPeerServeOk_hkv (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    srvPeerServeOk (GF := GF) s E ρ ⊢ hkvSrvOk s E.γ := by
  iintro #H
  iunfold srvPeerServeOk at H
  icases H with ⟨-, -, -, -, -, #Hh, -⟩
  iexact Hh

/-- The downgrade handler's server facts (`DowngradeEnabledHandler`'s premise), out of `srvPeerServeOk`. -/
theorem srvPeerServeOk_dg (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    srvPeerServeOk (GF := GF) s E ρ ⊢ ∃ F : List EntryModel → KVState, dgSrvOk s ρ.rd F := by
  iintro #H
  iunfold srvPeerServeOk at H
  icases H with ⟨-, -, -, -, -, -, #Hd, -⟩
  iexact Hd

/-- The `/version` route's server facts (`versionHandler`'s premise), out of `srvPeerServeOk` (#85 h36). -/
theorem srvPeerServeOk_ver (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    srvPeerServeOk (GF := GF) s E ρ ⊢ etcdhttp.verSrvOk s := by
  iintro #H
  iunfold srvPeerServeOk at H
  icases H with ⟨-, -, -, -, -, -, -, #Hv⟩
  iexact Hv

end defs

end EtcdGrove
end Perennial

end
