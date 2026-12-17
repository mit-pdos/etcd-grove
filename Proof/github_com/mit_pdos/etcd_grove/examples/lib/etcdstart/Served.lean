/-
**etcd's KV calls registered at a served member's address** (2026-10-22, D33). Lean-first (no Rocq
counterpart).

The ghost step putget's, linkv's, linkvtxn's, putget3's and linkv3's `Main`s took between `Listen`
and `go gs.Serve(l)`, once, for `Serve`'s caller's ghost step (`Serve.spec`'s `G`):
* `kv_served`: from `v3rpc.Server`'s and `Listen`'s results (`grpcUp`) and the request slots a
  started member leaves (`memberUp`'s raw stocks; the run pools built from them, per-type stage B3), the right
  to serve and etcd's `Put`, `Range`, `DeleteRange` and `Txn` at the address
  (`client.etcd_kv_started`);
* `grpcUp_noRefusal`: the member never refuses (the deployment's authentication off, `ρ.kv.au = false`, a voter: the members' axiom
  `etcd_noRefusal`, D29), which the examples whose clients retry take before `kv_served`;
* (#92, 2026-12-17) `kv_servedNR` (`ServedLinked.lean`): `kv_served` with the member's table flagging the KV
  methods (`client.etcd_kv_started_withNR`), so the KV calls never refuse (`etcdKVNRAt`, the flags a
  client reads), in place of `grpcUp_noRefusal` and its axiom.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.NoRefusal
public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVRest
public import Proof.go_etcd_io.etcd.client.v3.PerTypeLease
public import Proof.go_etcd_io.etcd.client.v3.ServerWatcher
public import Proof.go_etcd_io.etcd.client.v3.LeaseClient
public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuth
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.PerTypeWatch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRFacts
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServerR
public import Spec.go_etcd_io.raft.v3.MemoryStorage__Append
public import Spec.go_etcd_io.raft.v3.MemoryStorage__SetHardState
public import Spec.go_etcd_io.raft.v3.MemoryStorage__ApplySnapshot
public import Spec.go_etcd_io.raft.v3.MemoryStorage__Compact
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Lemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.NetErr
public import Spec.sort.SortAnyLess
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadRaft
public import Proof.go_etcd_io.etcd.pkg.v3.wait.TimeListIfc
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LessorOk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.LessorDerive
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerAllocOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AdminEntryOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyAllSnapLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RunAdapt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchStep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchClass
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthService
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.QuotaLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerLeaseRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerLeaseRevoke
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.QuotaLeaseLemmas
public import Proof.go_etcd_io.etcd.client.v3.KVServiceOn
public import Proof.go_etcd_io.etcd.client.v3.KeyOps
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcdstart

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section served
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **etcd's KV calls at `addr`** (persistent): `Put`, `Range`, `DeleteRange`, `Txn`, at the
server's views (`E`, the request names' read names `ρ.rd` and the read names `γr`) and the KV
server's cluster and member ids. -/
def etcdKVAt (addr : GoString) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (cid mid : w64) : IProp GF :=
  iprop(isGrpcRpcMd addr go!"/etcdserverpb.KV/Put" (client.etcdPutSpecE E ρ.rd cid mid) ∗
    isGrpcRpcMd addr go!"/etcdserverpb.KV/Range" (client.etcdRangeSpecE E γr cid mid) ∗
    isGrpcRpc addr go!"/etcdserverpb.KV/DeleteRange" (client.etcdDeleteSpec E ρ.rd cid mid) ∗
    isGrpcRpcMd addr go!"/etcdserverpb.KV/Txn" (client.etcdTxnSpecE E ρ.rd γr cid mid) ∗
    isGrpcRpc addr go!"/etcdserverpb.KV/Compact" (client.etcdCompactSpec E ρ.rd cid mid))

instance etcdKVAt_persistent (addr : GoString) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (cid mid : w64) : Persistent (etcdKVAt (GF := GF) addr E ρ γr cid mid) := by
  unfold etcdKVAt; infer_instance

/-- **`etcdKVAt` within the cluster's workload `wl`** (persistent; FIT (A) step 2, #81): `Put`, `DeleteRange`
(#81 7457510385) and `Txn` at their specs within `wl` (`client.etcdPutSpecEWl`, `client.etcdDeleteSpecWl`,
`client.etcdTxnSpecEWl`, `Put`'s and `Txn`'s with the error outcome), what a server whose handlers run at `wl`
registers. At `none`, `etcdKVAt` (`etcdKVAtW_none`). -/
def etcdKVAtW (wl : Option KVWl) (addr : GoString) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (cid mid : w64) : IProp GF :=
  iprop(isGrpcRpcMd addr go!"/etcdserverpb.KV/Put" (client.etcdPutSpecEWl E ρ.rd wl cid mid) ∗
    isGrpcRpcMd addr go!"/etcdserverpb.KV/Range" (client.etcdRangeSpecE E γr cid mid) ∗
    isGrpcRpc addr go!"/etcdserverpb.KV/DeleteRange" (client.etcdDeleteSpecWl E ρ.rd wl cid mid) ∗
    isGrpcRpcMd addr go!"/etcdserverpb.KV/Txn" (client.etcdTxnSpecEWl E ρ.rd γr wl cid mid) ∗
    isGrpcRpc addr go!"/etcdserverpb.KV/Compact" (client.etcdCompactSpec E ρ.rd cid mid))

instance etcdKVAtW_persistent (wl : Option KVWl) (addr : GoString) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (cid mid : w64) : Persistent (etcdKVAtW (GF := GF) wl addr E ρ γr cid mid) := by
  unfold etcdKVAtW; infer_instance

/-- At `none`, `etcdKVAtW` gives `etcdKVAt`. -/
theorem etcdKVAtW_none (addr : GoString) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (cid mid : w64) :
    etcdKVAtW (GF := GF) none addr E ρ γr cid mid ⊢ etcdKVAt addr E ρ γr cid mid := by
  iintro #H
  iunfold etcdKVAtW at H
  icases H with ⟨#H1, #H2, #H3, #H4, #H5⟩
  unfold etcdKVAt
  iframe #
  isplitl []
  · iapply (isGrpcRpcMd_mono_upd _ _ _ _ (client.etcdPutSpecEWl_none E ρ.rd cid mid)) $$ H1
  isplitl []
  · iapply (isGrpcRpc_mono _ _ _ _ (client.etcdDeleteSpecWl_none E ρ.rd cid mid)) $$ H3
  iapply (isGrpcRpcMd_mono_upd _ _ _ _ (client.etcdTxnSpecEWl_none E ρ.rd γr cid mid)) $$ H4

omit [HasExt idIssueExt] in
/-- **`etcdKVAt` is its five registrations** (`rfl`; lease-mono3's review r2, N1: the law a client
rewrites with, in place of unfolding the definition). -/
theorem etcdKVAt_eq (addr : GoString) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (cid mid : w64) :
    etcdKVAt (GF := GF) addr E ρ γr cid mid =
      iprop(isGrpcRpcMd addr go!"/etcdserverpb.KV/Put" (client.etcdPutSpecE E ρ.rd cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Range" (client.etcdRangeSpecE E γr cid mid) ∗
        isGrpcRpc addr go!"/etcdserverpb.KV/DeleteRange" (client.etcdDeleteSpec E ρ.rd cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Txn" (client.etcdTxnSpecE E ρ.rd γr cid mid) ∗
        isGrpcRpc addr go!"/etcdserverpb.KV/Compact" (client.etcdCompactSpec E ρ.rd cid mid)) :=
  rfl

/-- **etcd's KV registrations at the address are the member's** (`client.kvRegsAt`, what the
client's calls take, D44) when the request path's and the read loop's read names are one (a
started server's, `ρ.rd = γr`). -/
theorem etcdKVAt_regs (addr : GoString) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (cid mid : w64) (hρ : ρ.rd = γr) :
    etcdKVAt (GF := GF) addr E ρ γr cid mid ⊢
      client.kvRegsAt (⟨addr, E, γr, cid, mid⟩ : client.SrvAt GF) := by
  subst hρ
  iintro #H
  iunfold etcdKVAt at H
  unfold client.kvRegsAt
  iexact H

/-- **The member never refuses** (see the file header): `etcd_noRefusal` at `grpcUp`'s gRPC
server and listener. -/
theorem grpcUp_noRefusal (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (gs : Loc)
    (lis : GoInterface) (addr : GoString) (cid mid : w64) (R : v3rpc.WSrv GF)
    (hau : ρ.kv.au = false) :
    isServerReqM ρ.kv.au s E ρ ∗ grpcUp s E ρ γr wl gs lis addr cid mid R ⊢
      grpcUp s E ρ γr wl gs lis addr cid mid R ∗ ⌜noRefusalAt addr⌝ := by
  iintro ⟨#Hreq, Hup⟩
  iunfold grpcUp at Hup
  icases Hup with ⟨%C, %q, %p, %pw, %il, %im, %iu, %ims, %is, %svcs, %regs, %sregs, %HC,
    #Hgc, Hgsn, #Hq, #Hkvs, #Hws, #Hil, #Him, #Hiu, #Hims, #His, Hlg, Hbemu, Hgo,
    Hleft, #Hlu, #Hics, #Hunr⟩
  -- (phase 7's switch, SW1) the axiom binds the server to its listener; a bound one has its
  -- certificate already
  ihave ⟨Hgsn, %Hnr⟩ : iprop(grpcSrvAtLis gs lis addr [il, im, iu] [ims, is] svcs regs sregs ∗
      ⌜noRefusalAt addr⌝) $$ [Hgsn]
  · icases Hgsn with (⟨Hgsn, Hlis⟩ | Hb)
    · iapply (EtcdGrove.etcd_noRefusal addr gs q p s lis E ρ [il, im, iu]
        [ims, is] svcs regs sregs HC.2.2.1 hau)
      iframe Hgsn Hlis; iframe #
    · iexact Hb
  ihave Hgsn : iprop((grpcSrvNew gs [il, im, iu] [ims, is] svcs regs sregs ∗ netListenerAt lis addr) ∨
      (grpcSrvAtLis gs lis addr [il, im, iu] [ims, is] svcs regs sregs ∗ ⌜noRefusalAt addr⌝))
    $$ [Hgsn]
  · iright; iframe Hgsn; ipureintro; exact Hnr
  isplitl
  · iunfold grpcUp
    iexists C, q, p, pw, il, im, iu, ims, is, svcs, regs, sregs
    iframe; iframe #
    ipureintro; exact HC
  ipureintro; exact Hnr

/-- **The server's watch facts, as the watch path names them** (R9, the `lean` merge: v3rpc's
`SrvW` of the server at its apply environment `E`, read names `γr` and auth mode `on`): the store's
handle and names, the store invariant's namespace, the certified bounds of the notified log
(`srvApi.histLb`, what `client.srvKVFacts` ties `W.histLb` to) and the compaction permits
(`srvApi.crevOk`). -/
def srvWOf (E : apply.AEnv GF) (γr : ReadNames) (on : Bool) : v3rpc.SrvW GF :=
  ⟨E.kv, E.γ, srvApi.kvsN, srvApi.histLb γr on E.γs, srvApi.crevOk γr⟩

/-- **The raw stocks a started member leaves for its gRPC runs** (per-type stage B3, 2026-11-11;
`memberUp`'s, written once for `kv_served`, `kv_lease_served` and the watch servers): the server's
serving stock (`srvServeStock`: the revocation's built part, the run pool's raw readers of the store
and `bemu`) and the read loop's readers for the run pool (`srvRunReadStock`), from which the serve
step builds the gRPC run pool (`srvRunPool_init`). Until B3: 64 reader slots of each kind, from which
the served theorems' caller-chosen slots were made. -/
def kvServeStocks (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(srvServeStock s E ∗ srvRunReadStock s γr)

/-- **The run pools, built at the serve step** (per-type stage B3): `srvRunPool_init` on the stocks,
at any mask. -/
theorem kvServeStocks_pools (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (Em : CoPset) :
    kvServeStocks (GF := GF) s E γr ⊢ |={Em}=> srvRunPool s E γr ∗ srvRevokeBuilt s E := by
  iintro H
  unfold kvServeStocks
  imod (srvRunPool_init s E γr Em) $$ H with ⟨#Hrp, -, #Hb⟩
  imodintro
  iframe #

end served

section memberUp
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **A started member, for serving** (N6, 2026-11-06; what `Serve`, `v3rpc.Server` and the
examples' ghost steps take of `memberUp`): at its apply environment `E` (agreeing with `E₀`, auth
off), configuration `cfg` (with the logger `lg`, no tracer options, no progress-notify interval) and
wait-registry name `γw`, the request and read views, the serving facts, the `GoAttach` resources, an
`lgMu` and a `bemu` reader slot, the watchable store's built part (`srvWatchBuilt`), the raw stocks
the gRPC run pools are built from (`kvServeStocks`, per-type stage B3), the partitioner's part (`srvPeerCtl`) and the lease
subsystem's reader side (`srvLeaseRd`). The rest of `memberUp` (the right to stop it, the read
loop's other slots) is dropped. The examples reach `memberUp` through this law and `memberUp_stop`, never its body, so that
a new conjunct of `memberUp` changes only these laws' proofs. -/
theorem memberUp_served (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc)
    (γn : NetNames GF) (id : w64) (m : lease.Mode) :
    memberUp (GF := GF) s ρ E₀ lg γn id m ⊢
      ∃ (E : apply.AEnv GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γw : GName),
        ⌜envAgree E E₀ ∧ ρ.kv.au = false ∧ (∃ γa, E.authMode = .on γa) ∧ cfg.Logger' = lg ∧
          (cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false) ∧ cfg.WatchProgressNotifyInterval' = 0 ∧
          cfg.MaxTxnOps' = W64 128⌝ ∗
        isServerReqM ρ.kv.au s E { ρ with wait := γw } ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
        srvServeFacts s E cfg ∗
        srvGoRes s ∗ srvLgReader s ∗ srvBemuReader s ∗ srvWatchBuilt s E ∗
        kvServeStocks s E ρ.rd ∗
        srvPeerCtl γn s id ∗ srvLeaseRd s E m := by
  iintro Hup
  iunfold memberUp at Hup
  icases Hup with ⟨%E, %cfg, %γw, %HEc, Hstk, Hrun, #Hreq, #Hrd, #Hlb, Hgo, Hlg3, -, #Hwb, #Hsf, Hbemu,
    Hctl, #HLR, -⟩
  iexists E, cfg, γw
  isplitr; · ipureintro; exact HEc
  iframe Hreq Hrd Hlb Hsf Hgo Hlg3 Hbemu Hwb Hctl HLR
  unfold kvServeStocks
  iframe Hstk Hrun

/-- **A started member's TLS fallback, off** (#92, 2026-12-17): the configuration field
`ClientCertAuthEnabled` of a started member is `false` (`NewServer.spec`'s post at `newServer`'s
literal, kept through `memberBuilt`), persistent, beside the member itself: what `kv_servedNR` takes
besides `memberUp_served`'s. -/
theorem memberUp_cca (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc)
    (γn : NetNames GF) (id : w64) (m : lease.Mode) :
    memberUp (GF := GF) s ρ E₀ lg γn id m ⊢
      memberUp s ρ E₀ lg γn id m ∗ srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false := by
  iintro Hup
  iunfold memberUp at Hup
  icases Hup with ⟨%E, %cfg, %γw, %HEc, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14,
    #Hcca⟩
  isplitl [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14]
  · iunfold memberUp
    iexists E, cfg, γw
    isplitr; · ipureintro; exact HEc
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    iframe
    iframe #
  · iexact Hcca

/-- **A member started with auth on, from its parts** (N6, 2026-11-06; `memberUpOn`'s introduction,
for a starter outside the package, authkv's `startServer`): its conjuncts (per-type stage B2: with
the gRPC run pool's raw stocks), the views in its mode (`E.authOn`, `true`). (Until per-type stage
B3, 2026-11-11, also the reader stocks the gRPC runs took, 64 of each kind, and the watch service's
reader tokens, `srvWatchReaders`.) -/
theorem memberUpOn_intro (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc)
    (γn : NetNames GF) (id : w64) (γa : auth.AuthNames) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γw : GName) (m : lease.Mode := .none) :
    ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧ cfg.Logger' = lg ∧ (cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false) ∧
        cfg.WatchProgressNotifyInterval' = 0 ∧
      cfg.MaxTxnOps' = W64 128⌝ ∗
      srvServeStock s E ∗ srvRunReadStock s ρ.rd ∗
      isServerReqM E.authOn s E { ρ with wait := γw } ∗ isServerReadM E.authOn s E ρ.rd ∗
      srvAuthLb s E ∗ srvWatchBuilt s E ∗ srvServeFacts s E cfg ∗
      srvGoRes s ∗ srvLgReader s ∗ srvBemuReader s ∗
      ([∗list] _x ∈ List.replicate memberReadN (), srvReadReader s ρ.rd) ∗
      srvPeerCtl γn s id ∗ □ (srvTLSId s -∗ False) ∗ srvAuthStoreOn s E.authMode E.RD ∗ srvLeaseRd s E m ⊢
    memberUpOn (GF := GF) s ρ E₀ lg γn id γa m := by
  iintro ⟨%HEc, H⟩
  have hon : E.authOn = true := by unfold apply.AEnv.authOn; rw [HEc.2.1]; rfl
  irevert H
  rw [hon]
  iintro ⟨Hstk, Hrun, #Hreq, #Hrd, #Hlb, #Hwb, #Hsf, Hgo, Hlg3, Hbemu, Hrslots, Hctl, #Htls, #HBF, #Hlrd⟩
  iunfold memberUpOn
  iexists E, cfg, γw
  isplitr; · ipureintro; exact HEc
  isplitl [Hstk]; · iexact Hstk
  isplitl [Hrun]; · iexact Hrun
  iframe Hreq Hrd Hlb Hwb Hsf Htls HBF Hlrd
  iframe

/-- **A member started with auth on, for serving** (N6, 2026-11-06; `memberUp_served`'s): what
`Serve` and authkv's ghost steps take of `memberUpOn`, the views in its mode (`E.authOn`, which is `true`: what `Serve` takes), the store's range
check (`srvAuthLb`), the TLS fallback off, the auth store's `Authenticate` side and (auth-lease S4) the
lessor's reader side at the lease mode (`srvLeaseRd`) besides. -/
theorem memberUpOn_served (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc)
    (γn : NetNames GF) (id : w64) (γa : auth.AuthNames) (m : lease.Mode := .none) :
    memberUpOn (GF := GF) s ρ E₀ lg γn id γa m ⊢
      ∃ (E : apply.AEnv GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γw : GName),
        ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧ cfg.Logger' = lg ∧ (cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false) ∧
          cfg.WatchProgressNotifyInterval' = 0 ∧
      cfg.MaxTxnOps' = W64 128⌝ ∗
        isServerReqM E.authOn s E { ρ with wait := γw } ∗ isServerReadM E.authOn s E ρ.rd ∗
        srvAuthLb s E ∗ srvServeFacts s E cfg ∗
        srvGoRes s ∗ srvLgReader s ∗ srvBemuReader s ∗ srvWatchBuilt s E ∗
        kvServeStocks s E ρ.rd ∗
        srvPeerCtl γn s id ∗ □ (srvTLSId s -∗ False) ∗ srvAuthStoreOn s E.authMode E.RD ∗ srvLeaseRd s E m := by
  iintro Hup
  iunfold memberUpOn at Hup
  icases Hup with ⟨%E, %cfg, %γw, %HEc, Hstk, Hrun, #Hreq, #Hrd, #Hlb, Hgo, Hlg3, -, #Hwb, #Hsf,
    Hbemu, Hctl, #Htls, #HBF, #Hlrd⟩
  have hon : E.authOn = true := by unfold apply.AEnv.authOn; rw [HEc.2.1]; rfl
  iexists E, cfg, γw
  isplitr; · ipureintro; exact HEc
  rw [hon]
  iframe Hreq Hrd Hlb Hsf Hgo Hlg3 Hbemu Hwb Hctl Htls HBF Hlrd
  unfold kvServeStocks
  iframe Hstk Hrun

end memberUp

end etcdstart
end EtcdGrove
end Perennial
