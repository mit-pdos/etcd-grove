/-
**What `NewServer` leaves for serving** (D19g (b), 2026-10-18): the row of `NewServer.spec`'s
postcondition that `v3rpc.Server`'s premises (`grpcCfgOk`, the progress interval's field) and
`etcd_kv_started`'s request slots (`etcdGrpcSlot`) are derived from, with `Start`'s
postcondition (`v3rpc/ServeFromStart.lean`). Lean-first (no Rocq counterpart).

* `srvServeCfg s cfg` (persistent): the configuration fields `v3rpc.Server` and its callees read
  that `srvBuilt` does not hold (`Logger`, `QuotaBackendBytes`, `MaxTxnOps`,
  `WarningUnaryRequestDuration`, `Metrics`, `EnableDistributedTracing`, `TracerOptions`,
  `MaxConcurrentStreams`, and since J8a-3 `WatchProgressNotifyInterval`), at `cfg`'s values,
  read-only.
* `srvServeBuilt s E cfg`: those, the KV field as the watchable store `NewServer` built
  (`srvServeFacts`), a reader slot of `bemu` (`v3rpc.Server`'s) and `Start`'s two reader slots of
  `lgMu`. (Until per-type stage B3, 2026-11-11, also `K` reader slots each of `leadTimeMu`,
  `lgMu`, the auth store (`E.RD`), `bemu` and the store's reader tokens, one per request slot: the
  gRPC runs now borrow them from the server's run pools, `srvRunPool`.)
  (Until J8a-3, 2026-11-01, also the progress interval's field, owned: `NewWatchServer` wrote it;
  the fork's `NewWatchServer` keeps the adjusted interval local, and the field is read-only in
  `srvServeCfg`.)
* `replicate_takeN`, `replicate_sepL`: splitting and pairing replicated resources.
* (Per-type stage B2, 2026-11-11, r5 §3.2-§3.3 and §4.2) `srvServeStock s E`: the raw stocks
  `NewServer` hands out beside `srvServeBuilt` (the revocation's built part, `srvRevokePoolN`
  store tokens with `bemu` slots); `srvRunReadStock`, the read loop's
  share; the gRPC run pool `srvRunPool` (level 3), built from both (`srvRunPool_init`) at the serve step
  in process, and at `Start`, in the dist line (#85 S3, 2026-12-05: `etcdstart.memberUpL*` hold it, so that
  the peer server's routes borrow from it too).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBuild
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvReqRd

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

/-- **The configuration fields `v3rpc.Server` reads that `srvBuilt` does not hold** (persistent;
see the file header); (2026-10-31) the transaction budget within protobuf's recursion limit
(`v3rpc.maxTxnOpsOk`, `NewServer`'s configuration premise); (J8a-3) the progress interval; (2026-12-25) the gateway's flag, which
`embed.serveCtx.serve` reads. -/
def srvServeCfg (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  iprop(srvCfgFieldAddr s go!"Logger" ↦□ cfg.Logger' ∗
    srvCfgFieldAddr s go!"QuotaBackendBytes" ↦□ cfg.QuotaBackendBytes' ∗
    srvCfgFieldAddr s go!"MaxTxnOps" ↦□ cfg.MaxTxnOps' ∗
    ⌜v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps')⌝ ∗
    srvCfgFieldAddr s go!"WarningUnaryRequestDuration" ↦□ cfg.WarningUnaryRequestDuration' ∗
    srvCfgFieldAddr s go!"Metrics" ↦□ cfg.Metrics' ∗
    srvCfgFieldAddr s go!"EnableDistributedTracing" ↦□ cfg.EnableDistributedTracing' ∗
    srvCfgFieldAddr s go!"TracerOptions" ↦□ cfg.TracerOptions' ∗
    srvCfgFieldAddr s go!"MaxConcurrentStreams" ↦□ cfg.MaxConcurrentStreams' ∗
    srvCfgFieldAddr s go!"WatchProgressNotifyInterval" ↦□ cfg.WatchProgressNotifyInterval' ∗
    srvCfgFieldAddr s go!"EnableGRPCGateway" ↦□ cfg.EnableGRPCGateway')

instance srvServeCfg_persistent (s : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    Persistent (srvServeCfg (GF := GF) s cfg) := by
  unfold srvServeCfg; infer_instance

/-- **The facts `NewServer` leaves for serving** (persistent): the KV field as the watchable
store it built (strict M1, 2026-11-06: the API's handle, `srvWatchBuilt`'s; until then
`mvcc.isWatchableStore wsl E.s γ`), and the configuration fields `srvServeCfg`. -/
def srvServeFacts (s : Loc) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  iprop((∃ wsl : Loc,
      srvKVAddr s ↦□ (interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #wsl : GoInterface) ∗
      ⌜E.kv = interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore.ty) #wsl⌝ ∗
      □ mvcc.api.isMvcc E.kv E.γ) ∗
    srvServeCfg s cfg)

instance srvServeFacts_persistent (s : Loc) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    Persistent (srvServeFacts (GF := GF) s E cfg) := by
  unfold srvServeFacts; infer_instance

/-- (J8a-3) **The progress interval's field, read-only** (`v3rpc.Server`'s premise). -/
theorem srvServeFacts_interval (s : Loc) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    srvServeFacts (GF := GF) s E cfg ⊢
      srvCfgFieldAddr s go!"WatchProgressNotifyInterval" ↦□ cfg.WatchProgressNotifyInterval' := by
  iintro #H
  iunfold srvServeFacts at H
  icases H with ⟨-, #H⟩
  iunfold srvServeCfg at H
  icases H with ⟨-, -, -, -, -, -, -, -, -, #H, -⟩
  iexact H

/-- (2026-12-25) **The gateway's flag, read-only** (`embed.serveCtx.serve`'s premise). -/
theorem srvServeFacts_gateway (s : Loc) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    srvServeFacts (GF := GF) s E cfg ⊢ srvCfgFieldAddr s go!"EnableGRPCGateway" ↦□ cfg.EnableGRPCGateway' := by
  iintro #H
  iunfold srvServeFacts at H
  icases H with ⟨-, #H⟩
  iunfold srvServeCfg at H
  icases H with ⟨-, -, -, -, -, -, -, -, -, -, #H⟩
  iexact H

/-- **What `NewServer` leaves for serving** (see the file header). -/
def srvServeBuilt (s : Loc) (E : apply.AEnv GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    IProp GF :=
  iprop(srvServeFacts s E cfg ∗ srvBemuReader s ∗ srvLgReader s ∗ srvLgReader s)

/-- **What a request of a serving member reads the store with** (#102 item 6, 2026-12-27): a reader token of the store,
and one of the store's `Rev` slots, for the calls that read no storage (`KV.Rev` of a reply's header, a watch stream's
calls). A member that serves gRPC never stops (`goNeverStops`), so its requests keep the readers for good
(`srvReqRd_never`); one that may stop lends them to attached handlers only (`EtcdServer.attach`). -/
def srvReqReader (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(mvcc.api.mvccReaders E.γ 1 ∗ mvcc.api.mvccRevSlots E.γ 1)

/-- **The serving stocks `NewServer` hands out raw** (per-type stage B2, 2026-11-11; r5 §3.2 and
§4.2): the revocation's built part (`srvRevokeBuilt`, persistent: the inner pool `I` of
`leadTimeMu` and `E.RD` a gRPC run borrows at level 2, `srvRevokeBuilt_innerBorrow`, and `raftPool`
at level 1, `srvRevokeBuilt_raftPool`); and `srvRevokePoolN` copies of a `Rev` slot with a reader slot of `bemu`, plus a
second slot with known backend and live names for the version pool. The store's reader tokens and the live flag's share
come from `Start`, as tickets (`srvReqRdTicket`; #102 item 6, 2026-12-27, until then from here), at the serve step
(`srvRunPool_init`). -/
def srvServeStock (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(srvRevokeBuilt s E ∗
    ([∗list] _x ∈ List.replicate srvRevokePoolN (),
      iprop((mvcc.api.mvccRevSlots E.γ 1 ∗ srvBemuReader s) ∗ srvBemuReaderAt s E.γbe E.γlv)))

/-- **What `Start` lends its caller for the requests** (#102 item 6, 2026-12-27): for each request thread, the right to
borrow a request reader and a reader slot of `wgMu` (`attach`'s), at the server's names `γg`. -/
def srvServeTickets (s : Loc) (E : apply.AEnv GF) (γg : GoNames) : IProp GF :=
  iprop(([∗list] _x ∈ List.replicate srvRevokePoolN (), srvReqRdTicket γg E.γ E.γlv) ∗
    [∗list] _x ∈ List.replicate srvRevokePoolN (), srvWgReaderAt s γg)

/-- **What a started member serves gRPC with** (#102 item 6, 2026-12-27): its stop right given up (`goNeverStops`), and
the tickets. -/
def srvServeLoans (s : Loc) (E : apply.AEnv GF) (γg : GoNames) : IProp GF :=
  iprop(goNeverStops γg ∗ srvServeTickets s E γg)

/-- **The read loop's reader slots a started member keeps for its gRPC runs** (per-type stage B2,
r5 §3.2's row `readMu`): `srvRevokePoolN` of them, the run pool's other raw stock
(`srvRunPool_init`), carved from `start`'s by `etcdstart`'s `memberUp`. -/
def srvRunReadStock (s : Loc) (γr : ReadNames) : IProp GF :=
  iprop([∗list] _x ∈ List.replicate srvRevokePoolN (), srvReadReader s γr)

/-- The gRPC run pool's namespace. -/
def srvRunN : Namespace := nroot .@ "srvRun"

/-- The `/version` live-`bemu` pool's namespace (`/version` Stage C). -/
def srvVerN : Namespace := nroot .@ "srvVer"

/-- **The `/version` route's live-`bemu` pool** (`/version` Stage C; level 4; persistent): a named `bemu` reader slot
paired with a share of the server's live flag `E.γlv = false` (refuting `bemuP`'s closed case so `StorageVersion`
always sees an open backend) and a reader slot of `wgMu` (`attach`'s; #102 item 6, 2026-12-27), on a server that never
stops. Borrowed with level 4 of the request's thread token, leaving level 0 free for the
backend's `rdPool` and level 5 for `attach`. Built alongside `srvRunPool` (`srvRunPool_init`). -/
def srvVerPool (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(∃ (γ : GName) (γg : GoNames), goNeverStops γg ∗ threadPool.isThreadPoolL srvVerN 4 γ
    iprop((srvBemuReaderAt s E.γbe E.γlv ∗ dghostVar E.γlv (DFrac.own lvPoolShare) false) ∗ srvWgReaderAt s γg))

instance srvVerPool_persistent (s : Loc) (E : apply.AEnv GF) :
    Persistent (srvVerPool (GF := GF) s E) := by
  unfold srvVerPool; infer_instance

/-- **A server that serves gRPC** (#102 item 6, 2026-12-27; persistent): it never stops (`srvVerPool`'s `goNeverStops`,
with slots of `wgMu` to borrow), and the thread levels its requests borrow with exist. `v3rpc.Server` hands
`grpcServer.Stop` to `StopServing` with it, which never runs it. -/
def srvServes (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(⌜srvLevels (GF := GF)⌝ ∗ srvVerPool s E)

instance srvServes_persistent (s : Loc) (E : apply.AEnv GF) : Persistent (srvServes (GF := GF) s E) := by
  unfold srvServes; infer_instance

theorem srvServes_intro (s : Loc) (E : apply.AEnv GF) (HL : srvLevels (GF := GF)) :
    srvVerPool (GF := GF) s E ⊢ srvServes s E := by
  unfold srvServes
  iintro #H
  iframe H
  ipureintro; exact HL

/-- **`Start`'s tickets for a caller that builds the request pools itself** (`srvServeKit_pools`): with the store's
readers timeless (the store's `mvcc.api.persistent.law`, `Start`'s), which takes them out of the loans' invariants. -/
def srvServeKit (s : Loc) (E : apply.AEnv GF) (γg : GoNames) : IProp GF :=
  iprop(⌜∀ γ n, Timeless (mvcc.api.mvccReaders (GF := GF) γ n)⌝ ∗ srvServeTickets s E γg)

/-- `Start`'s kit on a server whose stop right was given up. -/
def srvServeOpen (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(∃ γg : GoNames, goNeverStops γg ∗ srvServeKit s E γg)

/-- **The gRPC run pool** (per-type stage B2, r5 §3.3: level 3; persistent): a request's reader
(`srvReqReader`), a reader slot of the read loop's lock and one of `bemu`, which a KV or lease run (and the watch
loops) borrows with level 3 of its thread token (`threadPool.borrowL`). Built from the raw stocks
(`srvRunPool_init`: r5's D6) at the serve step in process, and at `Start` in the dist line (#85 S3:
`etcdstart.wp_Start_builtL` and its variants, for `memberUpL*`, whose peer routes borrow from it). Not sealed: the gRPC adapters are generic in the
pools (r5 §3.4). -/
def srvRunPool (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(∃ γ : GName, threadPool.isThreadPoolL srvRunN 3 γ
    iprop(srvReqReader s E ∗ srvReadReader s γr ∗ srvBemuReader s))

instance srvRunPool_persistent (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    Persistent (srvRunPool (GF := GF) s E γr) := by
  unfold srvRunPool; infer_instance

end defs

section runPool
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The revocation's built part, out of the raw stocks** (persistent; the stock kept): what a gRPC
run borrows the inner pool `I` from at level 2 (`srvRevokeBuilt_innerBorrow`) and `raftPool` at
level 1 (`srvRevokeBuilt_raftPool`). -/
theorem srvServeStock_built (s : Loc) (E : apply.AEnv GF) :
    srvServeStock (GF := GF) s E ⊢ srvRevokeBuilt s E ∗ srvServeStock s E := by
  iintro Hst
  iunfold srvServeStock at Hst
  icases Hst with ⟨#Hb, Hp⟩
  iframe Hb
  iunfold srvServeStock
  iframe Hb Hp

/-- (#102 item 6, 2026-12-27) **The request pools of a member that may stop** (`Config.StopAfter`: it serves its peers'
and its health routes, no gRPC), persistent: as `srvRunPool` (level 3) and `srvVerPool` (level 4), with a reader's ticket
for each request thread, which it redeems while attached (`srvStoreRight_take`), in place of the reader and the flag's
share. -/
def srvStopPools (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(∃ (γ γv : GName) (γg : GoNames),
    threadPool.isThreadPoolL srvRunN 3 γ
      iprop((srvReqRdTicket γg E.γ E.γlv ∗ mvcc.api.mvccRevSlots E.γ 1) ∗ srvReadReader s γr ∗ srvBemuReader s) ∗
    threadPool.isThreadPoolL srvVerN 4 γv
      iprop(srvBemuReaderAt s E.γbe E.γlv ∗ srvWgReaderAt s γg))

instance srvStopPools_persistent (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    Persistent (srvStopPools (GF := GF) s E γr) := by
  unfold srvStopPools; infer_instance

/-- **The request pools of a started member** (persistent), at either kind (`nv`: it never stops). -/
def srvReqPools (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (nv : Bool) : IProp GF :=
  if nv then iprop(srvRunPool s E γr ∗ srvVerPool s E) else srvStopPools s E γr

instance srvReqPools_persistent (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (nv : Bool) :
    Persistent (srvReqPools (GF := GF) s E γr nv) := by
  cases nv <;> simp only [srvReqPools, srvStopPools, Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- The pools of a member that never stops are the gRPC run's two. -/
theorem srvReqPools_never (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvReqPools (GF := GF) s E γr true ⊣⊢ srvRunPool s E γr ∗ srvVerPool s E := by
  simp only [srvReqPools, ↓reduceIte]; exact .rfl

/-- **The gRPC run pool and `/version` live-`bemu` pool, from the raw stocks** (per-type stage B2, r5 §3.3;
`/version` Stage C): `threadPool.initL` at level 3 over `srvServeStock`'s stocks, `srvRunReadStock` and the readers
`Start` lent, kept for good (`srvServeLoans`); the bound
`threadBound GF ≤ srvRevokePoolN + 1` from the built part (`srvRevokeBuilt_bound`). The built part comes back. -/
theorem srvRunPool_init (hT : ∀ γ n, Timeless (mvcc.api.mvccReaders (GF := GF) γ n)) 
    (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γg : GoNames) :
    srvServeStock (GF := GF) s E ∗ srvRunReadStock s γr ∗ srvServeLoans s E γg ⊢
      |={⊤}=> srvRunPool s E γr ∗ srvVerPool s E ∗ srvRevokeBuilt s E := by
  iintro ⟨Hst, Hrd, Hln⟩
  iunfold srvServeStock at Hst
  icases Hst with ⟨#Hb, Hp⟩
  iunfold srvServeLoans at Hln
  icases Hln with ⟨#Hnv, Hln⟩
  iunfold srvServeTickets at Hln
  icases Hln with ⟨Htk, Hwg⟩
  imod srvReqRd_neverN hT γg E.γ E.γlv srvRevokePoolN $$ [Htk] with HR
  · iframe Htk Hnv
  ihave HR := replicate_mono (srvReqRd E.γ E.γlv)
    iprop(mvcc.api.mvccReaders E.γ 1 ∗ dghostVar E.γlv (DFrac.own lvPoolShare) false) srvRevokePoolN
    (by unfold srvReqRd; exact .rfl) $$ HR
  icases BigSepL.bigSepL_sep_eqv.1 $$ HR with ⟨HR, Hlv⟩
  icases BigSepL.bigSepL_sep_eqv.1 $$ Hp with ⟨Hp, Hv⟩
  ihave %Hbd := srvRevokeBuilt_bound s E $$ Hb
  iunfold srvRunReadStock at Hrd
  -- (paired at the elements' own forms, then rearranged element by element: no bare `iframe`
  -- over these `srvRevokePoolN`-long lists)
  ihave Hpr := replicate_pair iprop(mvcc.api.mvccRevSlots E.γ 1 ∗ srvBemuReader s)
    (srvReadReader s γr) srvRevokePoolN $$ [Hp Hrd]
  · isplitl [Hp]
    · iexact Hp
    · iexact Hrd
  ihave Hpr := replicate_pair (mvcc.api.mvccReaders E.γ 1)
    iprop((mvcc.api.mvccRevSlots E.γ 1 ∗ srvBemuReader s) ∗ srvReadReader s γr) srvRevokePoolN $$ [HR Hpr]
  · isplitl [HR]
    · iexact HR
    · iexact Hpr
  ihave Hpr := replicate_mono
    iprop(mvcc.api.mvccReaders E.γ 1 ∗ (mvcc.api.mvccRevSlots E.γ 1 ∗ srvBemuReader s) ∗ srvReadReader s γr)
    iprop(srvReqReader s E ∗ srvReadReader s γr ∗ srvBemuReader s) srvRevokePoolN
    (by unfold srvReqReader; iintro ⟨H0, ⟨H1, H2⟩, H3⟩; iframe H0 H1 H2 H3) $$ Hpr
  ihave Hv := replicate_pair (srvBemuReaderAt (GF := GF) s E.γbe E.γlv)
    (dghostVar E.γlv (DFrac.own lvPoolShare) false) srvRevokePoolN $$ [Hv Hlv]
  · isplitl [Hv]
    · iexact Hv
    · iexact Hlv
  ihave Hv := replicate_pair
    iprop(srvBemuReaderAt (GF := GF) s E.γbe E.γlv ∗ dghostVar E.γlv (DFrac.own lvPoolShare) false)
    (srvWgReaderAt s γg) srvRevokePoolN $$ [Hv Hwg]
  · isplitl [Hv]
    · iexact Hv
    · iexact Hwg
  imod threadPool.initL srvRunN 3
      iprop(srvReqReader s E ∗ srvReadReader s γr ∗ srvBemuReader s) ⊤ srvRevokePoolN
      (by simp only [srvRevokePoolN, backend.rdPoolN] at Hbd ⊢; omega) $$ Hpr with ⟨%γ, #Hpool⟩
  imod threadPool.initL srvVerN 4
      iprop((srvBemuReaderAt s E.γbe E.γlv ∗ dghostVar E.γlv (DFrac.own lvPoolShare) false) ∗ srvWgReaderAt s γg)
      ⊤ srvRevokePoolN
      (by simp only [srvRevokePoolN, backend.rdPoolN] at Hbd ⊢; omega) $$ Hv with ⟨%γv, #Hvpool⟩
  imodintro
  isplitr
  · iunfold srvRunPool
    iexists γ
    iexact Hpool
  isplitr
  · iunfold srvVerPool
    iexists γv, γg
    iframe Hnv
    iexact Hvpool
  iexact Hb

/-- `srvRunPool_init` from `Start`'s kit, the stop right given up. -/
theorem srvServeOpen_pools (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvServeStock (GF := GF) s E ∗ srvRunReadStock s γr ∗ srvServeOpen s E ⊢
      |={⊤}=> srvRunPool s E γr ∗ srvVerPool s E ∗ srvRevokeBuilt s E := by
  iintro ⟨Hst, Hrd, Ho⟩
  iunfold srvServeOpen at Ho
  icases Ho with ⟨%γg, #Hn, Hk⟩
  iunfold srvServeKit at Hk
  icases Hk with ⟨%hT, Htk⟩
  imod srvRunPool_init hT s E γr γg $$ [Hst Hrd Htk] with ⟨#Hr, #Hv, #Hb⟩
  · iunfold srvServeLoans; iframe Hst Hrd Hn Htk
  imodintro
  iframe #

/-- **A store reader** of a server whose stop right was given up, for a caller that reads in process. -/
theorem srvServeOpen_reader (s : Loc) (E : apply.AEnv GF) :
    srvServeOpen (GF := GF) s E ⊢ |={⊤}=> mvcc.api.mvccReaders E.γ 1 := by
  iintro Ho
  iunfold srvServeOpen at Ho
  icases Ho with ⟨%γg, #Hn, Hk⟩
  iunfold srvServeKit at Hk
  icases Hk with ⟨%hT, Htk⟩
  iunfold srvServeTickets at Htk
  icases Htk with ⟨Htk, -⟩
  icases replicate_takeN _ 1 srvRevokePoolN (by unfold srvRevokePoolN backend.rdPoolN; omega) $$ Htk with ⟨Ht, -⟩
  have h1 : ([∗list] _x ∈ List.replicate 1 (), srvReqRdTicket (GF := GF) γg E.γ E.γlv) ⊢ srvReqRdTicket γg E.γ E.γlv := by
    rw [show List.replicate 1 () = [()] from rfl]
    exact BigSepL.bigSepL_singleton.1
  ihave Ht := h1 $$ Ht
  imod srvReqRd_never hT γg E.γ E.γlv $$ [Ht] with HR
  · iframe Ht Hn
  iunfold srvReqRd at HR
  icases HR with ⟨HR, -⟩
  imodintro
  iexact HR

/-- **The pools of a member that may stop**, from the raw stocks and the tickets (`srvRunPool_init`'s, the stop right
kept). -/
theorem srvStopPools_init (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γg : GoNames) :
    srvServeStock (GF := GF) s E ∗ srvRunReadStock s γr ∗ srvServeTickets s E γg ⊢
      |={⊤}=> srvStopPools s E γr ∗ srvRevokeBuilt s E := by
  iintro ⟨Hst, Hrd, Hln⟩
  iunfold srvServeStock at Hst
  icases Hst with ⟨#Hb, Hp⟩
  iunfold srvServeTickets at Hln
  icases Hln with ⟨Htk, Hwg⟩
  icases BigSepL.bigSepL_sep_eqv.1 $$ Hp with ⟨Hp, Hv⟩
  ihave %Hbd := srvRevokeBuilt_bound s E $$ Hb
  iunfold srvRunReadStock at Hrd
  ihave Hpr := replicate_pair iprop(mvcc.api.mvccRevSlots E.γ 1 ∗ srvBemuReader s)
    (srvReadReader s γr) srvRevokePoolN $$ [Hp Hrd]
  · isplitl [Hp]
    · iexact Hp
    · iexact Hrd
  ihave Hpr := replicate_pair (srvReqRdTicket γg E.γ E.γlv)
    iprop((mvcc.api.mvccRevSlots E.γ 1 ∗ srvBemuReader s) ∗ srvReadReader s γr) srvRevokePoolN $$ [Htk Hpr]
  · isplitl [Htk]
    · iexact Htk
    · iexact Hpr
  ihave Hpr := replicate_mono
    iprop(srvReqRdTicket γg E.γ E.γlv ∗ (mvcc.api.mvccRevSlots E.γ 1 ∗ srvBemuReader s) ∗ srvReadReader s γr)
    iprop((srvReqRdTicket γg E.γ E.γlv ∗ mvcc.api.mvccRevSlots E.γ 1) ∗ srvReadReader s γr ∗ srvBemuReader s)
    srvRevokePoolN (by iintro ⟨H0, ⟨H1, H2⟩, H3⟩; iframe H0 H1 H2 H3) $$ Hpr
  ihave Hv := replicate_pair (srvBemuReaderAt (GF := GF) s E.γbe E.γlv) (srvWgReaderAt s γg) srvRevokePoolN $$ [Hv Hwg]
  · isplitl [Hv]
    · iexact Hv
    · iexact Hwg
  imod threadPool.initL srvRunN 3
      iprop((srvReqRdTicket γg E.γ E.γlv ∗ mvcc.api.mvccRevSlots E.γ 1) ∗ srvReadReader s γr ∗ srvBemuReader s)
      ⊤ srvRevokePoolN
      (by simp only [srvRevokePoolN, backend.rdPoolN] at Hbd ⊢; omega) $$ Hpr with ⟨%γ, #Hpool⟩
  imod threadPool.initL srvVerN 4 iprop(srvBemuReaderAt s E.γbe E.γlv ∗ srvWgReaderAt s γg) ⊤ srvRevokePoolN
      (by simp only [srvRevokePoolN, backend.rdPoolN] at Hbd ⊢; omega) $$ Hv with ⟨%γv, #Hvpool⟩
  imodintro
  isplitr
  · iunfold srvStopPools
    iexists γ, γv, γg
    iframe Hpool
    iexact Hvpool
  iexact Hb

/-- **The request pools of a started member**, at the kind it chooses: at `nv = true` its stop right given up. -/
theorem srvReqPools_init (hT : ∀ γ n, Timeless (mvcc.api.mvccReaders (GF := GF) γ n)) (s : Loc) (E : apply.AEnv GF)
    (γr : ReadNames) (γg : GoNames) (nv : Bool) :
    srvServeStock (GF := GF) s E ∗ srvRunReadStock s γr ∗ srvServeTickets s E γg ∗
      (if nv then goNeverStops γg else iprop(True)) ⊢
      |={⊤}=> srvReqPools s E γr nv ∗ srvRevokeBuilt s E := by
  cases nv
  · simp only [srvReqPools, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨H1, H2, H3, -⟩
    iapply srvStopPools_init s E γr γg
    isplitl [H1]
    · iexact H1
    isplitl [H2]
    · iexact H2
    · iexact H3
  · simp only [srvReqPools, ↓reduceIte]
    iintro ⟨H1, H2, H3, #Hn⟩
    imod srvRunPool_init hT s E γr γg $$ [H1 H2 H3] with ⟨#Hr, #Hv, #Hb⟩
    · isplitl [H1]
      · iexact H1
      isplitl [H2]
      · iexact H2
      iunfold srvServeLoans
      isplitr
      · iexact Hn
      · iexact H3
    imodintro
    iframe Hr Hv Hb

end runPool

end EtcdGrove
end Perennial
