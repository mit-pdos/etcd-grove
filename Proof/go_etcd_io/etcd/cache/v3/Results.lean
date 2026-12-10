/-
The exported results of etcd's `cache` package, restated at top level, with the trust base of
each printed in the build log (`#print axioms`): what the cache proofs come to, in one file.
Every Go function of the package has a `Spec`/`Proof` pair and a linked result
(`Link.lean`, generated); the results below are the ones a client of the package uses.

* **`New`** (`cache_New`): from a client of etcd for the prefix (`isEtcdClient`, the trust
  boundary about the client) and options, `New` returns either `nil` and an error (a rejected
  configuration) or a cache (`isCacheFields`, every field) with its handles (`cacheHandles`):
  the readers `Get` needs, the slots `Watch` needs, the handles `WaitForNextResync` needs, the
  token `Close` needs; its three loops (resync, watch, progress requests) run.
* **`Get`** (`cache_Get`): the answer is etcd's state at the revision asked for (the header
  revision for `0`; `isEtcdKvs`), restricted to the requested range; a linearizable request is at least as fresh
  as etcd was when it started (`cacheGetResult`).
* **`Watch`** (`cache_Watch`) and **its delivery theorem** (`cache_Watch_delivery`): every
  prefix of the responses the caller receives on the returned channel is a `cacheWatchLog`, and
  such a log is, unless the request was rejected, exactly etcd's events under the key range from
  the start revision on, in order, with no gap and no duplicate, each batch certified by etcd's
  step from the previous one (`EtcdStep`), each progress notification quiet (nothing under the
  prefix after the last batch at or below it, up to its revision: `watchProgressQuiet`), possibly
  ended by a compaction's cancel after everything below the compaction revision.
* `WaitForRevision`, `WaitForNextResync`, `Close`, `Ready`, `WaitReady`, `RequestProgress`: the
  remaining methods of `Cache`.
* **The cache over etcd's client and server** (`cache_end_to_end_client`, unit K3): `New` for a
  client that is etcd's client (a real `*kv`, etcd's client watcher) over etcd's server, the
  trust boundary about the client discharged (`client.isEtcdClient_of_server`): the results
  above then speak of etcd's server (`v3rpc.etcdModelOfServer E`); and for the client
  `clientv3.New` returns (`cache_end_to_end_new`, from `isNewClient`).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Link
public import Proof.go_etcd_io.etcd.client.v3.KMClient
public import Proof.go_etcd_io.etcd.client.v3.InvClientNewResult
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.go_etcd_io.etcd.client.v3.Results

@[expose] public section

-- `#print axioms` prints the axioms by their full names: shortening each name to the
-- shortest unambiguous one in this environment took most of this module's build (25s of
-- 31s for the server's `txn/Results.lean`).
set_option pp.fullNames true

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.cache.v3

section results
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.cache.v3.Assumptions]

/-- `New(client, prefix, opts...)` (`Spec/go_etcd_io/etcd/cache/v3/New.lean`). -/
theorem cache_New [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : New.spec (GF := GF) (hG := hG) := wp_New

/-- `c.Get(ctx, key, opts...)` (`Spec/go_etcd_io/etcd/cache/v3/Cache__Get.lean`). -/
theorem cache_Get [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : Cache.Get.spec (GF := GF) (hG := hG) := Cache.wp_Get

/-- `c.Watch(ctx, key, opts...)` (`Spec/go_etcd_io/etcd/cache/v3/Cache__Watch.lean`). -/
theorem cache_Watch : Cache.Watch.spec (GF := GF) (hG := hG) := Cache.wp_Watch

/-- **The `Watch` delivery theorem.** A log `L` of responses received from a `Watch` on
`[key, rangeEnd)` from `sr` (a `cacheWatchLog`: what `cache_Watch`'s channel and
`wp_cacheWatch_receive` give a consumer) is one of:
* the demux's delivery to the watch: its events are exactly the events of etcd's batches `bs`
  whose keys are in the range, in order (no gap, no duplicate), the log in order (`SentOrdered`),
  the batches each of one revision, increasing, and each certified by etcd's step from at most
  the previous one (`certChain (etcdStepCert pfx) p₀ bs`), and for `sr ≠ 0` all at or above
  `sr` with `p₀ < sr` (nothing etcd did from `sr` on is missing); and each progress notification
  quiet (`watchProgressQuiet`: at a positive revision `p`, etcd had no event under the prefix after
  the last batch of `bs` at or below `p`, up to `p`). Margins: for `sr = 0` the first batch's
  `p₀` is unknown to the client, so a notification before any batch says nothing; a sub-range
  watch's `bs` includes batches with no event in its range;
* such a delivery, complete below a compaction revision `n`, followed by the compaction's
  cancel response (its progress notifications' quiet fact not kept: closed logs drop it);
* the single cancel response of a rejected request. -/
theorem cache_Watch_delivery (pfx key rangeEnd : GoString) (sr : w64) (L : List RespModel) :
    cacheWatchLog (GF := GF) (etcdStepCert pfx) (some (keyPredForRange key rangeEnd)) sr L ⊢
      (∃ (bs : List Batch) (p₀ : Int),
        ⌜eventsOf L = bs.flatten.filter (fun e => keyPredForRange key rangeEnd e.key) ∧
          SentOrdered L ∧ StreamOk bs ∧
          (sr ≠ W64 0 → p₀ < sint.Z sr ∧ ∀ b ∈ bs, sint.Z sr ≤ sint.Z (batchRev b))⌝ ∗
        certChain (etcdStepCert pfx) p₀ bs ∗ watchProgressQuiet pfx p₀ bs L) ∨
      (∃ (L0 : List RespModel) (n : w64) (bs : List Batch) (p₀ : Int),
        ⌜L = L0 ++ [cancelModel n] ∧
          eventsOf L0 = bs.flatten.filter (fun e => keyPredForRange key rangeEnd e.key) ∧
          SentOrdered L0 ∧ StreamOk bs ∧ (∀ b ∈ bs, sint.Z (batchRev b) < sint.Z n) ∧
          (sr ≠ W64 0 → p₀ < sint.Z sr ∧ ∀ b ∈ bs, sint.Z sr ≤ sint.Z (batchRev b))⌝ ∗
        certChain (etcdStepCert pfx) p₀ bs) ∨
      ⌜∃ r, L = [r] ∧ r.canceled = true ∧ r.events = []⌝ := by
  unfold cacheWatchLog
  iintro (H | ⟨%L0, %n, %HL, H⟩ | %H)
  · ileft
    iapply cacheWatch_delivery pfx key rangeEnd sr L $$ H
  · iright; ileft
    icases cacheWatch_delivery_compacted pfx key rangeEnd sr n L0 $$ H with
      ⟨%bs, %p₀, %Hf, Hc⟩
    iexists L0, n, bs, p₀
    iframe Hc
    ipureintro
    exact ⟨HL, Hf⟩
  · iright; iright
    ipureintro; exact H

/-- `c.WaitForRevision(ctx, rev)`. -/
theorem cache_WaitForRevision [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : Cache.WaitForRevision.spec (GF := GF) (hG := hG) :=
  Cache.wp_WaitForRevision

/-- `c.WaitForNextResync(ctx)`. -/
theorem cache_WaitForNextResync : Cache.WaitForNextResync.spec (GF := GF) (hG := hG) :=
  Cache.wp_WaitForNextResync

/-- `c.Close()`. -/
theorem cache_Close : Cache.Close.spec (GF := GF) (hG := hG) := Cache.wp_Close

end results

/-! ## etcd's cache over etcd's client (unit K3, 2026-10-18)

`New` of etcd's `cache` package (`cache_New`, `cache/v3/Results.lean`), for a client of etcd that
is etcd's client over etcd's server (`isEtcdClient_of_server`, `CacheClient.lean`): the cache's
contract about its client (`isEtcdClient`) discharged at the server's model, so the cache's
results (`cache_Get`, `cache_Watch`, `cache_Watch_delivery`) are about etcd's server. -/

section cache_client
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [es_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]

/-- **etcd's cache over etcd's client, end to end** (K3; D48 over the client's specs):
`New(cl, pfx, opts...)` for a client `cl` whose `KV` field is a `*kv` of etcd's KV `γ.kv` (`isKv`,
`kv.Get.spec`'s) and whose `Watcher` field is a client watcher of it (`isKvWatcher`,
`watcher.Watch.spec`'s), for a non-empty prefix, returns what `New` returns
(`newCacheResult`) at the clients' model of etcd over its KV state (`client.etcdModelOfKV γ`, with
the adapter's invariant `kmInv γ`, `client.kmInv_alloc` from the KV state's half): the cache's
`Get`s and `Watch`es then speak of etcd's KV state. -/
theorem cache_end_to_end_client [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (cl w api : Loc) (γ : client.KMNames) (dup : Bool)
    (pfx : GoString) (hp : pfx ≠ [])
    (hpl : pfx.length ≤ 2 ^ 28) (sl : GoSlice)
    (gs : List (Config → Config)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.cache.v3 ∗ context.isClosedchanInit ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        isPkgInit (PROP := IProp GF) pkg_id.context ∗
        clientKVAddr cl ↦□ GoInterface.ok (client.kvIfaceOf api) ∗
        clientWatcherAddr cl ↦□ GoInterface.ok (client.watcherIfaceOf w) ∗
        client.isKv api γ.kv dup ∗ client.isKvWatcher w γ.kv ∗ client.kmInv γ ∗ cfgOptsAt sl gs ∗
        ⌜CfgValid (cfgApply gs defaultConfigVal) → CfgBounded (cfgApply gs defaultConfigVal)⌝ ∗
        ⌜threadBound GF + cacheWgOwedMax ≤ 2 ^ 31⌝ }}
      (App (App (App (Val (@! go_etcd_io.etcd.cache.v3.New)) (Val #cl)) (Val #pfx)) (Val #sl))
    {{ (c : Loc) (err : GoInterface), RET (PairV #c #err);
        newCacheResult (EM := client.etcdModelOfKV γ) pfx (cfgApply gs defaultConfigVal) c
          err }} := by
  iintro %Φ ⟨#Pk, #Pcc, #P1, #P2, #P3, #HKV, #HW, #Hkv, #Hw, #Hinv, Hopts, %Hcfg, %Hb⟩ HΦ
  ihave #Hcl := client.isEtcdClient_of_km cl w api γ dup pfx hp $$ []
  · iframe #
  haveI : ThreadBoundLe GF (2 ^ 31 - cacheWgOwedMax) := ⟨by unfold cacheWgOwedMax at *; omega⟩
  iapply (cache_New (EM := client.etcdModelOfKV γ) cl pfx sl gs) $$ [Hopts] HΦ
  iframe #
  iframe
  ipureintro; exact ⟨Hcfg, hpl⟩

/-- **etcd's cache over `clientv3.New`'s client, end to end** (K3; D48): `cache_end_to_end_client`
for the client `clientv3.New(cfg)` returns (`isNewClient cl [ep] V`, `client_New`'s postcondition):
its `KV` a client of the KV `γ.kv` from the members' registrations at `ep` (`client.isKv_of_regs`),
its `Watcher` etcd's client watcher, a client watcher of `γ.kv` (`isNewClient_watcher`, given the
watch server's facts at `ep`, `watchAddrFacts V`, at `γ.kv`'s state, `V.kst`). -/
theorem cache_end_to_end_new [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hAs : _root_.Perennial.errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) (cl : Loc) (ep : GoString) (V : client.WEnv GF)
    (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64) (γ : client.KMNames) (hV : V.addr = ep)
    (hm : V.mem = fun _ => (V.addr, V.R)) (hw : V.memW = fun _ => V.W) (hn : V.nm = 1)
    (hk : V.kst = γ.kv.st)
    (hst : kvSame γr.kv γ.kv) (hrb : receiptBound GF ≤ 2 ^ 62)
    (hpl : V.pfx.length ≤ 2 ^ 28) (sl : GoSlice)
    (gs : List (Config → Config)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.cache.v3 ∗ context.isClosedchanInit ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        isPkgInit (PROP := IProp GF) pkg_id.context ∗ isNewClient cl [ep] V ∗ watchAddrFacts V ∗
        client.kvRegs (client.srvsAt [ep] E γr cid mid) ∗ client.kmInv γ ∗ cfgOptsAt sl gs ∗
        ⌜CfgValid (cfgApply gs defaultConfigVal) → CfgBounded (cfgApply gs defaultConfigVal)⌝ ∗
        ⌜threadBound GF + cacheWgOwedMax ≤ 2 ^ 31⌝ }}
      (App (App (App (Val (@! go_etcd_io.etcd.cache.v3.New)) (Val #cl)) (Val #V.pfx)) (Val #sl))
    {{ (c : Loc) (err : GoInterface), RET (PairV #c #err);
        newCacheResult (EM := client.etcdModelOfKV γ) V.pfx (cfgApply gs defaultConfigVal) c
          err }} := by
  iintro %Φ ⟨#Pk, #Pcc, #P1, #P2, #P3, #Hnc, #Hf, #Hrpc, #Hinv, Hopts, %Hcfg, %Hb⟩ HΦ
  ihave ⟨%w, %conn, %wc, %lg, %ics, #HW, #Hw⟩ := isNewClient_watcher context.wp_ErrAny hAs
    cl [ep] V (by rw [hV]) hm hw hn $$ [$P1 $P2 $P3 $Hnc $Hf]
  ihave #Hnc' := Hnc
  iunfold isNewClient at Hnc'
  icases Hnc' with ⟨-, -, ⟨%api, #HKV, #Hkv⟩, -⟩
  imod (client.isKv_of_regs api [ep] E γr cid mid γ.kv hst hrb) $$ [Hkv Hrpc] with #Hisk
  · iframe #
  ihave #Hkw : client.isKvWatcher w γ.kv $$ []
  · unfold client.isKvWatcher
    iexists { V with conn := conn, ics := ics, wc := wc, lg := lg }
    iframe Hw
    ipureintro; exact hk
  ihave %hp : ⌜V.pfx ≠ []⌝ $$ []
  · iunfold watchAddrFacts at Hf
    icases Hf with ⟨-, -, %H, -⟩
    ipureintro; exact H
  ihave #Hcl := client.isEtcdClient_of_km cl w api γ true V.pfx hp $$ []
  · iframe #
  haveI : ThreadBoundLe GF (2 ^ 31 - cacheWgOwedMax) := ⟨by unfold cacheWgOwedMax at *; omega⟩
  iapply (cache_New (EM := client.etcdModelOfKV γ) cl V.pfx sl gs) $$ [Hopts] HΦ
  iframe #
  iframe
  ipureintro; exact ⟨Hcfg, hpl⟩

/-- **etcd's server, started for a cache** (the started-server step; as `client.etcd_kv_started`,
the ghost step between `net.Listen` and `go gs.Serve(lis)`): the server `v3rpc.Server` built and a
listener at `addr` (`etcd_kv_started`'s premises) and the watch service's (the `*watchServer` `p`
with its stream registration in `sregs`, the stream chain `[ims, is]`'s contracts:
`etcd_watch_served_chain`'s; per-type stage B3: the runs borrow from the server's built pools and
run pool, `srvRevokeBuilt`, `srvRunPool`, with the levels `srvLevels`) give the right to serve `gs`
on `lis` (at Go's configuration's table with the watch stream, `grpcStartSvc`), etcd's KV methods
at `addr` (`kvRegs`, the server's request names' read names `γr`), and the watch server's facts at `addr` (`watchAddrFacts V`), given the wire's and the
packages' facts `watchAddrFacts` lists beyond the stream's. With `clientv3.New`'s result at `addr`
these are what `cache_end_to_end_new` takes (and `isServerRead`, `sortNamesOk`, `kvAnyAu`). Under
`grpcRepliesFit` (`grpc.start'`'s, 2026-10-31). -/
theorem etcd_cache_served [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (V : client.WEnv GF) (addr : GoString)
    (gs q p pw s : Loc) (lis : GoInterface) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (cid mid n : w64) (il im iu ims is : GoFunc) (svcs : List GoString)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (hregs : ∀ x ∈ v3rpc.kvRegs q, x ∈ regs) (hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (hV : V.addr = addr) (hE : V.R.E = E) (hs : V.R.s = s) (hγ : V.W.γm = V.R.E.γ)
    (Htb : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders) (HL : srvLevels (GF := GF))
    (hp : V.pfx ≠ []) (hrd : ρ.rd = γr)
    (hset : go.typeSetContains
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.watchServer.ty)
      go_etcd_io.etcd.api.v3.etcdserverpb.WatchServer.ty = true)
    (hwreg : (go!"/etcdserverpb.Watch/Watch",
      (functions go_etcd_io.etcd.api.v3.etcdserverpb._Watch_Watch_Handler [] : GoFunc),
      interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.watchServer.ty) #pw) ∈ sregs)
    -- (W3) the watch contract at the server's model (R8, 2026-11-08: R7's restatement, the model at
    -- the server's names and mode off, the watched logs the server's watch facts' `histLb`)
    (hWM : V.WM = v3rpc.etcdModelOfServer V.R.E γr false) (hWL : V.WL = client.srvWL V.W)
    (hH : V.W.histLb = srvApi.histLb γr false V.R.E.γs)
    (Hrf : grpcRepliesFit) (hn : sint.Z n = (client.etcdMaxTxnOps : Int)) (hau : ρ.kv.au = false)
    -- (#92 watchdist) an in-process server, its watch facts' list its store's notified log
    (htbl : V.tbl = false := by rfl) (hnl : V.W.nlog = V.R.E.γs.nlog := by rfl) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk il (srvLgReader s) Q) ∗
        (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk im iprop(True) Q) ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
        grpcSrvNew gs [il, im, iu] [ims, is] svcs regs sregs ∗ netListenerAt lis addr ∗ netAddrLeft addr ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        v3rpc.isWatchServer pw V.R ∗ v3rpc.srvWOk V.W V.R.wsl v3rpc.wsN ∗
        srvStreamInterceptorOk ims iprop(True) ∗ srvStreamInterceptorWOk is (levelTok 0) ∗
        client.srvKVFacts V ∗ client.eofOk ∗
        -- (watches across a compaction, 2026-11-01; until then `hoff : V.R.E.γ.cm = false`) the
        -- watch condition (R8, 2026-11-08: R7's restatement, `v3rpc.srvOnce`, in place of the
        -- store's `mvcc.watchNoDup`)
        v3rpc.srvOnce V.W ∗ kvWlIsM ρ.kv.au ρ.kv wl ⊢
      |={⊤}=> grpcServeTok gs lis addr
          (grpcStartSvc [il, im, iu] regs etcdTys [v3rpc.watchMethod pw V.R V.W]) ∗
        client.kvRegsW wl (client.srvsAt [addr] E γr cid mid) ∗ watchAddrFacts V := by
  have := v3rpc.srvWOk_persistent (mvcc.api.mvccApi_persistent_law_holds (GF := GF)) V.W V.R.wsl
    v3rpc.wsN
  iintro ⟨#Pv, #Ps, #Ppb, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hq, #Hil, #Him, #Hiu, Hgs, Hlis, Hleft, #Hb, #Hrp,
    #Hws, #HWok, #Hims, #His, #Hkf, #Heof, #Honce, #Hpin⟩
  subst hs hE
  -- (phase 7's switch, SW1) the `Watch` stream's run contract, which the start registers
  ihave #Hwr := v3rpc.etcd_watch_served_chain pw V.R V.W ims is γr hγ Htb HL hset $$ []
  · iframe #
  ihave Hgs : iprop((grpcSrvNew gs [il, im, iu] [ims, is] svcs regs sregs ∗ netListenerAt lis addr) ∨
      grpcSrvAtLis gs lis addr [il, im, iu] [ims, is] svcs regs sregs) $$ [Hgs Hlis]
  · ileft; iframe Hgs Hlis
  imod (client.etcd_kv_started addr gs q p V.R.s lis V.R.E ρ γr wl cid mid n il im iu ims is svcs regs
    sregs [v3rpc.watchMethod pw V.R V.W] hregs
    (by intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact hwreg) (by simp)
    Hrf hnd hrd HL hn hau) $$ [Hgs Hleft]
    with ⟨Htok', #Hss, #Hput, #Hrange, #Hdel, #Htxn, #Hcmp, -, -⟩
  · iframe; iframe #
    ipureintro; exact Hany
  ihave #Hst := BigSepL.bigSepL_singleton.1 $$ Hss
  try simp only [v3rpc.watchMethod, v3rpc.pbWatchRequestT, v3rpc.pbWatchResponseT]
  ihave #HWl := client.srvWLaws_of_ok V.W V.R.wsl v3rpc.wsN $$ HWok
  ihave #Hlaws := client.watchLaws_srv V false γr hWM hWL hH $$ HWl
  imodintro
  iframe Htok'
  isplitl []
  · iapply client.kvRegsW_one
    unfold client.kvRegsAtW
    subst hrd
    iframe #
  unfold watchAddrFacts
  rw [hV]
  iframe #
  ipureintro; exact ⟨hp, htbl, hnl⟩

end cache_client

end EtcdGrove
end Perennial

/-! The trust base of the cache's results, printed in the build log. -/
#print axioms Perennial.EtcdGrove.cache_New
#print axioms Perennial.EtcdGrove.cache_Get
#print axioms Perennial.EtcdGrove.cache_Watch
#print axioms Perennial.EtcdGrove.cache_Watch_delivery
#print axioms Perennial.EtcdGrove.cache_WaitForRevision
#print axioms Perennial.EtcdGrove.cache_WaitForNextResync
#print axioms Perennial.EtcdGrove.cache_Close
#print axioms Perennial.EtcdGrove.cache_end_to_end_client
#print axioms Perennial.EtcdGrove.cache_end_to_end_new
#print axioms Perennial.EtcdGrove.etcd_cache_served
