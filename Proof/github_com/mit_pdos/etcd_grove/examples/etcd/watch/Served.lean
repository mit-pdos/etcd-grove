/-
**etcd's server, started for watchkv** (D23, 2026-10-20). Lean-first (no Rocq counterpart).

`wk_served_nd`: the ghost step between `net.Listen` and `go gs.Serve(l)`, the cache's
`etcd_cache_served` (`Proof/go_etcd_io/etcd/cache/v3/Results.lean`) at one member's registrations
(`kvRegsAt`, what `etcdstart.Writer` takes, where the cache's has `kvRegs`): from `v3rpc.Server`'s
postcondition, the listener and the server's run pools (per-type stage B3; until then caller-chosen
run slots), the right to serve, etcd's KV methods at the
address, and the watch server's facts there (`watchAddrFacts`), given the facts `watchAddrFacts` lists beyond the stream's (the members' KV facts `srvKVFacts`,
`eofOk`), the watch path's server facts at the client's `V.W` (`srvWOk`, R9: the `lean` merge) and
its watch condition (`srvOnce`, in place of mvcc's `watchNoDup`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.ServeFromStart
public import Proof.go_etcd_io.etcd.client.v3.KvStartedNRLinked
public import Proof.go_etcd_io.etcd.client.v3.InvClientNewResult
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Results
public import Proof.google_golang_org.grpc.InvGrpcRun

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_watch

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section served
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [es_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **etcd's server, started for a watch client, given the watch path's server facts and the
watch condition** (`srvWOk V.W`, `srvOnce V.W`: no revision writes a key twice, from the workload's
plan, `etcdstart.srvOnce_of_plan`; until the `cmp` removal's Stage B, 2026-12-06, also a store that
never compacted, `client.srvOnce_noCmp`; watches across a compaction, W4, 2026-11-01). (#92,
2026-12-17) The KV methods registered never refusing (`client.etcd_kv_startedNR`), so the start also
gives their flags (`etcdKVNRAt addr`, from which a client's writes are sent at most once),
given the interceptors refusing nothing on their own (`srvInterceptorNR`, `etcdstart.srvUnaryNR`) and
the member's TLS fallback off; the server at its listener in plain form (`etcdstart.grpcUpM`'s), where
until then an axiom of the members gave a pure no-refusal certificate beside it. -/
theorem wk_served_nd [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (Hp : mvcc.api.persistent.law (GF := GF)) (V : client.WEnv GF) (addr : GoString)
    (gs q p pw s : Loc) (lis : GoInterface) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (cid mid n : w64) (il im iu ims is : GoFunc) (svcs : List GoString)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (hregs : ∀ x ∈ v3rpc.kvRegs q, x ∈ regs) (hV : V.addr = addr) (hE : V.R.E = E) (hs : V.R.s = s)
    (hγm : V.W.γm = V.R.E.γ)
    (hp : V.pfx ≠ []) (hrd : ρ.rd = γr)
    (hset : go.typeSetContains
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.watchServer.ty)
      go_etcd_io.etcd.api.v3.etcdserverpb.WatchServer.ty = true)
    (hwreg : (go!"/etcdserverpb.Watch/Watch",
      (functions go_etcd_io.etcd.api.v3.etcdserverpb._Watch_Watch_Handler [] : GoFunc),
      interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.watchServer.ty) #pw) ∈ sregs)
    -- (W3) the watch contract at the server's model, the watch facts the server's
    (hWM : V.WM = v3rpc.etcdModelOfServer V.R.E γr false) (hWL : V.WL = client.srvWL V.W)
    (hH : V.W.histLb = srvApi.histLb γr false V.R.E.γs)
    (Hrf : grpcRepliesFit) (hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (Htb : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders) (HL : srvLevels (GF := GF))
    (hn : sint.Z n = (client.etcdMaxTxnOps : Int))
    -- (no-mode N3 m5a) a deployment with auth off
    (hau : ρ.kv.au = false)
    -- (#92 watchdist) an in-process server, its watch facts' list its store's notified log
    (htbl : V.tbl = false := by rfl) (hnl : V.W.nlog = V.R.E.γs.nlog := by rfl) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr none (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorNR il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorNR im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorNR iu (levelTok 0) v3rpc.learnerReqOk ∗
        grpcSrvNew gs [il, im, iu] [ims, is] svcs regs sregs ∗ netListenerAt lis addr ∗ netAddrLeft addr ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        v3rpc.isWatchServer pw V.R ∗ srvStreamInterceptorOk ims iprop(True) ∗
        srvStreamInterceptorWOk is (levelTok 0) ∗
        client.srvKVFacts V ∗ client.eofOk ∗ v3rpc.srvWOk V.W V.R.wsl v3rpc.wsN ∗
        v3rpc.srvOnce V.W ∗
        -- (FIT (A) step 2, #81) the cluster's KV workload pinned at no restriction
        kvWlIsM ρ.kv.au ρ.kv none ∗
        -- (#92) the member's TLS fallback off (`etcdstart.memberUp_cca`)
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      |={⊤}=> (∃ Svc, grpcServeTok gs lis addr Svc) ∗
        client.kvRegsAt (⟨addr, E, γr, cid, mid⟩ : client.SrvAt GF) ∗ watchAddrFacts V ∗
        etcdKVNRAt addr := by
  haveI := v3rpc.srvWOk_persistent Hp V.W V.R.wsl v3rpc.wsN
  iintro ⟨#Pv, #Ps, #Ppb, %HEa, #Hsrv, #Hsrd, #Halb, #Hat, #HNR, #Hq, #Hil, #Him, #Hiu, Hgs, Hlis, Hleft, #Hb, #Hrp,
    #Hws, #Hims, #His, #Hnd, #Heof, #HW, #Hon, #Hpin, #Hcca⟩
  -- (phase 7's switch, SW1) the `Watch` stream's run contract, which the start registers
  ihave #Hwr := v3rpc.etcd_watch_served_chain pw V.R V.W ims is γr hγm Htb HL hset $$ []
  · rw [hs, hE]
    iframe #
  imod (client.etcd_kv_startedNR addr gs q p s lis E ρ γr none cid mid n il im iu ims is svcs regs sregs
    [v3rpc.watchMethod pw V.R V.W] hregs
    (by intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact hwreg) (by simp)
    Hrf hnd hrd HL hn hau) $$ [Hgs Hlis Hleft] with ⟨Htok', #Hss, #Hput, #Hrange, #Hdel, #Htxn, #Hcmp, #HNR, -, -⟩
  · iframe; iframe #; ipureintro; exact HEa
  ihave #Hst := BigSepL.bigSepL_singleton.1 $$ Hss
  try simp only [v3rpc.watchMethod, v3rpc.pbWatchRequestT, v3rpc.pbWatchResponseT]
  ihave #Hwl := client.srvWLaws_of_ok V.W V.R.wsl v3rpc.wsN $$ HW
  ihave #Hlaws := client.watchLaws_srv V false γr hWM hWL hH $$ Hwl
  ihave #Hput' := isGrpcRpcMd_mono_upd _ _ _ _ (client.etcdPutSpecEWl_none E _ cid mid) $$ Hput
  ihave #Hdel' := isGrpcRpc_mono _ _ _ _ (client.etcdDeleteSpecWl_none E _ cid mid) $$ Hdel
  ihave #Htxn' := isGrpcRpcMd_mono_upd _ _ _ _ (client.etcdTxnSpecEWl_none E _ _ cid mid) $$ Htxn
  imodintro
  isplitl [Htok']
  · iexists _; iexact Htok'
  isplitl []
  · unfold client.kvRegsAt
    subst hrd
    iframe #
  iframe HNR
  unfold watchAddrFacts
  rw [hV]
  iframe #
  ipureintro; exact ⟨hp, htbl, hnl⟩

end served

end etcd_watch
end EtcdGrove
end Perennial
