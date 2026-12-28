/- Lean-first (no Rocq counterpart).

**`Serve_dist.servesOff.law`, over linked results** (#84 part 2, 2026-12-05; `notes/p2-serve.md` §6): the
law's entries, each from the member's run contracts (linked: this is a linking module, CLAUDE.md "Import
tiers: a proof takes a linked lemma as a law").
* `watchEnt_served`: the auth-off `Watch` entry (no-mode N3 m5a, 2026-12-06: at a member whose store runs, `.on γa`,
  with a create's bound `0`) (`etcdWatchSvc γk mid`), from `v3rpc.etcd_watch_served_chain` and
  `ServeOffWatch.lean`'s member facts.
* `kvEnts_served`: the five KV entries (`etcdKvSvc γk`), from `kvNR.law`'s `grpcRunNRMd`s at the registrations.
* `rsEnt_served`: the KV `RangeStream` entry (#101 item 7), from `v3rpc.etcd_rs_served_chain` (`rangeDn_V`).
* `leaseEnts_served`: the Lease entries (`etcdLeaseSvc γl lm`), from the member's lease run contracts in its mode
  (as `etcdstart.kv_lease_served`'s), weakened to the view's specs (`etcdLease*V_M`, `grpcRunOkMd_mono_with`).
* `Serve_dist.servesOff_law_holds`: the law, the table's entries by kind, at the member id the process fact
  (`srvProcOk`) and the server's configuration agree on.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOffWatch
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOffLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Results
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults
public import Proof.go_etcd_io.etcd.client.v3.PerTypeKV
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.ServedLeaseLinked
public import Proof.go_etcd_io.etcd.client.v3.Results

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.GrantObserve
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.GrantReceiptLinked
public import Proof.go_etcd_io.etcd.client.v3.LeaseGrantServed
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseGrantBarrierRun
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVCongrOn

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section served
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **The auth-off `Watch` entry, served by a real member** (see the file header). -/
theorem watchEnt_served [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (s pw : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (C : v3rpc.GrpcCfg GF) (R : v3rpc.WSrv GF)
    (mid : w64) (γk : KVNames) (ics : List GoFunc) (ims is : GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (hRs : R.s = s) (hRE : R.E = E) (hRw : R.wsl = C.wsl) (hmid : R.mid = mid)
    (hk : kvCongr γr.kv γk)
    (Hsreg : v3rpc.watchSReg pw ∈ sregs) (Hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (Htb : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders) (HL : srvLevels (GF := GF))
    (Hms : v3rpc.ServerMethodSets) (hrb : receiptBound GF ≤ 2 ^ 62) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isServerReadM false s E γr ∗ srvServeFacts s E cfg ∗ v3rpc.grpcCfgOk s C ∗
        v3rpc.isWatchServer pw R ∗ srvStreamInterceptorOk ims iprop(True) ∗
        srvStreamInterceptorWOk is (levelTok 0) ∗ srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        auth.authPubLbM E.authMode 0 ⊢
      grpcServesEnt ics [ims, is] regs sregs go!"/etcdserverpb.Watch/Watch"
        (.stream ⟨watchReqWire, watchRespWire, watchUpV, etcdWatchDnV (GF := GF) γk mid,
          etcdWatchSpecV (GF := GF) γk mid⟩) := by
  iintro ⟨#Pv3, #Hrd, #Hsf, #Hcfg, #Hws, #Hims, #His, #Hrev, #Hrp, #Hpub⟩
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  have Hp := mvcc.api.mvccApi_persistent_law_holds (GF := GF)
  have Hr := mvcc.api.mvccApi_mvccState_reachable_law_holds (GF := GF)
  haveI := v3rpc.srvWOk_persistent Hp (etcdstart.srvWOf E γr false) R.wsl v3rpc.wsN
  ihave #HWok : v3rpc.srvWOk (etcdstart.srvWOf E γr false) R.wsl v3rpc.wsN $$ []
  · rw [hRw]
    iapply (etcdstart.srvWOk_of_up Hp Hr s E γr cfg C hrb)
    iframe #
  ihave #Hsat := watchSrvAtV_of_member γk mid s pw E γr R hmid hRE hk hrb $$ [Hrd Hws]
  · iframe #
  subst hRs hRE
  ihave #Hwr := v3rpc.etcd_watch_served_chain pw R (etcdstart.srvWOf R.E γr false) ims is γr rfl Htb HL
    Hms.watch_impl $$ []
  · iframe #
  ihave #Hst := BigSepL.bigSepL_singleton.1 $$ Hwr
  icases Hst with ⟨#Hrun, #Hspec⟩
  unfold grpcServesEnt
  isplitr
  · ipureintro
    intro h
    have hw : (v3rpc.watchSReg pw).1 ∈ sregs.map Prod.fst := List.mem_map_of_mem Hsreg
    rw [List.map_append] at Hnd
    exact (List.nodup_append.mp Hnd).2.2 _ h _ hw rfl
  iintro %mh %srv %Hmem
  have Hs' : (go!"/etcdserverpb.Watch/Watch", functions go_etcd_io.etcd.api.v3.etcdserverpb._Watch_Watch_Handler [],
      interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.watchServer.ty) #pw) ∈ sregs := Hsreg
  obtain ⟨hmh, hsrv⟩ := grpc_sregs_unique regs sregs _ _ _ _ _ Hnd Hmem Hs'
  subst hmh hsrv
  try simp only [v3rpc.watchMethod] at *
  iexists v3rpc.pbWatchRequestT, v3rpc.pbWatchResponseT, watchUpV, etcdWatchDnV (GF := GF) γk mid,
    etcdWatchSpecV (GF := GF) γk mid, v3rpc.watchUp R,
    (fun md => v3rpc.watchSpec R (etcdstart.srvWOf R.E γr false) (auth.mdTokenOf md)),
    (fun md γs => v3rpc.watchDn γs R (etcdstart.srvWOf R.E γr false) (auth.mdTokenOf md))
  isplitr
  · ipureintro
    exact ⟨v3rpc.pbWatchRequestT_reg, v3rpc.pbWatchResponseT_reg, rfl⟩
  isplitr
  · iintro !> %i %m Hu
    iapply (watchUp_zero R i m) $$ Hpub Hu
  isplitr
  · iexact Hspec
  isplitr
  · simp only []
    iintro !> %md %γ %j %m Hd
    iapply (etcdWatchDnV_of γk mid md γ R (etcdstart.srvWOf R.E γr false) j m)
    iframe Hsat
    iapply (watchDn_true γ R (etcdstart.srvWOf R.E γr false) (auth.mdTokenOf md) j m) $$ Hd
  iexact Hrun

/-- **The `LeaseKeepAlive` entry is the revocable mode's keep-alive stream** (`etcdLeaseSvc`'s last branch). -/
theorem etcdLeaseSvc_ka_inv (γl : GName) (γk : KVNames) (lm : lease.Mode) (ent : GrpcSvcEntry GF)
    (h : etcdLeaseSvc (GF := GF) γl γk lm go!"/etcdserverpb.Lease/LeaseKeepAlive" = some ent) :
    lm = .revocable ∧
      ent = .stream ⟨kaReqWire, kaRespWire, kaUpV, fun _ => etcdKaDnV γk, fun _ => etcdKaSpecV γk⟩ := by
  unfold etcdLeaseSvc at h
  split at h
  · rename_i h'; exact absurd h' (by decide)
  split at h
  · rename_i h'; exact absurd h' (by decide)
  split at h
  · rename_i h'; exact absurd h' (by decide)
  split at h
  swap
  · rename_i h'; exact absurd rfl h'
  cases lm with
  | revocable => exact ⟨rfl, (Option.some.inj h).symm⟩
  | mono => cases h
  | none => cases h

/-- **The `LeaseKeepAlive` entry, served by a real member** (#101 item 2, 2026-12-21; as `watchEnt_served`): from
`v3rpc.etcd_ka_served_chain` at the member's own lessor `mvccLeases E.γ` (the view entry names no lessor), the
`*quotaLeaseServer` `ql` registered with the stream (`leaseSReg`), the client's content `kaUpV` (bounds `0`) giving
the member's `kaUp` (the published auth index's and the lessor's lower bounds `0`), and the member's content `kaDn`
giving the view's `etcdKaDnV` (the key check dropped; `kaKtV` is `True`). -/
theorem kaEnt_served [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (ql pl s : Loc) (A : v3rpc.KVAns GF) (lcid lmid : w64) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (γk : KVNames) (ics : List GoFunc) (ims is : GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (Hsreg : v3rpc.leaseSReg ql ∈ sregs) (Hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (hA : A.revR = mvcc.api.mvccReaders E.γ 1) (HT : threadBound GF ≤ 2 ^ 30 - 1)
    (HL : srvLevels (GF := GF)) (Hms : v3rpc.ServerMethodSets) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.quotaLeaseServerAt ql
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.LeaseServer.ty, #pl⟩ s ∗
        v3rpc.leaseServerAt pl s A lcid lmid ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthAt s E ∗
        srvAuthLeaseLb s E ∗ srvLessorRd s (mvcc.api.mvccLeases E.γ) ∗
        lease.lessorRdPool (mvcc.api.mvccLeases E.γ) ∗ srvPeerRt s ∗
        srvStreamInterceptorOk ims iprop(True) ∗ srvStreamInterceptorWOk is (levelTok 0) ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        auth.authPubLbM E.authMode 0 ∗ lease.lessorLb (mvcc.api.mvccLeases E.γ) 0 ⊢
      grpcServesEnt ics [ims, is] regs sregs go!"/etcdserverpb.Lease/LeaseKeepAlive"
        (.stream ⟨kaReqWire, kaRespWire, kaUpV, fun _ => etcdKaDnV γk, fun _ => etcdKaSpecV γk⟩) := by
  iintro ⟨#Pv3, #Psrv, #Hq, #Hls, #HreqM, #HrdM, #Hau, #HaLL, #Hlrd, #Hpool, #Hprt, #Hims, #His, #Hrev,
    #Hrp, #Hpub, #Hlb0⟩
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hka := v3rpc.etcd_ka_served_chain ql pl s A lcid lmid E ρ γr (mvcc.api.mvccLeases E.γ) ims is
    hA HT HL Hms.lease_impl $$ []
  · iframe #
  ihave #Hst := BigSepL.bigSepL_singleton.1 $$ Hka
  icases Hst with ⟨#Hrun, #Hspec⟩
  unfold grpcServesEnt
  isplitr
  · ipureintro
    intro h
    have hw : (v3rpc.leaseSReg ql).1 ∈ sregs.map Prod.fst := List.mem_map_of_mem Hsreg
    rw [List.map_append] at Hnd
    exact (List.nodup_append.mp Hnd).2.2 _ h _ hw rfl
  iintro %mh %srv %Hmem
  have Hs' : (go!"/etcdserverpb.Lease/LeaseKeepAlive",
      functions go_etcd_io.etcd.api.v3.etcdserverpb._Lease_LeaseKeepAlive_Handler [],
      interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql) ∈ sregs := Hsreg
  obtain ⟨hmh, hsrv⟩ := grpc_sregs_unique regs sregs _ _ _ _ _ Hnd Hmem Hs'
  subst hmh hsrv
  try simp only [v3rpc.kaMethod] at *
  iexists pbLeaseKeepAliveRequestT, pbLeaseKeepAliveResponseT, kaUpV, (fun _ => etcdKaDnV (GF := GF) γk),
    (fun _ => etcdKaSpecV (GF := GF) γk), v3rpc.kaUp E (mvcc.api.mvccLeases E.γ),
    (fun md => v3rpc.kaSpec s E (mvcc.api.mvccLeases E.γ) (auth.mdTokenOf md)),
    (fun md γs => v3rpc.kaDn s E (mvcc.api.mvccLeases E.γ) γs (auth.mdTokenOf md))
  isplitr
  · ipureintro
    exact ⟨pbLeaseKeepAliveRequestT_reg, pbLeaseKeepAliveResponseT_reg, rfl⟩
  isplitr
  · iintro !> %i %q Hu
    iunfold kaUpV at Hu
    icases Hu with %hq
    iunfold v3rpc.kaUp
    rw [hq.1, hq.2]
    isplitl
    · iintro !>; iexact Hpub
    · iintro !>; iexact Hlb0
  isplitr
  · iexact Hspec
  isplitr
  · iintro !> %md %γ %j %r Hd
    iunfold v3rpc.kaDn at Hd
    icases Hd with ⟨%q, #Hup, %hid, Hv⟩
    iunfold etcdKaDnV
    iexists q
    isplitr
    · iunfold upAt at Hup; iexact Hup
    isplitr
    · ipureintro; exact hid
    icases Hv with (%h0 | -)
    · ileft; ipureintro; exact h0
    · iright; iunfold kaKtV; itrivial
  iexact Hrun

/-- The auth-off KV table's `RangeStream` entry (#101 item 7). -/
theorem etcdKvSvcW_rs (γk : KVNames) (wl : Option KVWl) :
    etcdKvSvcW (GF := GF) γk wl go!"/etcdserverpb.KV/RangeStream" =
      some (.stream ⟨client.rangeReqWire, rangeStreamRespWire, fun _ _ => iprop(True),
        fun _ => etcdRangeStreamDnUV γk, fun _ => etcdRangeStreamSpecV γk⟩) := by
  unfold etcdKvSvcW
  simp (config := { decide := true })

/-- `v3rpc.Server` registers the range stream (`kvSReg`). -/
theorem serverRegsOk_kvSReg {q pw ql pc pa pm : Loc} {regs sregs : List (GoString × GoFunc × GoInterface)}
    (h : v3rpc.serverRegsOk q pw ql pc pa pm regs sregs) : v3rpc.kvSReg q ∈ sregs := by
  obtain ⟨-, -, -, rfl, -, -⟩ := h
  simp

/-- **A member's range-stream message, at the view** (#101 item 7): the member's content `rangeDn` gives the view's
`etcdRangeStreamDnUV` at KV names `γk` agreeing with the member's: the read's raft witness (`E.Nx`, `kvNxOn`) is
the model of a committed raft log `A`, read on the cluster's requested-entry log (`srvReqLogLb_of_rlogLb`) as a
lower bound `L₀` of `γk.rlog` (`kvInv`'s tie) at the same model (`kvModel_eqv`, `kvModel_congr`). -/
theorem rangeDn_V (hrb : receiptBound GF ≤ 2 ^ 62) (au : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γk : KVNames)
    (hk : kvCongr γr.kv γk) (tok : Option GoString) (γs : StreamNames) (j : Nat) (m : EtcdPb.RangeStreamRespC) :
    srvKVInvsU (GF := GF) s E γr ⊢ rangeDn au s E γs tok j m -∗ etcdRangeStreamDnUV γk γs j m := by
  iintro #H Hd
  ihave #H' := srvKVInvsM_true s E γr $$ H
  iunfold srvKVInvs at H'
  icases H' with ⟨#Hkv, -, #Hrl, -, -, -, %HNx, -⟩
  iunfold rangeDn at Hd
  icases Hd with ⟨%o, %L, %F, %sv, %c, %n, %cid, %mid, Hup, Hdn, Hrd, -, %Hp⟩
  iunfold rangeStreamReadOk at Hrd
  icases Hrd with ⟨-, Hnx, Hrc, %Hw⟩
  ihave %Hch := preceipt_lt _ $$ Hrc
  rw [HNx]
  iunfold kvNxOn at Hnx
  icases Hnx with ⟨%A, #HA, %hA⟩
  haveI : Persistent (upAt (GF := GF) (Req := v3rpc.pbRangeRequestS) γs 0 o) :=
    upAt_persistent (Req := v3rpc.pbRangeRequestS) γs 0 o
  haveI : Persistent (downLb (GF := GF) (Rep := v3rpc.pbRangeStreamResponse) γs L) :=
    downLb_persistent (Rep := v3rpc.pbRangeStreamResponse) γs L
  icases Hup with #Hup
  icases Hdn with #Hdn
  iunfold etcdRangeStreamDnUV
  iintro !>
  imod (srvReqLogLb_of_rlogLb γr.raft ⊤ (fun _ _ => CoPset.mem_full) A) $$ Hrl HA with ⟨%L₀, #HL0, %Heqv⟩
  iunfold kvInv at Hkv
  icases Hkv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L', HL, Hσ, Hh, %Hok, #Hw, HG⟩
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L'; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  have hm := (kvModel_eqv γr.raft γr.kv A L₀ Heqv Hok.2.2.2.1).1
  have hc : kvModel γk L₀ = kvModel γr.kv L₀ := by
    unfold kvModel kvFold; rw [hk.2.1, hk.2.2.1, hk.2.2.2.1]
  iunfold etcdRangeStreamDnV
  iexists o, L, L₀, sv, c, cid, mid
  isplitr
  · iapply (show upAt (GF := GF) (Req := v3rpc.pbRangeRequestS) γs 0 o ⊢
        monoListIdxOwn (GF := GF) γs.up 0 o from .rfl)
    iexact Hup
  isplitr
  · iapply (show downLb (GF := GF) (Rep := v3rpc.pbRangeStreamResponse) γs L ⊢
        monoListLbOwn (GF := GF) γs.down L from .rfl)
    iexact Hdn
  isplitr
  · rw [← hk.2.2.2.2.2.2.1, Hok.2.2.2.2.2.2.1]; iunfold srvReqLogLb at HL0; iexact HL0
  ipureintro
  obtain ⟨hj, hmsg, hin, hex⟩ := Hp
  obtain ⟨hwf, h2, h63, -, hrev, hrv⟩ := Hw
  refine ⟨hj, hmsg, hin, ?_, hwf, h2, h63, by omega, hrev, hrv, hex⟩
  rw [hc, ← hm]
  exact hA.1.symm

/-- **The `RangeStream` entry, served by a real member** (#101 item 7, 2026-12-22; as `kaEnt_served`): from
`v3rpc.etcd_rs_served_chain` at the `*quotaKVServer` `q` registered with the stream (`kvSReg`), the client's content
`True` the member's, and the member's content `rangeDn` giving the view's `etcdRangeStreamDnUV` (`rangeDn_V`). -/
theorem rsEnt_served [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (q p s : Loc) (A : v3rpc.KVAns GF) (cid mid nt : w64) (E : apply.AEnv GF) (ρ : ReqNames)
    (γk : KVNames) (hk : kvCongr ρ.rd.kv γk) (ics : List GoFunc) (ims is : GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (Hsreg : v3rpc.kvSReg q ∈ sregs) (Hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (hany : E.authMode ≠ .any) (HL : srvLevels (GF := GF)) (Hms : v3rpc.ServerMethodSets)
    (hrb : receiptBound GF ≤ 2 ^ 62) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.quotaKVServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        v3rpc.kvServerIs p s A cid mid nt ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
        srvStreamInterceptorOk ims iprop(True) ∗ srvStreamInterceptorWOk is (levelTok 0) ∗
        srvRevokeBuilt s E ∗ srvRunPool s E ρ.rd ⊢
      grpcServesEnt ics [ims, is] regs sregs go!"/etcdserverpb.KV/RangeStream"
        (.stream ⟨client.rangeReqWire, rangeStreamRespWire, fun _ _ => iprop(True),
          fun _ => etcdRangeStreamDnUV γk, fun _ => etcdRangeStreamSpecV γk⟩) := by
  iintro ⟨#Pv3, #Psrv, #Hq, #Hkvs, #HreqM, #HrdM, #HaLb, #Hims, #His, #Hrev, #Hrp⟩
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hrs := v3rpc.etcd_rs_served_chain q p s A cid mid nt E ρ ρ.rd ims is hany HL Hms.kv_impl $$ []
  · iframe #
  ihave #Hst := BigSepL.bigSepL_singleton.1 $$ Hrs
  icases Hst with ⟨#Hrun, #Hspec⟩
  ihave #Hkvi := isServerReadM_kvInvs ρ.kv.au s E ρ.rd $$ HrdM
  unfold grpcServesEnt
  isplitr
  · ipureintro
    intro h
    have hw : (v3rpc.kvSReg q).1 ∈ sregs.map Prod.fst := List.mem_map_of_mem Hsreg
    rw [List.map_append] at Hnd
    exact (List.nodup_append.mp Hnd).2.2 _ h _ hw rfl
  iintro %mh %srv %Hmem
  have Hs' : (go!"/etcdserverpb.KV/RangeStream",
      functions go_etcd_io.etcd.api.v3.etcdserverpb._KV_RangeStream_Handler [],
      interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) ∈ sregs := Hsreg
  obtain ⟨hmh, hsrv⟩ := grpc_sregs_unique regs sregs _ _ _ _ _ Hnd Hmem Hs'
  subst hmh hsrv
  try simp only [v3rpc.rsMethod] at *
  iexists v3rpc.pbRangeRequestST, v3rpc.pbRangeStreamResponseT, (fun _ _ => iprop(True)),
    (fun _ => etcdRangeStreamDnUV (GF := GF) γk), (fun _ => etcdRangeStreamSpecV (GF := GF) γk),
    (fun _ _ => iprop(True)),
    (fun md => v3rpc.rsSpec ρ.kv.au s E (auth.mdTokenOf md)),
    (fun md γs => rangeDn ρ.kv.au s E γs (auth.mdTokenOf md))
  isplitr
  · ipureintro
    exact ⟨v3rpc.pbRangeRequestST_reg, v3rpc.pbRangeStreamResponseT_reg, rfl⟩
  isplitr
  · iintro !> %i %o -
    itrivial
  isplitr
  · iexact Hspec
  isplitr
  · iintro !> %md %γ %j %r Hd
    iapply (rangeDn_V hrb ρ.kv.au s E ρ.rd γk hk (auth.mdTokenOf md) γ j r) $$ Hkvi Hd
  iexact Hrun

/-- **A registered unary method that never refuses serves its entry** (flagged `nr`): its name is no stream's
(the joint `Nodup`), every registration of the name is this one (`grpc_regs_unique`), at its registered models. -/
theorem unaryNREnt_served (ics sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (name : GoString) (mh : GoFunc) (srv : GoInterface) (Req Rep : ProtoMsgT GF)
    (Rq Rp : ProtoMsg GF) (Spec : GrpcSpecMd Rq Rp)
    (hq : Req.toProtoMsg = Rq) (hp : Rep.toProtoMsg = Rp)
    (hReq : grpcReqModelOf GF Req.ty = some Req) (hRep : grpcRepModelOf GF Rep.ty = some Rep)
    (hmem : (name, mh, srv) ∈ regs) (hnd : ((regs ++ sregs).map Prod.fst).Nodup) :
    grpcRunNRMd #mh srv ics Spec ⊢
      grpcServesEnt ics sics regs sregs name (.unary ⟨Rq.wire, Rp.wire, Spec, true⟩) := by
  subst hq hp
  iintro #H
  simp only [grpcServesEnt]
  isplitr
  · ipureintro
    intro hs
    rw [List.map_append] at hnd
    exact (List.nodup_append.mp hnd).2.2 name (List.mem_map.2 ⟨_, hmem, rfl⟩) name hs rfl
  iintro %mh' %srv' %hin
  obtain ⟨rfl, rfl⟩ := grpc_regs_unique regs sregs name mh mh' srv srv' hnd hmem hin
  iexists Req, Rep, Spec, true
  isplitr
  · ipureintro
    exact ⟨hReq, hRep, rfl⟩
  simp only [↓reduceIte]
  iexact H

/-- **The auth-off KV entries, served** (`etcdKvSvc γk`'s five): from the five handlers' no-refusal run contracts
(`Serve_dist.kvNR.law`'s conclusion) at the registrations `kvRegs q` the server made. -/
theorem kvEnts_served (γk : KVNames) (wl : Option KVWl) (q : Loc) (il im iu : GoFunc) (sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface)) (Hkv : ∀ x ∈ v3rpc.kvRegs q, x ∈ regs)
    (hnd : ((regs ++ sregs).map Prod.fst).Nodup) (name : GoString) (ent : GrpcSvcEntry GF)
    (he : etcdKvSvcW (GF := GF) γk wl name = some ent)
    (hrs : name ≠ go!"/etcdserverpb.KV/RangeStream") :
    □ (grpcRunNRMd (Req := pbPutRequestU) (Rep := pbPutResponse)
          (@! go_etcd_io.etcd.api.v3.etcdserverpb._KV_Put_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.etcdPutSpecVW (GF := GF) γk wl) ∗
        grpcRunNRMd (Req := pbRangeRequest) (Rep := pbRangeResponse)
          (@! go_etcd_io.etcd.api.v3.etcdserverpb._KV_Range_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.neverNoSpace (client.etcdRangeSpecV (GF := GF) γk)) ∗
        grpcRunNRMd (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse)
          (@! go_etcd_io.etcd.api.v3.etcdserverpb._KV_DeleteRange_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.neverNoSpace (client.etcdDeleteSpecVW (GF := GF) γk wl)) ∗
        grpcRunNRMd (Req := pbTxnRequestU) (Rep := pbTxnResponse)
          (@! go_etcd_io.etcd.api.v3.etcdserverpb._KV_Txn_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.etcdTxnSpecVLW (GF := GF) γk wl) ∗
        grpcRunNRMd (Req := pbCompactionRequestU) (Rep := pbCompactionResponse)
          (@! go_etcd_io.etcd.api.v3.etcdserverpb._KV_Compact_Handler)
          (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
          (client.neverNoSpace (client.etcdCompactSpecV (GF := GF) γk))) ⊢
      grpcServesEnt [il, im, iu] sics regs sregs name ent := by
  unfold etcdKvSvcW at he
  split at he
  · subst_vars
    cases he
    have hm : (go!"/etcdserverpb.KV/Put", functions go_etcd_io.etcd.api.v3.etcdserverpb._KV_Put_Handler [],
        interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) ∈ regs :=
      Hkv _ (by simp [v3rpc.kvRegs])
    refine .trans ?_ (unaryNREnt_served [il, im, iu] sics regs sregs _ _ _ pbPutRequestT pbPutResponseT
      pbPutRequestU pbPutResponse (client.etcdPutSpecVW (GF := GF) γk wl) rfl rfl pbPutRequestT_reg pbPutResponseT_reg hm hnd)
    iintro #⟨#H1, -, -, -, -⟩
    iexact H1
  split at he
  · subst_vars
    cases he
    have hm : (go!"/etcdserverpb.KV/Range", functions go_etcd_io.etcd.api.v3.etcdserverpb._KV_Range_Handler [],
        interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) ∈ regs :=
      Hkv _ (by simp [v3rpc.kvRegs])
    refine .trans ?_ (unaryNREnt_served [il, im, iu] sics regs sregs _ _ _ pbRangeRequestT pbRangeResponseT
      pbRangeRequest pbRangeResponse (client.neverNoSpace (client.etcdRangeSpecV (GF := GF) γk)) rfl rfl pbRangeRequestT_reg pbRangeResponseT_reg hm hnd)
    iintro #⟨-, #H2, -, -, -⟩
    iexact H2
  split at he
  · subst_vars
    cases he
    have hm : (go!"/etcdserverpb.KV/DeleteRange", functions go_etcd_io.etcd.api.v3.etcdserverpb._KV_DeleteRange_Handler [],
        interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) ∈ regs :=
      Hkv _ (by simp [v3rpc.kvRegs])
    refine .trans ?_ (unaryNREnt_served [il, im, iu] sics regs sregs _ _ _ pbDeleteRangeRequestT pbDeleteRangeResponseT
      pbDeleteRangeRequestU pbDeleteRangeResponse (client.neverNoSpace (client.etcdDeleteSpecVW (GF := GF) γk wl)) rfl rfl pbDeleteRangeRequestT_reg pbDeleteRangeResponseT_reg hm hnd)
    iintro #⟨-, -, #H3, -, -⟩
    iexact H3
  split at he
  · subst_vars
    cases he
    have hm : (go!"/etcdserverpb.KV/Txn", functions go_etcd_io.etcd.api.v3.etcdserverpb._KV_Txn_Handler [],
        interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) ∈ regs :=
      Hkv _ (by simp [v3rpc.kvRegs])
    refine .trans ?_ (unaryNREnt_served [il, im, iu] sics regs sregs _ _ _ pbTxnRequestT pbTxnResponseT
      pbTxnRequestU pbTxnResponse (client.etcdTxnSpecVLW (GF := GF) γk wl) rfl rfl pbTxnRequestT_reg pbTxnResponseT_reg hm hnd)
    iintro #⟨-, -, -, #H4, -⟩
    iexact H4
  split at he
  · subst_vars
    cases he
    have hm : (go!"/etcdserverpb.KV/Compact", functions go_etcd_io.etcd.api.v3.etcdserverpb._KV_Compact_Handler [],
        interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) ∈ regs :=
      Hkv _ (by simp [v3rpc.kvRegs])
    refine .trans ?_ (unaryNREnt_served [il, im, iu] sics regs sregs _ _ _ pbCompactionRequestT pbCompactionResponseT
      pbCompactionRequestU pbCompactionResponse (client.neverNoSpace (client.etcdCompactSpecV (GF := GF) γk)) rfl rfl pbCompactionRequestT_reg pbCompactionResponseT_reg hm hnd)
    iintro #⟨-, -, -, -, #H5⟩
    iexact H5
  cases he

-- BEGIN LEASE
/-- A run contract at a spec is one at a spec that gives it with the persistent `P` (`grpcRunOkMd_mono`
with a context). -/
theorem grpcRunOkMd_mono_with {Req Rep : ProtoMsg GF} (mh : val) (srv : GoInterface)
    (ics : List GoFunc) (P : IProp GF) [Persistent P] (S S' : GrpcSpecMd Req Rep)
    (h : ∀ md m Φ Ψe, P ∗ S' md m Φ Ψe ⊢ S md m Φ Ψe) :
    P ∗ grpcRunOkMd mh srv ics S ⊢ grpcRunOkMd mh srv ics S' := by
  iintro ⟨#HP, #Hm⟩
  unfold grpcRunOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HT, Hlc, Hctx, Hrc, Hd, Hch, HSpec⟩ HΨ
  iapply Hm $$ %m %Φ %Ψe %ci %cd %dec %ui [HT Hlc Hctx Hrc Hd Hch HSpec] HΨ
  iframe
  iunfold grpcSpecAt at HSpec
  icases HSpec with ⟨%md, #Hmd, H⟩
  iunfold grpcSpecAt
  iexists md
  iframe Hmd
  iapply (h md m Φ Ψe)
  isplitl []
  · iexact HP
  · iexact H

/-- A plain view spec `X` gives a plain member spec `Y` at every metadata, if it does with `P`. -/
theorem leaseSpecMd_mono {Rq Rp : ProtoMsg GF} (P : IProp GF) [Persistent P]
    (X Y : Rq.M → (Rp.M → IProp GF) → IProp GF) (h : ∀ m Φ, P ∗ X m Φ ⊢ Y m Φ) (md : GrpcMd) (m : Rq.M)
    (Φ : Rp.M → IProp GF) (Ψe : GoString → IProp GF) :
    P ∗ leaseSpecMd (GF := GF) X md m Φ Ψe ⊢ GrpcSpec.md Y md m Φ Ψe := by
  simp only [leaseSpecMd, GrpcSpec.md]
  iintro ⟨#HP, H, #Hd⟩
  isplitl [H]
  · iapply (h m Φ)
    isplitl []
    · iexact HP
    · iexact H
  · iexact Hd

/-- **A unary entry not flagged `nr`, served** from its handler's run contract at a spec the entry's
gives with `P` (as `unaryNREnt_served`). -/
theorem leaseEnt_served (ics sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (name : GoString) (mh : GoFunc) (srv : GoInterface) (Req Rep : ProtoMsgT GF)
    (Rq Rp : ProtoMsg GF) (hq : Req.toProtoMsg = Rq) (hp : Rep.toProtoMsg = Rp)
    (P : IProp GF) [Persistent P] (S S' : GrpcSpecMd Rq Rp)
    (h : ∀ md m Φ Ψe, P ∗ S' md m Φ Ψe ⊢ S md m Φ Ψe)
    (hReq : grpcReqModelOf GF Req.ty = some Req) (hRep : grpcRepModelOf GF Rep.ty = some Rep)
    (hmem : (name, mh, srv) ∈ regs) (hnd : ((regs ++ sregs).map Prod.fst).Nodup) :
    P ∗ grpcRunOkMd #mh srv ics S ⊢
      grpcServesEnt ics sics regs sregs name (.unary ⟨Rq.wire, Rp.wire, S', false⟩) := by
  subst hq hp
  iintro #H
  ihave #H := grpcRunOkMd_mono_with #mh srv ics P S S' h $$ H
  simp only [grpcServesEnt]
  isplitr
  · ipureintro
    intro hs
    rw [List.map_append] at hnd
    exact (List.nodup_append.mp hnd).2.2 name (List.mem_map.2 ⟨_, hmem, rfl⟩) name hs rfl
  iintro %mh' %srv' %hin
  obtain ⟨rfl, rfl⟩ := grpc_regs_unique regs sregs name mh mh' srv srv' hnd hmem hin
  iexists Req, Rep, S', false
  isplitr
  · ipureintro
    exact ⟨hReq, hRep, rfl⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  iexact H

/-- The `*quotaLeaseServer` `ql`'s registration of the Lease method `X`. -/
abbrev leaseReg (ql : Loc) (name : GoString) (h : GoFunc) : GoString × GoFunc × GoInterface :=
  (name, h, interface.mkOk (go.GoType.PointerType
    go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql)

/-- The `LeaseTimeToLive` handler's run contract at `S`. -/
abbrev ttlRun (ql : Loc) (ics : List GoFunc)
    (S : GrpcSpecMd (GF := GF) pbLeaseTimeToLiveRequest pbLeaseTimeToLiveResponse) : IProp GF :=
  grpcRunOkMd (Req := pbLeaseTimeToLiveRequest) (Rep := pbLeaseTimeToLiveResponse)
    (@! go_etcd_io.etcd.api.v3.etcdserverpb._Lease_LeaseTimeToLive_Handler)
    (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql) ics S

/-- The `LeaseLeases` handler's run contract at `S`. -/
abbrev leasesRun (ql : Loc) (ics : List GoFunc)
    (S : GrpcSpecMd (GF := GF) pbLeaseLeasesRequest pbLeaseLeasesResponse) : IProp GF :=
  grpcRunOkMd (Req := pbLeaseLeasesRequest) (Rep := pbLeaseLeasesResponse)
    (@! go_etcd_io.etcd.api.v3.etcdserverpb._Lease_LeaseLeases_Handler)
    (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql) ics S

/-- The `LeaseGrant` handler's run contract at `S`. -/
abbrev grantRun (ql : Loc) (ics : List GoFunc)
    (S : GrpcSpecMd (GF := GF) pbLeaseGrantRequestU pbLeaseGrantResponse) : IProp GF :=
  grpcRunOkMd (Req := pbLeaseGrantRequestU) (Rep := pbLeaseGrantResponse)
    (@! go_etcd_io.etcd.api.v3.etcdserverpb._Lease_LeaseGrant_Handler)
    (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql) ics S

/-- The `LeaseRevoke` handler's run contract at `S`. -/
abbrev revokeRun (ql : Loc) (ics : List GoFunc)
    (S : GrpcSpecMd (GF := GF) pbLeaseRevokeRequestU pbLeaseRevokeResponse) : IProp GF :=
  grpcRunOkMd (Req := pbLeaseRevokeRequestU) (Rep := pbLeaseRevokeResponse)
    (@! go_etcd_io.etcd.api.v3.etcdserverpb._Lease_LeaseRevoke_Handler)
    (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql) ics S

/-- An explicit client revoke carries its own authorization for each retry.
At the member this supplies the single update that Raft may commit. -/
theorem revokeRun_of_member (ql : Loc) (ics : List GoFunc) (E : apply.AEnv GF) (γr : ReadNames)
    (γk : KVNames) (hk : kvCongr γr.kv γk) :
    revokeRun ql ics (GrpcSpec.md (etcdLeaseRevokeSpec (EM := v3rpc.etcdModelOfServer E γr false))) ⊢
      revokeRun ql ics (leaseSpecMd (etcdLeaseRevokeSpecV γk)) := by
  have hv : ∀ (m : w64) (Φ : LeaseRevokeRespM → IProp GF),
      iprop(True) ∗ etcdLeaseRevokeSpecV γk m Φ ⊢
        etcdLeaseRevokeSpecW (EM := v3rpc.etcdModelOfServer E γr false) m Φ := by
    intro m Φ
    unfold etcdLeaseRevokeSpecV etcdLeaseRevokeSpecW
    have hu : kvOpAu (GF := GF) γr.kv (.leaseRevoke m) (fun _ => iprop(True)) =
        kvOpAu γk (.leaseRevoke m) (fun _ => iprop(True)) := by
      simp only [kvOpAu, kvAu, etcdKV, hk.1]
    rw [← hu]
    iintro ⟨-, #Hau, HΦ⟩
    isplitl []
    · iapply (v3rpc.etcdModelOfServer_etcdRevokeOk E γr false m).2
      isplitr
      · ipureintro; rfl
      iexists (fun _ : KVState => iprop(□ True))
      imodintro
      iapply kvOpAu_kvAu1 γr.kv (.leaseRevoke m) (fun _ => iprop(True))
      iexact Hau
    iintro %r -
    iapply HΦ
  iintro #H
  iapply grpcRunOkMd_mono_with (Req := pbLeaseRevokeRequestU) (Rep := pbLeaseRevokeResponse)
    _ _ ics iprop(True) (GrpcSpec.md (etcdLeaseRevokeSpec (EM := v3rpc.etcdModelOfServer E γr false)))
    (leaseSpecMd (etcdLeaseRevokeSpecV γk))
    (leaseSpecMd_mono (Rq := pbLeaseRevokeRequestU) (Rp := pbLeaseRevokeResponse) _ _ _ hv)
  iframe H

theorem ttlEnt_served (γl : GName) (ql : Loc) (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (HLr : ∀ x ∈ v3rpc.leaseRegs ql, x ∈ regs) (hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (S : GrpcSpecMd (GF := GF) pbLeaseTimeToLiveRequest pbLeaseTimeToLiveResponse)
    (h : ∀ md m Φ Ψe, lease.lessorLb γl 0 ∗ leaseSpecMd (GF := GF) etcdLeaseTTLSpecV md m Φ Ψe ⊢ S md m Φ Ψe) :
    lease.lessorLb γl 0 ∗ ttlRun ql ics S ⊢
      grpcServesEnt ics sics regs sregs go!"/etcdserverpb.Lease/LeaseTimeToLive"
        (.unary ⟨leaseTTLReqWire, leaseTTLRespWire, leaseSpecMd etcdLeaseTTLSpecV, false⟩) :=
  leaseEnt_served ics sics regs sregs _ _ _ pbLeaseTimeToLiveRequestT pbLeaseTimeToLiveResponseT
    pbLeaseTimeToLiveRequest pbLeaseTimeToLiveResponse rfl rfl (lease.lessorLb γl 0) S
    (leaseSpecMd etcdLeaseTTLSpecV) h pbLeaseTimeToLiveRequestT_reg pbLeaseTimeToLiveResponseT_reg
    (HLr _ (by simp [v3rpc.leaseRegs])) hnd

theorem leasesEnt_served (γl : GName) (ql : Loc) (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (HLr : ∀ x ∈ v3rpc.leaseRegs ql, x ∈ regs) (hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (X : Unit → (LeaseLeasesRespM → IProp GF) → IProp GF)
    (S : GrpcSpecMd (GF := GF) pbLeaseLeasesRequest pbLeaseLeasesResponse)
    (h : ∀ md m Φ Ψe, lease.lessorLb γl 0 ∗ leaseSpecMd (GF := GF) X md m Φ Ψe ⊢ S md m Φ Ψe) :
    lease.lessorLb γl 0 ∗ leasesRun ql ics S ⊢
      grpcServesEnt ics sics regs sregs go!"/etcdserverpb.Lease/LeaseLeases"
        (.unary ⟨leaseLeasesReqWire, leaseLeasesRespWire, leaseSpecMd X, false⟩) :=
  leaseEnt_served ics sics regs sregs _ _ _ pbLeaseLeasesRequestT pbLeaseLeasesResponseT
    pbLeaseLeasesRequest pbLeaseLeasesResponse rfl rfl (lease.lessorLb γl 0) S
    (leaseSpecMd X) h pbLeaseLeasesRequestT_reg pbLeaseLeasesResponseT_reg
    (HLr _ (by simp [v3rpc.leaseRegs])) hnd

theorem grantEnt_served (γl : GName) (ql : Loc) (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (HLr : ∀ x ∈ v3rpc.leaseRegs ql, x ∈ regs) (hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (X : w64 × w64 → (LeaseGrantRespM → IProp GF) → IProp GF)
    (S : GrpcSpecMd (GF := GF) pbLeaseGrantRequestU pbLeaseGrantResponse)
    (h : ∀ md m Φ Ψe, lease.lessorLb γl 0 ∗ leaseSpecMd (GF := GF) X md m Φ Ψe ⊢ S md m Φ Ψe) :
    lease.lessorLb γl 0 ∗ grantRun ql ics S ⊢
      grpcServesEnt ics sics regs sregs go!"/etcdserverpb.Lease/LeaseGrant"
        (.unary ⟨leaseGrantReqWire, leaseGrantRespWire, leaseSpecMd X, false⟩) :=
  leaseEnt_served ics sics regs sregs _ _ _ pbLeaseGrantRequestT pbLeaseGrantResponseT
    pbLeaseGrantRequestU pbLeaseGrantResponse rfl rfl (lease.lessorLb γl 0) S
    (leaseSpecMd X) h pbLeaseGrantRequestT_reg pbLeaseGrantResponseT_reg
    (HLr _ (by simp [v3rpc.leaseRegs])) hnd

/-- The TTL view spec gives the member's mode-`none`/`mono` spec. -/
theorem ttlV_W (γl : GName) (md : GrpcMd) (m : w64 × Bool) (Φ : LeaseTTLRespM → IProp GF)
    (Ψe : GoString → IProp GF) :
    lease.lessorLb γl 0 ∗ leaseSpecMd (GF := GF) etcdLeaseTTLSpecV md m Φ Ψe ⊢
      GrpcSpec.md (etcdLeaseTTLSpec (GF := GF)) md m Φ Ψe :=
  leaseSpecMd_mono (Rq := pbLeaseTimeToLiveRequest) (Rp := pbLeaseTimeToLiveResponse) _ etcdLeaseTTLSpecV
    etcdLeaseTTLSpec (fun _ _ => by
    unfold etcdLeaseTTLSpec etcdLeaseTTLSpecW etcdLeaseTTLSpecV
    iintro ⟨-, H⟩
    iexact H) md m Φ Ψe

/-- **The auth-off Lease entries in the mode `lm`, served** (`etcdLeaseSvc γl lm`): from the handlers'
run contracts at the member's specs, the view's from them (`etcdLease*V_M`) with the lessor's lower
bound `0`. -/
theorem leaseEnts_none (γl : GName) (ql : Loc) (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (HLr : ∀ x ∈ v3rpc.leaseRegs ql, x ∈ regs) (hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (γk : KVNames) (name : GoString) (ent : GrpcSvcEntry GF)
    (he : etcdLeaseSvc (GF := GF) γl γk .none name = some ent)
    (hka : name ≠ go!"/etcdserverpb.Lease/LeaseKeepAlive") :
    □ (lease.lessorLb γl 0 ∗ ttlRun ql ics (GrpcSpec.md etcdLeaseTTLSpec) ∗
        leasesRun ql ics (GrpcSpec.md etcdLeaseLeasesSpecAny)) ⊢
      grpcServesEnt ics sics regs sregs name ent := by
  unfold etcdLeaseSvc at he
  split at he
  · simp at he
  split at he
  · subst_vars
    simp only [Option.some.injEq] at he
    subst he
    refine .trans ?_ (leasesEnt_served γl ql ics sics regs sregs HLr hnd _ _ (leaseSpecMd_mono (Rq := pbLeaseLeasesRequest) (Rp := pbLeaseLeasesResponse) _
      etcdLeaseLeasesSpecAnyW etcdLeaseLeasesSpecAny
      (fun _ _ => by unfold etcdLeaseLeasesSpecAny; iintro ⟨-, H⟩; iexact H)))
    iintro #⟨#Hlb, -, #H⟩
    iframe #
  split at he
  · subst_vars
    simp only [Option.some.injEq] at he
    subst he
    refine .trans ?_ (ttlEnt_served γl ql ics sics regs sregs HLr hnd _ (ttlV_W γl))
    iintro #⟨#Hlb, #H, -⟩
    iframe #
  · split at he <;> cases he

theorem leaseEnts_mono [EM : EtcdModel GF] (γl : GName) (ql : Loc) (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (HLr : ∀ x ∈ v3rpc.leaseRegs ql, x ∈ regs) (hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (γk γk' : KVNames) (hk : kvCongr γk' γk)
    (name : GoString) (ent : GrpcSvcEntry GF) (he : etcdLeaseSvc (GF := GF) γl γk .mono name = some ent)
    (hka : name ≠ go!"/etcdserverpb.Lease/LeaseKeepAlive") :
    □ (lease.lessorLb γl 0 ∗ ttlRun ql ics (GrpcSpec.md etcdLeaseTTLSpec) ∗
        leasesRun ql ics (GrpcSpec.md (etcdLeaseLeasesSpec γl)) ∗
        grantRun ql ics (GrpcSpec.md (leaseRightPre γk' (etcdLeaseGrantSpec γl)))) ⊢
      grpcServesEnt ics sics regs sregs name ent := by
  unfold etcdLeaseSvc at he
  split at he
  · subst_vars
    simp only [Option.some.injEq] at he
    subst he
    refine .trans ?_ (grantEnt_served γl ql ics sics regs sregs HLr hnd _ _ (leaseSpecMd_mono (Rq := pbLeaseGrantRequestU) (Rp := pbLeaseGrantResponse) _
      (etcdLeaseGrantSpecV γl γk) (leaseRightPre γk' (etcdLeaseGrantSpec γl))
      (fun m Φ => by
        have h := etcdLeaseGrantSpecV_M (Gg := hG.goose_globalGS) γl γk γk' hk m Φ
        unfold leaseRightPre at h
        unfold etcdLeaseGrantSpec leaseRightPre
        iintro ⟨-, H⟩
        iapply h $$ H)))
    iintro #⟨#Hlb, -, -, #H⟩
    iframe #
  split at he
  · subst_vars
    simp only [Option.some.injEq] at he
    subst he
    refine .trans ?_ (leasesEnt_served γl ql ics sics regs sregs HLr hnd _ _ (leaseSpecMd_mono (Rq := pbLeaseLeasesRequest) (Rp := pbLeaseLeasesResponse) _
      (etcdLeaseLeasesSpecW γl) (etcdLeaseLeasesSpec γl)
      (fun _ _ => by unfold etcdLeaseLeasesSpec; iintro ⟨-, H⟩; iexact H)))
    iintro #⟨#Hlb, -, #H, -⟩
    iframe #
  split at he
  · subst_vars
    simp only [Option.some.injEq] at he
    subst he
    refine .trans ?_ (ttlEnt_served γl ql ics sics regs sregs HLr hnd _ (ttlV_W γl))
    iintro #⟨#Hlb, #H, -, -⟩
    iframe #
  · split at he <;> cases he

theorem leaseEnts_rev_at [EM : EtcdModel GF] (γl localL : GName) (R : IProp GF) (ql : Loc) (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (HLr : ∀ x ∈ v3rpc.leaseRegs ql, x ∈ regs) (hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (name : GoString) (ent : GrpcSvcEntry GF)
    (γk γk' : KVNames) (hk : kvCongr γk' γk)
    (he : etcdLeaseSvc (GF := GF) γl γk .revocable name = some ent)
    (hka : name ≠ go!"/etcdserverpb.Lease/LeaseKeepAlive") :
    □ (lease.lessorLb γl 0 ∗ lease.lessorLb localL 0 ∗ ttlRun ql ics (GrpcSpec.md (etcdLeaseTTLSpecLive localL R)) ∗
        leasesRun ql ics (GrpcSpec.md (etcdLeaseLeasesSpecLive γl)) ∗
        revokeRun ql ics (leaseSpecMd (etcdLeaseRevokeSpecV γk)) ∗
        grantRun ql ics (leaseSpecMd (etcdLeaseGrantSpecLiveV γl γk))) ⊢
      grpcServesEnt ics sics regs sregs name ent := by
  unfold etcdLeaseSvc at he
  split at he
  · subst_vars
    simp only [Option.some.injEq] at he
    subst he
    refine .trans ?_ (grantEnt_served γl ql ics sics regs sregs HLr hnd
      (etcdLeaseGrantSpecLiveV γl γk) (leaseSpecMd (etcdLeaseGrantSpecLiveV γl γk))
      (fun _ _ _ _ => by iintro ⟨-, H⟩; iexact H))
    iintro #⟨#Hlb, -, -, -, -, #H⟩
    iframe #
  split at he
  · subst_vars
    simp only [Option.some.injEq] at he
    subst he
    refine .trans ?_ (leasesEnt_served γl ql ics sics regs sregs HLr hnd _ _ (leaseSpecMd_mono (Rq := pbLeaseLeasesRequest) (Rp := pbLeaseLeasesResponse) _
      (etcdLeaseLeasesSpecLiveV γl) (etcdLeaseLeasesSpecLive γl)
      (fun m Φ => by
        unfold etcdLeaseLeasesSpecLive
        iintro ⟨#Hlb, H⟩
        iapply (etcdLeaseLeasesSpecLiveV_M γl 0 m Φ) $$ [Hlb H]
        iframe #
        iexact H)))
    iintro #⟨#Hlb, -, -, #H, -⟩
    iframe #
  split at he
  · subst_vars
    simp only [Option.some.injEq] at he
    subst he
    refine .trans ?_ (ttlEnt_served localL ql ics sics regs sregs HLr hnd _ (leaseSpecMd_mono (Rq := pbLeaseTimeToLiveRequest) (Rp := pbLeaseTimeToLiveResponse) _
      etcdLeaseTTLSpecV (etcdLeaseTTLSpecLive localL R)
      (fun m Φ => by
        unfold etcdLeaseTTLSpecLive
        iintro ⟨#Hlb, H⟩
        iapply (etcdLeaseTTLSpecV_M localL R 0 m Φ) $$ [Hlb H]
        iframe #
        iexact H)))
    iintro #⟨-, #Hlb, #H, -, -⟩
    iframe #
  split at he
  · subst_vars
    simp only [Option.some.injEq] at he
    subst he
    refine .trans ?_ (leaseEnt_served ics sics regs sregs _
      (functions go_etcd_io.etcd.api.v3.etcdserverpb._Lease_LeaseRevoke_Handler [])
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql)
      pbLeaseRevokeRequestT pbLeaseRevokeResponseT
      pbLeaseRevokeRequestU pbLeaseRevokeResponse rfl rfl iprop(True)
      (leaseSpecMd (etcdLeaseRevokeSpecV γk)) (leaseSpecMd (etcdLeaseRevokeSpecV γk))
      (fun _ _ _ _ => by iintro ⟨-, H⟩; iexact H) pbLeaseRevokeRequestT_reg pbLeaseRevokeResponseT_reg
      (HLr _ (by simp [v3rpc.leaseRegs])) hnd)
    iintro #⟨-, -, -, -, #HR, -⟩
    iframe HR
  · cases he

theorem leaseEnts_rev [EM : EtcdModel GF] (γl : GName) (R : IProp GF) (ql : Loc) (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (HLr : ∀ x ∈ v3rpc.leaseRegs ql, x ∈ regs) (hnd : ((regs ++ sregs).map Prod.fst).Nodup)
    (name : GoString) (ent : GrpcSvcEntry GF)
    (γk γk' : KVNames) (hk : kvCongr γk' γk)
    (he : etcdLeaseSvc (GF := GF) γl γk .revocable name = some ent)
    (hka : name ≠ go!"/etcdserverpb.Lease/LeaseKeepAlive") :
    □ (lease.lessorLb γl 0 ∗ ttlRun ql ics (GrpcSpec.md (etcdLeaseTTLSpecLive γl R)) ∗
        leasesRun ql ics (GrpcSpec.md (etcdLeaseLeasesSpecLive γl)) ∗
        revokeRun ql ics (leaseSpecMd (etcdLeaseRevokeSpecV γk)) ∗
        grantRun ql ics (leaseSpecMd (etcdLeaseGrantSpecLiveV γl γk))) ⊢
      grpcServesEnt ics sics regs sregs name ent := by
  iintro #⟨#Hlb, #HT, #HL, #HR, #HG⟩
  iapply leaseEnts_rev_at (EM := EM) γl γl R ql ics sics regs sregs HLr hnd name ent γk γk' hk he hka
  imodintro; iframe #

-- END LEASE

local instance grantPast_local_persistent (γ : GName) (k : KVNames) (P : List EntryModel) (id : w64) :
    Persistent (grantPast (GF := GF) γ k P id) := by
  unfold grantPast grantListingFloor
  infer_instance

/-- **`v3rpc.lessorGrantOkLM_server` from the lessor's mode alone** (#98 srvd-off, 2026-12-19): the grant at the
lessor's history in the monotone mode needs of `lease.srvInv` only its mode (`lease.leaseGrantedAt_of_live`), which
`srvLeaseRdN` keeps; not the peers' round tripper. -/
theorem lessorGrantOkLM_of_mode [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (s : Loc) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (S : IProp GF) (h : srvGrantsLeases E ρ) (hlm : ρ.rd.kv.lm ≠ .revocable) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      lease.lessorModeIs (mvcc.api.mvccLeases E.γ) true ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthAt s E ∗ □ (|==> idCred ρ.ids 1) ∗
      □ (S -∗ srvLeadTimeReader s ∗ E.RD ∗ (srvLeadTimeReader s ∗ E.RD -∗ S)) ⊢
      v3rpc.lessorGrantOkLM ρ.kv.au s E ρ S := by
  iintro ⟨#Hpkg, #Hmo, #Hq, #Hrd, #Hau, #Hcred, #HS⟩
  ihave #HL := v3rpc.lessorGrantOkLiveM_server s E ρ γr S (fun _ => True) (fun _ _ hr => absurd hr hlm) h $$ []
  · iframe #
  unfold v3rpc.lessorGrantOkLM
  iapply v3rpc.lessorGrantOkGM_mono ρ.kv.au s E ρ S (v3rpc.grantLiveG E) _ (fun _ => True) (fun _ => True)
    (fun _ h => h)
  iframe HL
  iintro !> %m %id Hg
  iunfold v3rpc.grantLiveG at Hg
  icases Hg with ⟨%i, %l, #Hgr, -⟩
  ihave ⟨%j, -, #Hgj⟩ := lease.leaseGrantedAt_of_live (mvcc.api.mvccLeases E.γ) i id l $$ [$Hmo $Hgr]
  iexists j; iexact Hgj

set_option maxHeartbeats 2100000 in
-- BEGIN LEASE2
/-- **The auth-off Lease entries of a real member, served** (`etcdLeaseSvc (mvccLeases E.γ) lm`): the
handlers' run contracts at the member's specs in its lease mode `lm` (as `etcdstart.kv_lease_served`'s,
from the lease service `grpcLeaseUp` registered, the lease reads' and grant's server contracts and the
run pools), then the view's entries from them (`leaseEnts_none`/`_mono`/`_rev`). Over the TTL contract
`wp_ttl : leaseTimeToLive.specPeer` (narrow R1, 2026-12-21); `leaseEnts_served` is the instance under
`leasePeersOk`. -/
theorem leaseEnts_servedP [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (wp_ttl : EtcdServer.leaseTimeToLive.specPeer (GF := GF) (hG := hG)) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (A : v3rpc.KVAns GF) (sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (il im iu : GoFunc) (lm : lease.Mode) (hρ : ρ.rd = γr) (hm : γr.kv.lm = lm)
    (γk : KVNames) (hk : kvCongr ρ.kv γk)
    (hA : A.revR = mvcc.api.mvccReaders E.γ 1) (hau : ρ.kv.au = false)
    (Hrb : receiptBound GF ≤ 2 ^ 48) (HT : threadBound GF ≤ 2 ^ 30 - 1)
    (HL : srvLevels (GF := GF)) (hnd : ((regs ++ sregs).map Prod.fst).Nodup) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ etcdstart.srvLeaseRdN s E lm ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗ etcdstart.grpcLeaseUp s A regs ∗
        (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk il (srvLgReader s) Q) ∗
        (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk im iprop(True) Q) ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ⊢
      |={⊤}=> □ ∀ (name : GoString) (ent : GrpcSvcEntry GF),
        ⌜etcdLeaseSvc (GF := GF) (mvcc.api.mvccLeases E.γ) γk lm name = some ent ∧
          name ≠ go!"/etcdserverpb.Lease/LeaseKeepAlive"⌝ -∗
        grpcServesEnt [il, im, iu] sics regs sregs name ent := by
  iintro ⟨#Pv3, #Psrv, #HreqM, #HrdM, #HaLb, #Hlr, #Hb, #Hrp, #Hlu, #Hil, #Him, #Hiu⟩
  -- the one gRPC slot, a run's bundle with its level-0 token (as `kv_lease_served_core`)
  have h1 : srvRunBundle s E γr ⊢
      (client.etcdGrpcSlot s E γr) ∗ iprop(True) := by
    iintro H
    ihave H := (client.etcdGrpcSlot_bundle s E γr).1 $$ H
    iframe
  have h2 : (client.etcdGrpcSlot s E γr) ∗ iprop(True) ⊢
      srvRunBundle s E γr := by
    iintro ⟨H, -⟩
    iapply (client.etcdGrpcSlot_bundle s E γr).2
    iexact H
  -- (no-mode N3 m5a) the store runs, `.on γa`, kept disabled by `kvInv` at `au = false`
  ihave %hM := isServerReadM_authOn ρ.kv.au s E γr $$ HrdM
  ihave #Hauth := srvAuthAt_of_viewsM ρ.kv.au s E ρ γr $$ []
  · iframe #
  ihave %hNx : ⌜E.Nx = srvApi.kvNx γr⌝ $$ []
  · ihave #Hinvs : srvKVInvs E γr $$ []
    · iunfold isServerReadM at HrdM
      icases HrdM with ⟨%v, Hv⟩
      iunfold srvReadFieldsAtM at Hv
      icases Hv with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HU, -⟩
      iapply srvKVInvsM_onPart s E γr $$ HU
    iunfold srvKVInvs at Hinvs
    icases Hinvs with ⟨-, -, -, -, -, -, %h, -⟩
    ipureintro; rw [h]; rfl
  ihave #HaLL := srvAuthLeaseLb_of_server ρ.kv.au s E γr (Or.inr hM) $$ []
  · iframe #
  icases v3rpc.srvHeaderFacts_server ρ.kv.au s E ρ $$ HreqM with ⟨%cs, %ms, #Hhf⟩
  iunfold etcdstart.srvLeaseRdN at Hlr
  icases Hlr with ⟨-, #Hlrd, #Hpool, #Hlmode, -⟩
  ihave #HLR := v3rpc.raftLeaseRead_serverP wp_ttl s E ρ γr (mvcc.api.mvccLeases E.γ) cs ms HT
      (Nat.le_trans Hrb (Nat.pow_le_pow_right (by decide) (by decide))) $$ []
  · iframe #
  ihave #HRI : lease.lessorRdInv (mvcc.api.mvccLeases E.γ) $$ []
  · iunfold srvLessorRd at Hlrd
    icases Hlrd with ⟨%lp, -, #Hinv⟩
    iunfold lease.lessorInv at Hinv
    icases Hinv with ⟨-, -, -, #H⟩
    iexact H
  imod (lease.lessorLb_get (mvcc.api.mvccLeases E.γ) ⊤ (fun _ _ => CoPset.mem_full)) $$ HRI with ⟨%m0, #Hlb⟩
  ihave #Hlb0 := lease.lessorLb_le (mvcc.api.mvccLeases E.γ) 0 (Nat.zero_le _) $$ Hlb
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hpub
  iunfold etcdstart.grpcLeaseUp at Hlu
  icases Hlu with ⟨%ql, %pl, %lcid, %lmid, %HLr, #Hql, #Hlat⟩
  ihave #Hil' := Hil $$ %v3rpc.learnerReqOk
  ihave #Him' := Him $$ %v3rpc.learnerReqOk
  cases lm with
  | none =>
    ihave #Hlms := client.etcd_leaseReadMethodsOk pl ql s A lcid lmid E ρ.kv.au γr (mvcc.api.mvccLeases E.γ)
        il im iu hA $$ []
    · iframe #
    ihave #Hks := client.srvRunOks_of_slot s E γr [il, im, iu]
        (client.etcdGrpcSlot s E γr) iprop(True) h1 h2 HL
        (client.etcdLeaseReadMethods ql) $$ []
    · iframe #
    simp only [client.etcdLeaseReadMethods, pbLeaseLeasesRequestT, pbLeaseLeasesResponseT,
      pbLeaseTimeToLiveRequestT, pbLeaseTimeToLiveResponseT]
    ihave ⟨#HT1, #Hks⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    ihave ⟨#HL1, -⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    imodintro
    iintro !> %name %ent %he
    obtain ⟨he, hka⟩ := he
    iapply (leaseEnts_none (mvcc.api.mvccLeases E.γ) ql [il, im, iu] sics regs sregs HLr hnd γk name ent he hka)
    imodintro
    iframe #
  | mono =>
    have hlg : ρ.rd.kv.lg = true := by rw [KVNames.lg_eq, hρ, hm]; decide
    ihave #Hmo : lease.lessorModeIs (mvcc.api.mvccLeases E.γ) true $$ []
    · iExactEq Hlmode; rfl
    ihave #HGL := lessorGrantOkLM_of_mode s E ρ γr iprop(client.etcdRunSlot s E γr ∗ levelTok 0)
        hlg (by rw [hρ, hm]; decide) $$ []
    · iframe #
      isplitr
      · iintro !>
        imodintro
        iunfold idCred
        ipureintro; exact Hrb
      iintro !> ⟨HR, Ht⟩
      unfold client.etcdRunSlot
      icases HR with ⟨Hlt, Hst, Hlg, Hrr, Hrd⟩
      iframe Hlt Hrd
      iintro ⟨Hlt, Hrd⟩
      iframe
    ihave #Hlms := client.etcd_leaseGrantMethodsOk pl ql s A lcid lmid E ρ γr il im iu
        hA hau hNx (congrArg ReadNames.kv hρ) $$ []
    · iframe #
      iapply client.quotaRaiseOk_kvSlot s E ρ γr
      iframe #
      iintro !>; imodintro; iunfold idCred; ipureintro; exact Hrb
    ihave #Hks := client.srvRunOks_of_slot s E γr [il, im, iu]
        (client.etcdGrpcSlot s E γr) iprop(True) h1 h2 HL
        (client.etcdLeaseGrantMethods ql E γr) $$ []
    · iframe #
    simp only [client.etcdLeaseGrantMethods, pbLeaseGrantRequestT, pbLeaseGrantResponseT,
      pbLeaseLeasesRequestT, pbLeaseLeasesResponseT, pbLeaseTimeToLiveRequestT,
      pbLeaseTimeToLiveResponseT]
    ihave ⟨#HT1, #Hks⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    ihave ⟨#HL1, #Hks⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    ihave ⟨#HG1, -⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    imodintro
    iintro !> %name %ent %he
    obtain ⟨he, hka⟩ := he
    iapply (leaseEnts_mono (EM := v3rpc.etcdModelOfServer E γr false) (mvcc.api.mvccLeases E.γ) ql
      [il, im, iu] sics regs sregs HLr hnd γk γr.kv (by rw [← hρ]; exact hk) name ent he hka)
    imodintro
    iframe #
  | revocable =>
    ihave #HR0 := client.etcd_leaseRevokeRun pl ql s A lcid lmid E ρ γr il im iu hρ hNx hau
        (by rw [hρ]; exact hm) Hrb HL $$ []
    · iframe #
    ihave #HR := revokeRun_of_member ql [il, im, iu] E γr γk (by rw [← hρ]; exact hk) $$ HR0
    have hlg : ρ.rd.kv.lg = true := by rw [KVNames.lg_eq, hρ, hm]; decide
    ihave #HGL := v3rpc.lessorGrantOkLiveM_server s E ρ γr
        iprop(client.etcdRunSlot s E γr ∗ levelTok 0) (fun q => q.2 = W64 0)
        (fun _ h _ => h) hlg $$ []
    · iframe #
      isplitr
      · iintro !>
        imodintro
        iunfold idCred
        ipureintro; exact Hrb
      iintro !> ⟨HR, Ht⟩
      unfold client.etcdRunSlot
      icases HR with ⟨Hlt, Hst, Hlg, Hrr, Hrd⟩
      iframe Hlt Hrd
      iintro ⟨Hlt, Hrd⟩
      iframe
    ihave #Hlms := client.etcd_leaseGrantLiveMethodsOk pl ql s A lcid lmid E ρ γr il im iu
        hA hau hNx (congrArg ReadNames.kv hρ) $$ []
    · iframe #
      iapply client.quotaRaiseOk_kvSlot s E ρ γr
      iframe #
      iintro !>; imodintro; iunfold idCred; ipureintro; exact Hrb
    ihave #Hks := client.srvRunOks_of_slot s E γr [il, im, iu]
        (client.etcdGrpcSlot s E γr) iprop(True) h1 h2 HL
        (client.etcdLeaseGrantLiveMethods ql s E γr) $$ []
    · iframe #
    simp only [client.etcdLeaseGrantLiveMethods, pbLeaseGrantRequestT, pbLeaseGrantResponseT,
      pbLeaseLeasesRequestT, pbLeaseLeasesResponseT, pbLeaseTimeToLiveRequestT,
      pbLeaseTimeToLiveResponseT]
    ihave ⟨#HT1, #Hks⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    ihave ⟨#HL1, #Hks⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    ihave ⟨#HG1, -⟩ := BigSepL.bigSepL_cons.1 $$ Hks
    -- Each grant caller can supply its own log bound. All resources shared
    -- across invocations are persistent, including the bound itself.
    ihave #Hpast : iprop(□ ∀ P : List EntryModel, (⌜P = []⌝ ∨ monoListLbOwn γk.rlog P) -∗
        grantRun ql [il, im, iu] (GrpcSpec.md (leaseRightPre γr.kv
          (etcdLeaseGrantSpecGR (EM := v3rpc.etcdModelOfServer E γr false)
            (fun _ id => grantPast (mvcc.api.mvccLeases E.γ) γk P id) (fun m => m.2 = W64 0))))) $$ []
    · iintro !> %P #HP
      let G : w64 × w64 → w64 → IProp GF := fun _ id => grantPast (mvcc.api.mvccLeases E.γ) γk P id
      ihave #HGL := v3rpc.lessorGrantOkReceipt_server G s E ρ γr iprop(client.etcdRunSlot s E γr ∗ levelTok 0)
          hlg (fun m => m.2 = W64 0) (fun _ h _ => h) $$ []
      · iframe #
        isplitr
        · iintro !>; imodintro; iunfold idCred; ipureintro; exact Hrb
        isplitr
        · iintro !> %m -
          have hm' : ρ.kv.lm = .revocable := by change ρ.rd.kv.lm = _; rw [hρ, hm]
          have hr : ρ.kv.rlog = γk.rlog := hk.2.2.2.2.2.2.1
          have heq : G = fun _ id => grantPast (GF := GF) (mvcc.api.mvccLeases E.γ) ρ.kv P id := by
            funext req id
            simp only [G, grantPast, grantListingFloor, hr, kvLeases_kvCongr hk]
          rw [heq]
          iapply etcdstart.grantObserve_past s E ρ hm' P m
          rw [hρ, hr]
          iframe HrdM HP
        iintro !> ⟨HR, Ht⟩
        unfold client.etcdRunSlot
        icases HR with ⟨Hlt, Hst, Hlg, Hrr, Hrd⟩
        iframe Hlt Hrd
        iintro ⟨Hlt, Hrd⟩
        iframe
      ihave #Hlms := client.etcd_leaseGrantLiveMethodsOkAt G pl ql s A lcid lmid E ρ γr il im iu
          hA hau hNx (congrArg ReadNames.kv hρ) $$ []
      · iframe #
        iapply client.quotaRaiseOk_kvSlot s E ρ γr
        iframe #
        iintro !>; imodintro; iunfold idCred; ipureintro; exact Hrb
      ihave #Hks := client.srvRunOks_of_slot s E γr [il, im, iu]
          (client.etcdGrpcSlot s E γr) iprop(True) h1 h2 HL
          (client.etcdLeaseGrantLiveMethodsAt G ql s E γr) $$ []
      · iframe #
      simp only [client.etcdLeaseGrantLiveMethodsAt, pbLeaseGrantRequestT, pbLeaseGrantResponseT,
        pbLeaseLeasesRequestT, pbLeaseLeasesResponseT, pbLeaseTimeToLiveRequestT,
        pbLeaseTimeToLiveResponseT]
      ihave ⟨-, #Hks⟩ := BigSepL.bigSepL_cons.1 $$ Hks
      ihave ⟨-, #Hks⟩ := BigSepL.bigSepL_cons.1 $$ Hks
      ihave ⟨#HG1, -⟩ := BigSepL.bigSepL_cons.1 $$ Hks
      iExactEq HG1; rfl
    imodintro
    iintro !> %name %ent %he
    obtain ⟨he, hka⟩ := he
    iapply (leaseEnts_rev (EM := v3rpc.etcdModelOfServer E γr false) (mvcc.api.mvccLeases E.γ)
      (leaseTTLRow s (mvcc.api.mvccLeases E.γ)) ql [il, im, iu] sics regs sregs HLr hnd name ent γk γr.kv
      (by rw [← hρ]; exact hk) he hka)
    imodintro
    iframe #
    iapply grantRun_both (EM := v3rpc.etcdModelOfServer E γr false)
      (mvcc.api.mvccLeases E.γ) γk γr.kv (by rw [← hρ]; exact hk)
    isplitr
    · iExactEq HG1; rfl
    iexact Hpast

/-- **The auth-off Lease entries of a real member, served, under `leasePeersOk`**: `leaseEnts_servedP` over the
linked `leaseTimeToLive` under `leasePeersOk`. -/
theorem leaseEnts_served [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (A : v3rpc.KVAns GF) (sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (il im iu : GoFunc) (lm : lease.Mode) (hρ : ρ.rd = γr) (hm : γr.kv.lm = lm)
    (γk : KVNames) (hk : kvCongr ρ.kv γk)
    (hA : A.revR = mvcc.api.mvccReaders E.γ 1) (hau : ρ.kv.au = false)
    (Hrb : receiptBound GF ≤ 2 ^ 48) (HT : threadBound GF ≤ 2 ^ 30 - 1) (hP : leasePeersOk)
    (HL : srvLevels (GF := GF)) (hnd : ((regs ++ sregs).map Prod.fst).Nodup) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ etcdstart.srvLeaseRdN s E lm ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗ etcdstart.grpcLeaseUp s A regs ∗
        (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk il (srvLgReader s) Q) ∗
        (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk im iprop(True) Q) ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ⊢
      |={⊤}=> □ ∀ (name : GoString) (ent : GrpcSvcEntry GF),
        ⌜etcdLeaseSvc (GF := GF) (mvcc.api.mvccLeases E.γ) γk lm name = some ent ∧
          name ≠ go!"/etcdserverpb.Lease/LeaseKeepAlive"⌝ -∗
        grpcServesEnt [il, im, iu] sics regs sregs name ent :=
  leaseEnts_servedP (EtcdServer.wp_leaseTimeToLive hP)
    s E ρ γr A sics regs sregs il im iu lm hρ hm γk hk hA hau Hrb HT HL hnd

-- END LEASE2

-- BEGIN LAW
/-- **In lease mode `.none` the lease table names no lessor** (Condition L in Lean, hServe 2026-12-10): its entries
are `LeaseLeases` at `etcdLeaseLeasesSpecAnyW` and `LeaseTimeToLive` at `etcdLeaseTTLSpecV`, neither of which reads
`γl` (`etcdLeaseSvc`, `S2Interim.lean`). -/
theorem etcdLeaseSvc_none_indep (γl γl' : GName) (γk : KVNames) :
    etcdLeaseSvc (GF := GF) γl γk .none = etcdLeaseSvc γl' γk .none := rfl

/-- The registration proof uses just the lease handlers at the member address.
The running lessor may be a fresh generation of the client-facing history. -/
abbrev ServesLeaseEntries (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (L : IProp GF)
    (admits : GoString → GrpcSvcEntry GF → Prop) : Prop :=
  ∀ (A : v3rpc.KVAns GF) (sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (il im iu : GoFunc), A.revR = mvcc.api.mvccReaders E.γ 1 →
    receiptBound GF ≤ 2 ^ 48 → threadBound GF ≤ 2 ^ 30 - 1 →
    ((regs ++ sregs).map Prod.fst).Nodup →
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗ L ∗
        srvRevokeBuilt s E ∗ srvRunPool s E ρ.rd ∗ etcdstart.grpcLeaseUp s A regs ∗
        (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk il (srvLgReader s) Q) ∗
        (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk im iprop(True) Q) ∗
        srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ⊢
      |={⊤}=> □ ∀ (name : GoString) (ent : GrpcSvcEntry GF),
        ⌜admits name ent⌝ -∗
        grpcServesEnt [il, im, iu] sics regs sregs name ent

abbrev ServesLeaseAt (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView)
    (mid : w64) (L : IProp GF) : Prop :=
  ServesLeaseEntries s E ρ L (fun name ent => etcdLeaseSvc (GF := GF) (Γ.ls mid) Γ.kv Γ.kv.lm name = some ent ∧
    name ≠ go!"/etcdserverpb.Lease/LeaseKeepAlive")


/-- **What the `LeaseKeepAlive` entry takes of the member's lease part `L`** (#101 item 2, 2026-12-21): in the
revocable mode (the only one whose table has the entry), the lessor's reader side and reader pool and the peers'
round tripper the renewals forward through (`kaEnt_served`). The member's `srvLeaseRdN` gives them
(`kaReadyAt_srvLeaseRdN`), as a restarted member's lease readiness does. -/
abbrev KaReadyAt (s : Loc) (E : apply.AEnv GF) (Γ : DistView) (L : IProp GF) : Prop :=
  Γ.kv.lm = .revocable →
    (L ⊢ srvLessorRd s (mvcc.api.mvccLeases E.γ) ∗ lease.lessorRdPool (mvcc.api.mvccLeases E.γ) ∗ srvPeerRt s)

theorem kaReadyAt_srvLeaseRdN (s : Loc) (E : apply.AEnv GF) (Γ : DistView) :
    KaReadyAt (GF := GF) s E Γ (etcdstart.srvLeaseRdN s E Γ.kv.lm) := by
  intro _
  unfold etcdstart.srvLeaseRdN
  iintro ⟨#Hrt, #Hr, #Hp, -⟩
  iframe #

/-- The same registered receiver and interceptors passed out by `grpcUpMAt`.
The extra constructor result may be linear. This observation keeps it on
the *same* configuration that serves the KV, Lease and Watch entries. -/
def registrationAt (extra : Loc → v3rpc.GrpcCfg GF → Loc → IProp GF)
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (wl : Option KVWl) (c : GrpcSrvCfg GF) : IProp GF :=
  iprop(∃ (C : v3rpc.GrpcCfg GF) (q pw ql pc pa pm : Loc) (il im iu : GoFunc),
    ⌜C.A = v3rpc.srvKVAnsM ρ.kv.au s E ρ ρ.rd wl (W64 0) [] .none 0 none ∧ C.E = E ∧
      v3rpc.serverRegsOk q pw ql pc pa pm c.regs c.sregs ∧ c.ics = [il, im, iu]⌝ ∗
    (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk il (srvLgReader s) Q) ∗
    (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk im iprop(True) Q) ∗
    srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
    (∃ ims is : GoFunc, ⌜c.sics = [ims, is]⌝ ∗ srvStreamInterceptorOk ims iprop(True) ∗
      srvStreamInterceptorWOk is (levelTok 0)) ∗ extra s C pm)

/-- **The server `v3rpc.Server` built serves etcd's auth-off table**, whatever it is to be served on (`LP`, passed on). The server's goroutine rights
(`srvGoRes`) come back. -/
theorem Serve_dist.servesOff_registeredOn [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt netExt] [HasExt reflectExt]
    [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [go_etcd_io.etcd.client.v3.Assumptions]
    (h_kvNR : Serve_dist.kvNR.law (GF := GF) (hG := hG)) (Hms : v3rpc.ServerMethodSets)
    [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    (extra : Loc → v3rpc.GrpcCfg GF → Loc → IProp GF)
    (s : Loc) (ρ : ReqNames) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (mid : w64) (Γ : DistView) (wl : Option KVWl) (γn : NetNames GF)
    (gs : Loc) (LP : List GoString → IProp GF) (cid mid' : w64) (R : v3rpc.WSrv GF)
    (hauth : Γ.auth = false) (hau : ρ.kv.au = false)
    (hk : kvCongr ρ.rd.kv Γ.kv) (HL : srvLevels (GF := GF))
    (L : IProp GF) [Persistent L] (leaseEntries : ServesLeaseAt s E ρ Γ mid L)
    (kaReady : KaReadyAt s E Γ L) :
  (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      kvWlIs ρ.kv wl ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
      srvRunPool s E ρ.rd ∗ srvRevokeBuilt s E ∗ srvServeFacts s E cfg ∗ L ∗
      srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗
      etcdstart.memberReadSlots s ρ.rd ∗
      (∃ γd, srvProcOk γn s mid γd) ∗
      etcdstart.grpcUpMOn ρ.kv.au s E ρ ρ.rd wl gs LP cid mid' R extra ={⊤}=∗
    ∃ (c : GrpcSrvCfg GF) (svcs : List GoString),
      grpcSrvNew gs c.ics c.sics svcs c.regs c.sregs ∗ LP svcs ∗ srvGoRes s ∗ ⌜grpcSrvNodup c⌝ ∗
      registrationAt extra s E ρ wl c ∗ grpcServes (etcdSvcW (GF := GF) Γ wl mid) c.ics c.sics c.regs c.sregs ∗
      -- (#102 item 9) `Range`, at any floor the member keeps
      □ ∀ fl : Nat → IProp GF, client.rangeFloorOk E fl -∗
        grpcServesEnt c.ics c.sics c.regs c.sregs go!"/etcdserverpb.KV/Range" (rangeEntF Γ.kv fl)) := by
  have Hrb48 : receiptBound GF ≤ 2 ^ 48 := ReceiptBoundLe.le (GF := GF) (2 ^ 48)
  have Hrb62 : receiptBound GF ≤ 2 ^ 62 :=
    Nat.le_trans Hrb48 (Nat.pow_le_pow_right (by decide) (by decide))
  have Htb : threadBound GF ≤ 2 ^ 28 := ThreadBoundLe.le (GF := GF) (2 ^ 28)
  have HT : threadBound GF ≤ 2 ^ 30 - 1 := by omega
  have Htbr : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders := by
    rw [sync.rwmutex.actualMaxReaders_unseal]; omega

  iintro ⟨#Pv3, #Psrv, #Hpin, #HreqM, #HrdM, #HaLb, #Hrp, #Hrev, #Hsf, #Hlr, #Hcca, -, Hpc, Hup⟩
  icases Hup with ⟨%C, %q, %p, %pw, %pa, %il, %im, %iu, %ims, %is, %svcs, %regs, %sregs, %HC, #Hcfg,
    Hgsn, #Hq, #Hkvs, -, #Hws, #Hil, #Him, #Hiu, #Hnr, #HilNR, #HimNR, #Hims, #His, -, -, Hgo, Hlis, #Hlu, -, %ql, %pc, %pm, %Hregs, Hextra⟩
  obtain ⟨hA, hE, Hkv, -, Hwreg, hRs, hRE, hRw, -, hRm, hnd, hn⟩ := HC
  -- the member id: the process fact's and the configuration's
  icases Hpc with ⟨%γd, #Hproc⟩
  iunfold srvProcOk at Hproc
  icases Hproc with ⟨%l, %c, %st, %γ, -, -, #Hmid, -⟩
  ihave #Hcfg' := Hcfg
  iunfold v3rpc.grpcCfgOk at Hcfg'
  icases Hcfg' with ⟨-, -, -, -, -, -, -, -, -, #HmidC, -⟩
  ihave %hmid := typedPointsto_agree_wand _ _ _ _ _ $$ HmidC Hmid
  -- the server's views, at the deployment's auth setting (auth off: the store runs at `.on γa`, kept disabled)
  ihave %hM := isServerReadM_authOn ρ.kv.au s E ρ.rd $$ HrdM
  ihave #HrdF : isServerReadM false s E ρ.rd $$ []
  · rw [← hau]; iexact HrdM
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hpub
  -- the KV entries
  ihave #Hkva := client.kvServerAt_of_is p s C.A cid mid' C.n $$ Hkvs
  ihave #HpinM : kvWlIsM ρ.kv.au ρ.kv wl $$ []
  · rw [hau, kvWlIsM_false]; iexact Hpin
  ihave #Hkvr := h_kvNR p q s E ρ ρ.rd wl cid mid' C.n il im iu Γ.kv hau rfl hk Hrb62 HL (client.sint_etcdMaxTxnOps hn) $$ []
  · iframe #
    isplitr
    · ipureintro; obtain ⟨γa, h⟩ := hM; rw [h]; intro h'; cases h'
    isplitr
    · rw [← hA]; iexact Hkva
    isplitr
    · iintro !>
      imodintro
      iunfold idCred
      ipureintro; exact Hrb48
    isplitr
    · iexact Hil
    isplitr
    · iexact Him
    isplitr
    · iexact HilNR
    iexact HimNR
  -- the Lease entries
  imod leaseEntries C.A [ims, is] regs sregs il im iu (by rw [hA]; rfl) Hrb48 HT hnd $$ [] with #Hlse
  · iframe #
  -- the keep-alive entry's lessor facts (revocable mode only), with the lessor's lower bound `0`
  ihave Hka0 : iprop(|={⊤}=> □ (⌜Γ.kv.lm = .revocable⌝ →
      srvLessorRd s (mvcc.api.mvccLeases E.γ) ∗ lease.lessorRdPool (mvcc.api.mvccLeases E.γ) ∗ srvPeerRt s ∗
        lease.lessorLb (mvcc.api.mvccLeases E.γ) 0)) $$ []
  · by_cases hrev : Γ.kv.lm = .revocable
    · ihave ⟨#Hlrd, #Hpool, #Hprt⟩ := kaReady hrev $$ Hlr
      ihave #HRI : lease.lessorRdInv (mvcc.api.mvccLeases E.γ) $$ []
      · iunfold srvLessorRd at Hlrd
        icases Hlrd with ⟨%lp, -, #Hinv⟩
        iunfold lease.lessorInv at Hinv
        icases Hinv with ⟨-, -, -, #H⟩
        iexact H
      imod (lease.lessorLb_get (mvcc.api.mvccLeases E.γ) ⊤ (fun _ _ => CoPset.mem_full)) $$ HRI
        with ⟨%m0, #Hlb⟩
      ihave #Hlb0 := lease.lessorLb_le (mvcc.api.mvccLeases E.γ) 0 (Nat.zero_le _) $$ Hlb
      imodintro
      iintro !> -
      iframe #
    · imodintro
      iintro !> %h
      exact absurd h hrev
  imod Hka0 with #Hka0
  imodintro
  iexists ⟨[il, im, iu], [ims, is], regs, sregs⟩, svcs
  iframe Hgsn Hlis Hgo
  isplitr
  · ipureintro; exact hnd
  isplitl [Hextra]
  · iunfold registrationAt
    iexists C, q, pw, ql, pc, pa, pm, il, im, iu
    isplitr
    · ipureintro; exact ⟨hA, hE, Hregs, rfl⟩
    iframe Hextra
    isplitr; · iexact Hil
    isplitr; · iexact Him
    isplitr; · iexact Hiu
    iexists ims, is
    iframe Hims His
    ipureintro; rfl
  isplitr
  rotate_left
  · iintro !> %fl #Hfl
    have hm : (go!"/etcdserverpb.KV/Range", functions go_etcd_io.etcd.api.v3.etcdserverpb._KV_Range_Handler [],
        interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) ∈ regs :=
      Hkv _ (by simp [v3rpc.kvRegs])
    dsimp only
    have hsv : _ ⊢ grpcServesEnt [il, im, iu] [ims, is] regs sregs go!"/etcdserverpb.KV/Range"
        (rangeEntF (GF := GF) Γ.kv fl) := unaryNREnt_served [il, im, iu] [ims, is] regs sregs _ _ _ pbRangeRequestT pbRangeResponseT
      pbRangeRequest pbRangeResponse (client.neverNoSpace (client.etcdRangeSpecVF (GF := GF) Γ.kv fl)) rfl rfl pbRangeRequestT_reg
      pbRangeResponseT_reg hm hnd
    iapply hsv
    icases Hkvr with ⟨-, H2, -⟩
    iapply H2 $$ Hfl
  iunfold grpcServes
  iintro !> %name %ent %he
  unfold etcdSvcW at he
  rw [ite_eq_left hauth] at he
  cases hkv : etcdKvSvcW (GF := GF) Γ.kv wl name with
  | some e =>
    rw [hkv] at he
    have he' := Option.some.inj he
    subst he'
    by_cases hrs : name = go!"/etcdserverpb.KV/RangeStream"
    · -- the range stream (#101 item 7): served by the member's own store (`rsEnt_served`)
      subst hrs
      rw [etcdKvSvcW_rs Γ.kv wl] at hkv
      cases hkv
      have hany : E.authMode ≠ .any := by obtain ⟨γa, h⟩ := hM; rw [h]; intro h'; cases h'
      iapply (rsEnt_served q p s C.A cid mid' C.n E ρ Γ.kv hk [il, im, iu] ims is regs sregs
        (serverRegsOk_kvSReg Hregs) hnd hany HL Hms Hrb62)
      iframe #
    iapply (kvEnts_served Γ.kv wl q il im iu [ims, is] regs sregs Hkv hnd name e hkv hrs)
    icases Hkvr with ⟨#H1, #H2, #H3, #H4, #H5⟩
    imodintro
    iframe H1 H3 H4 H5
    iapply (grpcRunNRMd_mono_upd (Req := pbRangeRequest) (Rep := pbRangeResponse) _ _ _
      (client.neverNoSpace (client.etcdRangeSpecVF Γ.kv (fun _ => iprop(False)))) (client.neverNoSpace (client.etcdRangeSpecV Γ.kv))
      (fun md m Φ Ψe => (client.etcdRangeSpecV_VF_never Γ.kv (fun _ => iprop(False)) md m Φ Ψe).trans BIUpdate.intro))
    iapply H2
    iapply client.rangeFloorOk_none
  | none =>
    rw [hkv] at he
    cases hl : etcdLeaseSvc (GF := GF) (Γ.ls mid) Γ.kv Γ.kv.lm name with
    | some e =>
      rw [hl] at he
      have he' := Option.some.inj he
      subst he'
      by_cases hka : name = go!"/etcdserverpb.Lease/LeaseKeepAlive"
      · -- the keep-alive stream (revocable mode): served by the member's own lessor (`kaEnt_served`)
        subst hka
        obtain ⟨hrev, rfl⟩ := etcdLeaseSvc_ka_inv _ _ _ _ hl
        ihave ⟨#Hlrd, #Hpool, #Hprt, #Hlb0⟩ := Hka0 $$ %hrev
        obtain ⟨-, -, -, HLr, Hsreg, -⟩ := v3rpc.serverRegsOk_sub Hregs
        ihave #Hlu' := Hlu
        iunfold etcdstart.grpcLeaseUp at Hlu'
        icases Hlu' with ⟨%ql', %pl, %lcid, %lmid, %HLr', #Hql, #Hlat⟩
        have hg1 := HLr' (go!"/etcdserverpb.Lease/LeaseGrant",
          functions go_etcd_io.etcd.api.v3.etcdserverpb._Lease_LeaseGrant_Handler [],
          interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql')
          (by simp [v3rpc.leaseRegs])
        have hg2 := HLr (go!"/etcdserverpb.Lease/LeaseGrant",
          functions go_etcd_io.etcd.api.v3.etcdserverpb._Lease_LeaseGrant_Handler [],
          interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer.ty) #ql)
          (by simp [v3rpc.leaseRegs])
        obtain ⟨-, hs⟩ := grpc_regs_unique regs sregs _ _ _ _ _ hnd hg1 hg2
        have hql : ql' = ql := go.intoVal_inj ((interface_mkOk_inj _ _ _ _).1 hs).2
        subst hql
        ihave #Hauth := srvAuthAt_of_viewsM ρ.kv.au s E ρ ρ.rd $$ []
        · iframe #
        ihave #HaLL := srvAuthLeaseLb_of_server ρ.kv.au s E ρ.rd (Or.inr hM) $$ []
        · iframe #
        iapply (kaEnt_served ql' pl s C.A lcid lmid E ρ ρ.rd Γ.kv [il, im, iu] ims is regs sregs Hsreg hnd
          (by rw [hA]; rfl) HT HL Hms)
        iframe #
      · iapply Hlse
        ipureintro; exact ⟨hl, hka⟩
    | none =>
      rw [hl] at he
      unfold etcdWatchSvc at he
      split at he
      · rename_i hn
        subst hn
        have he' := Option.some.inj he
        subst he'
        iapply (watchEnt_served s pw E ρ.rd cfg C R mid Γ.kv [il, im, iu] ims is regs sregs hRs hRE hRw
          (hRm.trans hmid) hk Hwreg hnd Htbr HL Hms Hrb62)
        iframe #
      · cases he

/-- `servesOff_registeredOn` on `etcdstart.Serve`'s own listener. -/
theorem Serve_dist.servesOff_registered [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt netExt] [HasExt reflectExt]
    [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [go_etcd_io.etcd.client.v3.Assumptions]
    (h_kvNR : Serve_dist.kvNR.law (GF := GF) (hG := hG)) (Hms : v3rpc.ServerMethodSets)
    [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    (extra : Loc → v3rpc.GrpcCfg GF → Loc → IProp GF)
    (s : Loc) (a : GoString) (ρ : ReqNames) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (mid : w64) (Γ : DistView) (wl : Option KVWl) (γn : NetNames GF)
    (gs : Loc) (lis : GoInterface) (cid mid' : w64) (R : v3rpc.WSrv GF)
    (hauth : Γ.auth = false) (hau : ρ.kv.au = false)
    (hk : kvCongr ρ.rd.kv Γ.kv) (HL : srvLevels (GF := GF))
    (L : IProp GF) [Persistent L] (leaseEntries : ServesLeaseAt s E ρ Γ mid L)
    (kaReady : KaReadyAt s E Γ L) :
  (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      kvWlIs ρ.kv wl ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
      srvRunPool s E ρ.rd ∗ srvRevokeBuilt s E ∗ srvServeFacts s E cfg ∗ L ∗
      srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗
      etcdstart.memberReadSlots s ρ.rd ∗
      (∃ γd, srvProcOk γn s mid γd) ∗
      etcdstart.grpcUpMAt ρ.kv.au s E ρ ρ.rd wl gs lis a cid mid' R extra ={⊤}=∗
    ∃ (c : GrpcSrvCfg GF) (svcs : List GoString),
      grpcSrvNew gs c.ics c.sics svcs c.regs c.sregs ∗ netListenerOpen lis a ∗ ⌜grpcSrvNodup c⌝ ∗
      registrationAt extra s E ρ wl c ∗ grpcServes (etcdSvcW (GF := GF) Γ wl mid) c.ics c.sics c.regs c.sregs ∗
      -- (#102 item 9) `Range`, at any floor the member keeps
      □ ∀ fl : Nat → IProp GF, client.rangeFloorOk E fl -∗
        grpcServesEnt c.ics c.sics c.regs c.sregs go!"/etcdserverpb.KV/Range" (rangeEntF Γ.kv fl)) := by
  iintro H
  iunfold etcdstart.grpcUpMAt at H
  imod Serve_dist.servesOff_registeredOn h_kvNR Hms extra s ρ E cfg mid Γ wl γn gs (fun _ => netListenerOpen lis a) cid mid' R hauth hau hk HL
    L leaseEntries kaReady $$ H with ⟨%c, %svcs, Hnew, Hlis, -, Hrest⟩
  imodintro
  iexists c, svcs
  iframe Hnew Hlis Hrest

theorem Serve_dist.servesOff_with [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt netExt] [HasExt reflectExt]
    [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [go_etcd_io.etcd.client.v3.Assumptions]
    (h_kvNR : Serve_dist.kvNR.law (GF := GF) (hG := hG)) (Hms : v3rpc.ServerMethodSets)
    [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)] [π : NetProtoGS]
    (s : Loc) (a : GoString) (ρ : ReqNames) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (mid : w64) (Γ : DistView) (wl : Option KVWl) (γn : NetNames GF)
    (gs : Loc) (lis : GoInterface) (cid mid' : w64) (R : v3rpc.WSrv GF)
    (hauth : Γ.auth = false) (hau : ρ.kv.au = false)
    (hk : kvCongr ρ.rd.kv Γ.kv) (HL : srvLevels (GF := GF))
    (L : IProp GF) [Persistent L] (leaseEntries : ServesLeaseAt s E ρ Γ mid L)
    (kaReady : KaReadyAt s E Γ L) :
  (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      etcdAddrAtW (Gg := hG.goose_globalGS) a Γ wl mid ∗ kvWlIs ρ.kv wl ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
      srvRunPool s E ρ.rd ∗ srvRevokeBuilt s E ∗ srvServeFacts s E cfg ∗ L ∗
      srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗
      etcdstart.memberReadSlots s ρ.rd ∗
      (∃ γd, srvProcOk γn s mid γd) ∗
      etcdstart.grpcUpMAt ρ.kv.au s E ρ ρ.rd wl gs lis a cid mid' R ={⊤}=∗
    ∃ (c : GrpcSrvCfg GF) (svcs : List GoString),
      grpcSrvNew gs c.ics c.sics svcs c.regs c.sregs ∗ netListenerOpen lis a ∗ ⌜grpcSrvNodup c⌝ ∗
      grpcServes (etcdSvcW (GF := GF) Γ wl mid) c.ics c.sics c.regs c.sregs) := by
  iintro ⟨#Pv3, #Psrv, -, H⟩
  imod Serve_dist.servesOff_registered h_kvNR Hms (fun _ _ _ => iprop(True))
      s a ρ E cfg mid Γ wl γn gs lis cid mid' R hauth hau hk HL L leaseEntries kaReady $$ [H]
    with ⟨%c, %svcs, Hnew, Hlis, %Hnd, -, Hsv, -⟩
  · iframe #; iexact H
  imodintro
  iexists c, svcs
  iframe Hnew Hlis Hsv
  ipureintro; exact Hnd

/-- **`Serve_dist.servesOff.law`** (see the file header): the table's entries by kind, the KV entries from
`kvNR.law` (`kvEnts_served`), the Lease entries from the member's run contracts in its mode
(`leaseEnts_served`), the `Watch` entry from the watch chain (`watchEnt_served`) at the member id the peer
control and the server's configuration agree on. -/
theorem Serve_dist.servesOff_law_holds [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt netExt] [HasExt reflectExt]
    [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [go_etcd_io.etcd.client.v3.Assumptions] :
    Serve_dist.servesOff.law (GF := GF) (hG := hG) := by
  intro h_kvNR Hms _ _ π s a ρ E cfg mid Γ wl γn gs lis cid mid' R hauth hP hau hls hk HL Hfit
  apply Serve_dist.servesOff_with h_kvNR Hms s a ρ E cfg mid Γ wl γn gs lis cid mid' R hauth hau hk HL
    (etcdstart.srvLeaseRdN s E Γ.kv.lm) ?_ (kaReadyAt_srvLeaseRdN s E Γ)
  intro A sics regs sregs il im iu hA Hrb HT hnd
  have hlm : ρ.rd.kv.lm = Γ.kv.lm := hk.2.2.2.2.2.2.2.2.1
  have eq : etcdLeaseSvc (GF := GF) (Γ.ls mid) Γ.kv Γ.kv.lm =
      etcdLeaseSvc (mvcc.api.mvccLeases E.γ) Γ.kv Γ.kv.lm := by
    by_cases hn : Γ.kv.lm = .none
    · rw [hn]; exact etcdLeaseSvc_none_indep _ _ _
    rw [hls hn]
  rw [eq]
  exact leaseEnts_served s E ρ ρ.rd A sics regs sregs il im iu Γ.kv.lm rfl hlm Γ.kv hk hA hau Hrb HT hP HL hnd

/-- **`Serve_dist.servesOff.lawP`, over a TTL contract without `leasePeersOk`** (narrow R1, 2026-12-21): as
`servesOff_law_holds`, the Lease entries from `leaseEnts_servedP` over the hypothesis `wp_ttl :
leaseTimeToLive.specPeer`. -/
theorem Serve_dist.servesOff_law_holdsP [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt netExt] [HasExt reflectExt]
    [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [go_etcd_io.etcd.client.v3.Assumptions]
    (wp_ttl : EtcdServer.leaseTimeToLive.specPeer (GF := GF) (hG := hG)) :
    Serve_dist.servesOff.lawP (GF := GF) (hG := hG) := by
  intro h_kvNR Hms _ _ π s a ρ E cfg mid Γ wl γn gs lis cid mid' R hauth hau hls hk HL Hfit
  apply Serve_dist.servesOff_with h_kvNR Hms s a ρ E cfg mid Γ wl γn gs lis cid mid' R hauth hau hk HL
    (etcdstart.srvLeaseRdN s E Γ.kv.lm) ?_ (kaReadyAt_srvLeaseRdN s E Γ)
  intro A sics regs sregs il im iu hA Hrb HT hnd
  have hlm : ρ.rd.kv.lm = Γ.kv.lm := hk.2.2.2.2.2.2.2.2.1
  have eq : etcdLeaseSvc (GF := GF) (Γ.ls mid) Γ.kv Γ.kv.lm =
      etcdLeaseSvc (mvcc.api.mvccLeases E.γ) Γ.kv Γ.kv.lm := by
    by_cases hn : Γ.kv.lm = .none
    · rw [hn]; exact etcdLeaseSvc_none_indep _ _ _
    rw [hls hn]
  rw [eq]
  exact leaseEnts_servedP wp_ttl s E ρ ρ.rd A sics regs sregs il im iu Γ.kv.lm rfl hlm Γ.kv hk hA hau Hrb HT HL hnd

-- END LAW

end served

end etcd_dist
end EtcdGrove
end Perennial
