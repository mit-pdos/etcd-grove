/-
`Run(s, addr, lg)` (`examples/lib/authwork/authkv.go`; the auth3 Scope's Q6, 2026-11-14): **proved**, over
its callees' specs: `Main.wp_proof`'s steps after the member's start (2026-10-31), moved here with the
client address a parameter, so that authkv's `Main` and auth3's share them. Lean-first (no Rocq
counterpart).

The steps: `Serve` with auth on (`Serve.spec` at `E.authOn`, `grpcUpM_true`) with the ghost steps
`ak_served_kv` and `ak_served_watch` (`MainServe.lean`); `NewClient` (no user name, no token);
`SetUp` (its puts under the history invariant, `akHist_setupAu`); the user clients (`newUserClient`
for root, u and v, over the registration of `Authenticate`: `authTokReg_of`); the workloads under
the auth state fixed after the set-up (`akAuthFixed_alloc`), each `Work(c, who)` in a goroutine
under a wait group; root's last write (`client_Put_on`, `akHist_endAu`); root's watch of every key
from revision 1 (`akHist_readAu`), its `Collect` at `rootEvOk` and `CheckHistory`; u's watch of
`[a, b)` and the loop of `Permitted` checks; every error's return of `Failed`, a watch that ends
early `WatchEnded`. (`Main.lean`'s header, before the split, for the history.)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.WatchSrv
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.auth.Run
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.authwork.SetUp
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.auth.newUserClient
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.authwork.Work
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.authwork.Principals
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.authwork.CheckHistory
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.authwork.LastIn
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NewClient
public import Spec.context.ErrAny
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.authwork.WorkEnv
public import Perennial.Proof.sync.WaitGroupJoin
public import Perennial.Proof.sync.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.auth.MainServe
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.authwork.Hist
public import Proof.go_etcd_io.etcd.client.v3.ServeFromStart
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.authwork.ClientOn
public import Spec.context.WithTimeoutBackground
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Collect
public import Spec.go_etcd_io.etcd.client.v3.watcher__Watch
public import Spec.go_etcd_io.etcd.client.v3.WithPrefix
public import Spec.go_etcd_io.etcd.client.v3.WithRev
public import Spec.go_etcd_io.etcd.client.v3.WithRange
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.authwork.Permitted
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.authwork.RootWatch
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.authwork.WorkCalls
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Served

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_auth

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.auth.Assumptions]

set_option maxHeartbeats 1600000 in
set_option maxHeartbeats 1600000 in
theorem Run.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (wp_Serve : etcdstart.Serve.spec (GF := GF) (hG := hG))
    (wp_NewClient : etcdstart.NewClient.spec (GF := GF) (hG := hG))
    (wp_BcryptCost : auth.authStore.BcryptCost.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_SetUp : SetUp.spec (GF := GF) (hG := hG))
    (wp_newUserClient : newUserClient.spec (GF := GF) (hG := hG))
    (wp_Work : Work.spec (GF := GF) (hG := hG))
    (wp_Principals : Principals.spec (GF := GF) (hG := hG))
    (wp_CheckHistory : CheckHistory.spec (GF := GF) (hG := hG))
    (wp_LastIn : LastIn.spec (GF := GF) (hG := hG))
    (wp_WithTimeout : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_Collect : etcdstart.Collect.spec (GF := GF) (hG := hG))
    (wp_Watch : watcher.Watch.spec (GF := GF) (hG := hG))
    (wp_WithPrefix : WithPrefix.spec (GF := GF) (hG := hG))
    (wp_WithRev : WithRev.spec (GF := GF) (hG := hG))
    (wp_WithRange : WithRange.spec (GF := GF) (hG := hG))
    (wp_Permitted : Permitted.spec (GF := GF) (hG := hG))
    (hP : mvcc.api.persistent.law (GF := GF))
    (hR : mvcc.api.mvccState_reachable.law (GF := GF)) :
    Run.spec (GF := GF) (hG := hG) := by
  intro ES FS RS srv lg addr ρ E₀ γn id γa Hpe Htb HLv Hrb48 Hbuq Hrf Hms hAs hc0 hlog
  have Htb31 : threadBound GF ≤ 2 ^ 31 := by omega
  wp_start as ⟨#Hlgz, Haddr, Hup, #Hhist, Hview⟩
  ihave %Hlg := zapLoggerOk_ne_null lg $$ Hlgz
  ihave #Hcci : context.isClosedchanInit (GF := GF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Pv3 : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  -- `io.EOF` (the watch client's), from its package's fact
  ihave #Heo : client.eofOk (GF := GF) $$ []
  · iapply (client.eofOk_of_init hAs)
    iPkgInit
  (try wp_auto)
  icases etcdstart.memberUpOn_served _ _ _ _ _ _ _ $$ Hup with ⟨%E, %cfg, %γw, %HE, #Hreq, #Hrd0,
    #Hlb, #Hsf, Hgo, Hlg3, Hbemu, #Hwb, Hstk, -, #Htls, #HBF, -⟩
  obtain ⟨HEa, HEo, HElg, HEtr, HEw, HEmto⟩ := HE
  -- `Serve(s, clientAddr)`, with the ghost steps `ak_served_kv` (the KV methods with auth on, the
  -- Auth service's admin methods and `Authenticate` at the address) and `ak_served_watch` (the
  -- watch server's facts there, for the clients' watcher environment `akV R`)
  haveI := Hms
  -- (R9) the clients' watch environment: one server, at its model and watch facts with auth on
  let akV : v3rpc.WSrv GF → client.WEnv GF := fun R =>
    ⟨R, addr, [], null, null, go!"a", null, v3rpc.etcdModelOfServer R.E ρ.rd true,
      client.srvWL (etcdstart.srvWOf R.E ρ.rd true), fun _ => (addr, R), 1, ρ.rd.kv,
      etcdstart.srvWOf R.E ρ.rd true, fun _ => etcdstart.srvWOf R.E ρ.rd true, false, default⟩
  have hon : E.authOn = true := by unfold apply.AEnv.authOn; rw [HEo]; rfl
  -- (no-mode N3 m5a) `Serve`'s views at the deployment's auth setting, on (the read view's key)
  ihave %hau : ⌜ρ.rd.kv.au = true⌝ $$ []
  · ihave #Hrdt : isServerReadM true srv E ρ.rd $$ []
    · rw [← hon]; iexact Hrd0
    iapply isServerReadM_au true srv E ρ.rd $$ Hrdt
  have hau' : ({ ρ with wait := γw } : ReqNames).kv.au = E.authOn := by rw [hon]; exact hau
  -- (FIT (A) step 2) auth on: the workload is unrestricted
  ihave #HpinM : kvWlIsM ({ ρ with wait := γw } : ReqNames).kv.au ({ ρ with wait := γw } : ReqNames).kv none $$ []
  · iapply (kvWlIsM_on_none (GF := GF) (hau'.trans hon))
  ihave #HreqA : isServerReqM ({ ρ with wait := γw } : ReqNames).kv.au srv E { ρ with wait := γw } $$ []
  · rw [hau']; iexact Hreq
  ihave #HrdA : isServerReadM ({ ρ with wait := γw } : ReqNames).kv.au srv E ρ.rd $$ []
  · rw [hau']; iexact Hrd0
  ihave #HzlgC : zapLoggerOk cfg.Logger' $$ []
  · rw [HElg]; iexact Hlgz
  wp_apply (wp_Serve srv addr E { ρ with wait := γw } ρ.rd none cfg
      (fun cid mid R => iprop(⌜R.E = E ∧ R.s = srv⌝ ∗ srvGoRes srv ∗
        akKVOn addr srv E { ρ with wait := γw } cid mid ∗
        setupAuthServed addr srv E { ρ with wait := γw } ∗
        isGrpcRpcMd addr authnMethod (client.etcdAuthenticateSpecMd γa) ∗
        watchAddrFacts (akV R) ∗ auth.modeTag R.tag E.authMode)))
    $$ [Haddr Hlg3 Hbemu Hgo Hstk] as %serr Hs
  · iframe; iframe #
    isplitr
    · ipureintro; exact ⟨HEtr, HEw, Hms, Hbuq, by rw [HEo]; simp, Htb, HEmto⟩
    iintro %gs %lis %cid %mid %R Hg
    rw [hau', hon]
    ihave Hg := etcdstart.grpcUpM_true _ _ _ _ _ _ _ _ _ _ $$ Hg
    iunfold etcdstart.grpcUpOn at Hg
    icases Hg with ⟨%C, %q, %p, %pw, %pa, %il, %im, %iu, %ims, %is, %svcs, %regs, %sregs,
      %HC, #Hgc, Hgsn, #Hq, #Hkvs, #Hpa, #Hws, #Hil, #Him, #Hiu, #Hims, #His, -, -, Hgo,
      Hlis, Hleft, -⟩
    obtain ⟨HCA, HCE, Hregs1, HregsA, Hregs2, hRs, hRE, hRw, hRγ, Hnd, -⟩ := HC
    -- (per-type stage B3) the gRPC run pools, from the serving stocks
    imod (etcdstart.kvServeStocks_pools srv E ρ.rd ⊤) $$ Hstk with ⟨#Hrp, #Hrb⟩
    ihave #Hkva := client.kvServerAt_of_is p srv C.A cid mid C.n $$ Hkvs
    rw [HCA]
    -- (R9) the watch path's server facts, with auth on
    ihave %hkv := etcdstart.kv_wsIface_of_cfg srv E cfg C $$ [Hsf Hgc]
    · iframe #
    haveI := v3rpc.srvWOk_persistent hP (etcdstart.srvWOf R.E ρ.rd true) R.wsl v3rpc.wsN
    ihave #HWok : v3rpc.srvWOk (etcdstart.srvWOf R.E ρ.rd true) R.wsl v3rpc.wsN $$ []
    · rw [hRw, hRE]
      iapply (etcdstart.srvWOk_of_readOn hP hR srv E ρ.rd C.wsl hkv (by omega))
      rw [← hon]; iexact Hrd0
    -- (phase 7's switch, SW1) the `Watch` stream's run contract, which the start registers
    ihave #Hwr := v3rpc.etcd_watch_served_chain pw R (etcdstart.srvWOf R.E ρ.rd true) ims is ρ.rd rfl
      (by rw [sync.rwmutex.actualMaxReaders_unseal]; omega) HLv Hms.watch_impl $$ []
    · rw [hRs, hRE]
      iframe #
    imod (ak_served_kv addr gs q p pa srv lis E { ρ with wait := γw } cid mid C.n
        il im iu ims is svcs regs sregs [v3rpc.watchMethod pw R (etcdstart.srvWOf R.E ρ.rd true)]
        γa HEo Hregs1 HregsA
        (by intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact Hregs2) (by simp)
        wp_BcryptCost Hrf Hnd HLv)
      $$ [Hgsn Hlis Hleft] with ⟨Hserv, #Hss, #HKV, #HSA, #HAu, -⟩
    · iframe; iframe #
      iintro !>
      imodintro
      iunfold idCred
      ipureintro; exact Hrb48
    ihave #Honce := akHist_onceAu ρ.rd.kv $$ Hhist
    imod (ak_served_watch hP (akV R) addr pw srv E ρ.rd rfl hRE hRs
        (by simp) (kvSame_refl _) hlog (by omega) rfl rfl rfl rfl ρ.rd.kv rfl etcd_auth.changesOnce (fun _ h => h))
      $$ [] with ⟨#HWF, #Htag⟩
    · iframe; iframe #
    imodintro
    iframe HKV HSA HAu HWF Htag Hgo
    isplitl [Hserv]
    · iexists _; iexact Hserv
    ipureintro; exact ⟨hRE, hRs⟩
  icases Hs with (%Hserr | ⟨%Hserr, %cid, %mid, %R, ⟨%HRQ, Hgo, #HKV, #HSA, #HAu, #HWF, #Htag⟩⟩)
  · cases serr with
    | nil => exact absurd rfl Hserr
    | ok ei => ?_
    wp_auto
    iapply HΦ; ipureintro; right; left; rfl
  subst Hserr
  wp_auto
  icases etcdstart.srvGoRes_level0 srv $$ Hgo with ⟨Hlt, -⟩
  -- `NewClient(clientAddr, lg)`: the client with no user name
  -- (#102) nobody stores to grpc's `EnableTracing` any more: the package's fact
  ihave #Htracing : tracingOff (GF := GF) $$ []
  · iapply _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.etcd.auth.tracingOff_of_init
    iPkgInit
  wp_apply (wp_NewClient addr lg
      (akV R)
      Hpe.1 (by omega)) $$ [$Hlt] as %cl %cerr ⟨Hlt, Hcl⟩
  · iframe #
  icases Hcl with (⟨%Hcerr, #Hnc, #Hctk, -⟩ | %Hcfail)
  rotate_left
  · obtain ⟨Hcerr, -⟩ := Hcfail
    cases cerr with
    | nil => exact absurd rfl Hcerr
    | ok ei => ?_
    wp_auto
    iapply HΦ; ipureintro; right; left; rfl
  subst Hcerr
  wp_auto
  -- `SetUp(cli)`: the set-up's puts under the history invariant (`akHist_setupAu`)
  ihave #Hsau : iprop(□ ∀ k : GoString, ⌜k ∈ setupKeys⌝ -∗
      kvOpAu1 ρ.rd.kv (.put (client.putKeyOp k go!"setup")) (fun _ => iprop(True))) $$ []
  · iintro !> %k %hk
    ihave #H := akHist_setupAu ρ.rd.kv k hk $$ Hhist
    iexact H
  ihave #Hput : isGrpcRpcMd addr go!"/etcdserverpb.KV/Put"
      (client.etcdPutSpecOn (srvTLSId srv) E { ρ with wait := γw } cid mid) $$ []
  · iunfold akKVOn at HKV
    icases HKV with ⟨#H, -, -, -⟩
    iexact H
  wp_apply (wp_SetUp cl addr
      (akV R) srv E
      { ρ with wait := γw } cid mid γa HEo
      (by show uint.Z ρ.rd.kv.c0 ≤ uint.Z ρ.rd.raft.ai0; rw [hc0]; word) hAs)
    $$ [$Hlt Hview] as %ok ⟨Hlt, Hok⟩
  · iframe; iframe #
  cases ok
  · wp_auto
    iapply HΦ; ipureintro; right; left; rfl
  -- `newUserClient` for root, u and v: clients that authenticate as their user at the member's
  -- `Authenticate` (`authTokReg_of`), sending the tokens issued to it
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hall : client.ctxErrClientAll (GF := GF) $$ []
  · ihave #Hw := client.ctxErrClientAllW_of wp_ErrAny hAs $$ Pctx
    iunfold client.ctxErrClientAllW at Hw
    iunfold client.ctxErrClientAll
    iexact Hw
  wp_auto
  wp_apply (wp_newUserClient addr go!"root" go!"root-pw" lg (akV R) (fun t => auth.tokIssued γa t go!"root") Hpe
      (by omega) (by unfold strsSizeOk; decide)) $$ [$Hlt] as %rcl %rerr ⟨Hlt, Hrc⟩
  · iframe #
    iapply (client.authTokReg_of _ _ _ γa)
    iexact HAu
  icases Hrc with (⟨%Hrerr, #Hrnc, #Hrtk⟩ | %Hrfail)
  rotate_left
  · obtain ⟨Hrerr, -⟩ := Hrfail
    cases rerr with
    | nil => exact absurd rfl Hrerr
    | ok ei => ?_
    wp_auto
    iapply HΦ; ipureintro; right; left; rfl
  subst Hrerr
  wp_auto
  wp_apply (wp_newUserClient addr go!"u" go!"u-pw" lg (akV R) (fun t => auth.tokIssued γa t go!"u") Hpe
      (by omega) (by unfold strsSizeOk; decide)) $$ [$Hlt] as %ucl %uerr ⟨Hlt, Huc⟩
  · iframe #
    iapply (client.authTokReg_of _ _ _ γa)
    iexact HAu
  icases Huc with (⟨%Huerr, #Hunc, #Hutk⟩ | %Hufail)
  rotate_left
  · obtain ⟨Huerr, -⟩ := Hufail
    cases uerr with
    | nil => exact absurd rfl Huerr
    | ok ei => ?_
    wp_auto
    iapply HΦ; ipureintro; right; left; rfl
  subst Huerr
  wp_auto
  wp_apply (wp_newUserClient addr go!"v" go!"v-pw" lg (akV R) (fun t => auth.tokIssued γa t go!"v") Hpe
      (by omega) (by unfold strsSizeOk; decide)) $$ [$Hlt] as %vcl %verr ⟨Hlt, Hvc⟩
  · iframe #
    iapply (client.authTokReg_of _ _ _ γa)
    iexact HAu
  icases Hvc with (⟨%Hverr, #Hvnc, #Hvtk⟩ | %Hvfail)
  rotate_left
  · obtain ⟨Hverr, -⟩ := Hvfail
    cases verr with
    | nil => exact absurd rfl Hverr
    | ok ei => ?_
    wp_auto
    iapply HΦ; ipureintro; right; left; rfl
  subst Hverr
  wp_auto
  -- the auth state fixed after the set-up (S6, `akAuthFixed_alloc`), from `SetUp`'s post
  rw [ite_eq_left rfl]
  icases Hok with ⟨%γz, %hs, %Lset, %kpub, %rset, #Hfz, #Hllb, %Hadm, #Hpub, #Hsst, -⟩
  -- (N6) `memberUpOn_served`'s read view is at the mode `E.authOn`, which is `true`
  have hfix := akAuthFixed_alloc srv E γa { ρ with wait := γw } γz hs Lset kpub rset HEo
  rw [← hon] at hfix
  ihave #Hfix := hfix $$ [Hrd0 Hfz Hllb Hpub Hsst]
  · iframe #; ipureintro; exact Hadm
  -- the workloads: `for _, who := range Principals() { ...; wg.Add(1); go func() { Work(c, who);
  -- wg.Done() }() }`, then `wg.Wait()`
  wp_apply wp_Principals as %psl Hpsl
  imod ownSlice_persist _ _ _ $$ Hpsl with #Hpsl
  (try wp_auto)
  ihave %Hpl := ownSlice_len $$ Hpsl
  ipersist cli
  ipersist ucli
  ipersist vcli
  imod sync.init_WaitGroup (sync.join.wgjN.@"wg") wg_ptr $$ wg with ⟨%γwg, Hwg⟩
  imod sync.join.init wg_ptr γwg $$ Hwg with Hwg
  ihave IH : (∃ (k : w64) (na : w32),
      "i" ∷ i_ptr ↦ k ∗ "Hwg" ∷ sync.join.ownAdder wg_ptr na iprop(True) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ 4 ∧ sint.Z na = sint.Z k⌝ : IProp GF)
    $$ [i Hwg]
  · iexists W64 0, W32 0
    iframe
    ipureintro
    exact ⟨by decide, by decide, by decide⟩
  -- `Work`'s facts shared by every principal
  obtain ⟨hRE', hRs'⟩ := HRQ
  ihave #Htag' : auth.modeTag R.tag (.on γa) $$ []
  · rw [← HEo]; iexact Htag
  have hplen : sint.Z psl.len = 4 := by
    have h := Hpl.1; simp only [principals, List.length] at h; word
  wp_for IH
  wp_if_destruct
  · -- the principal `who := principals[k]`
    have Hlt : sint.nat k < principals.length := by simp only [principals, List.length]; word
    obtain ⟨who, Hl⟩ : ∃ w, principals[sint.nat k]? = some w :=
      ⟨_, List.getElem?_eq_getElem Hlt⟩
    have hwho : who ∈ principals := List.mem_of_getElem? Hl
    have Hbnd : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z psl.len := ⟨Hk.1, by word⟩
    rw [ite_eq_left Hbnd]
    icases ownSlice_elem_acc (sint.Z k) who psl DFrac.discard principals Hk.1 Hl $$ Hpsl
      with ⟨#Hle, -⟩
    (try wp_auto)
    -- `c` is `ucli` for u, `vcli` for v, `cli` (no user name) for anon and bad
    wp_if_destruct
    rotate_left
    wp_if_destruct
    all_goals
      (try wp_auto)
      wp_apply (sync.join.WaitGroup.wp_Add_of sync.WaitGroup.wp_Add iprop(True) wg_ptr iprop(True)
          na) $$ [Hwg] as ⟨Hwg, Hdone⟩
      · iframe; ipureintro; word
      wp_apply wp_fork_level0 $$ [Hdone who c]
      · iintro Hlt
        (try wp_auto)
        wp_apply (wp_Work _ _ addr (akV R) srv E { ρ with wait := γw } cid mid γa Lset kpub hwho HEo
            ⟨rfl, rfl, rfl, rfl, hRs', hRE', rfl⟩ hAs) $$ [$Hlt] as ⟨Hlt, -⟩
        · iframe #
          first
          | (rw [akTokP, ite_eq_left (Or.inl rfl)]; iexact Hutk)
          | (rw [akTokP, ite_eq_left (Or.inr rfl)]; iexact Hvtk)
          | (rw [akTokP, ite_eq_right (fun h => h.elim ‹_› ‹_›)]; iexact Hctk)
        (try wp_auto)
        wp_apply (sync.join.WaitGroup.wp_Done_of sync.WaitGroup.wp_Done iprop(True) wg_ptr)
          $$ [Hdone]
        · iframe
        iframe Hlt; try itrivial
      wp_for_post
      iframe
      iexists (k + W64 1), (na + W32 1)
      iframe
      isplitl [Hwg]
      · iapply sync.join.ownAdder_wand $$ [] Hwg
        iintro -; itrivial
      ipureintro
      refine ⟨by word, by word, by word⟩
  -- the workloads are done: `wg.Wait()`
  wp_apply (sync.join.WaitGroup.wp_Wait_of sync.WaitGroup.wp_Wait _ na wg_ptr) $$ [$Hwg] as -
  (try wp_auto)
  -- root's last write, `root.Put(ctx, "z/end", "end")` in a timeout context: admitted by the
  -- history from any state (`akHist_endAu`)
  ihave #Hend := akHist_endAu ρ.rd.kv go!"end" $$ Hhist
  imod v3rpc.kvLogLb_nil (GF := GF) E.γs with #HF0
  ihave #Hnil := optsAt_nil (GF := GF)
  ihave #Hrtk0 := Hrtk
  iunfold clientTokAt at Hrtk0
  icases Hrtk0 with ⟨%rapi, %rconn, #Hrkvf, #Hrobj, -, -, -⟩
  wp_apply context.wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg wp_WithTimeout wp_ErrAny hAs _)
    as %ectx %ecd %ecancel ⟨#Hecancel, #Hectx, #Hece, -, #HeO⟩
  iunfold metadata.outgoingCtxOkC at HeO
  icases HeO with ⟨%eom, #Heom⟩
  (try wp_auto)
  wp_apply (client_Put_on rapi rconn addr srv E { ρ with wait := γw } cid mid
      ectx eom ecd endKey go!"end" slice.nil (fun _ => iprop(True)) []
      (opSizeOk_opPutModel (K := 2 ^ 28) (E := 0) (V := 2 ^ 28) (optsKeep_nil _ _ _) (by decide)
        (by decide) (by decide))) $$ [$Hlt] as %eresp %eerr ⟨Hlt, Hend'⟩
  · iframe #
  (try wp_auto)
  wp_apply Hecancel
  icases Hend' with (⟨%Heerr, %em, Hemsg, Herep, -⟩ | ⟨%Heerr, -⟩)
  rotate_left
  · cases eerr with
    | nil => exact absurd rfl Heerr
    | ok ei => ?_
    wp_auto
    iapply HΦ; ipureintro; right; left; rfl
  subst Heerr
  (try wp_auto)
  -- root's watch of every key from revision 1 (`hctx, hcancel := context.WithCancel(...)`;
  -- `root.Watcher.Watch(hctx, "", WithPrefix(), WithRev(1))`), with the history's read update
  -- (`akHist_readAu`), no auth bound (`n = 0`): its responses are reads of states the invariant
  -- holds at
  wp_apply context.wp_Background
  wp_apply context.wp_WithCancel_Background iprop(True) $$ [$Pctx $Hcci]
    as %hctx %γhctx %hcancel ⟨#Hhcancel, #Hhctx, -, #hctxFrom⟩
  ihave #hctxO := metadata.outgoingCtxOkC_bgFrom hctx $$ hctxFrom
  ihave #hctxM := metadata.outMD_bgFrom hctx $$ hctxFrom
  (try wp_auto)
  wp_apply wp_WithPrefix as %f1 #Hf1
  wp_apply wp_WithRev (W64 1) as %f2 #Hf2
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %hosl ⟨Hhosl, -⟩
  ipersist Hhosl
  ihave #Hhopts := optsAt_two (GF := GF) _
      ([f1, zero_val GoFunc].set (sint.nat (W64 (0 + 1))) f2) f1 f2 withPrefixM (withRevM (W64 1))
      rfl $$ [Hhosl Hf1 Hf2]
  · iframe #
  ihave #Pcl : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave ⟨%rw, %rwconn, %rwwc, %rwlg, %rwics, #Hrwf, #Hrcw, -⟩ :=
    client.watcher_of_clientTokAt wp_ErrAny hAs rcl _ (akV R)
      (fun t => auth.tokIssued γa t go!"root") rfl rfl rfl rfl $$ [Pcl Pctx Ppb Hrnc HWF Hrtk]
  · iframe #
  (try wp_auto)
  ihave #Hrau := akHist_readAu ρ.rd.kv $$ Hhist
  iunfold kvReadAu at Hrau
  iunfold kvAu at Hrau
  have wp_WatchF := wp_Watch false
  simp only [Bool.false_eq_true, ↓reduceIte] at wp_WatchF
  wp_apply (wp_WatchF rw { akV R with conn := rwconn, ics := rwics, wc := rwwc, lg := rwlg } ρ.rd.kv
      hctx ({ Values := ∅, Deadline := none, Done_gn := γhctx, PDone := iprop(True) } :
        context.ContextDesc (IProp GF)) none
      _ _ [withPrefixM, withRevM (W64 1)] (W64 1) (fun σ => iprop(⌜stateHistOk σ⌝)) 0) $$ []
    as %hch %γh ⟨#Hhsp, Hhcons, Hhcur⟩
  · iframe #
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply EtcdGrove.context.watchCtx_of_isContext; isplitl [] <;> iassumption
    isplitr
    · ipureintro; exact ⟨watch_all_ok.1, watch_all_ok.2, by decide⟩
    iintro !> %h
    exact absurd h.2 (Nat.lt_irrefl 0)
  ihave #Hhch := etcdstart.isRespChan_of_state hch _ γh _ (fun σ => iprop(⌜stateHistOk σ⌝)) _ $$ Hhsp
  (try wp_auto)
  -- `evs, ok := etcdstart.Collect(hch, end.Header.Revision)`: every event admitted (`root_resp`)
  iunfold putRespMsg at Hemsg
  icases Hemsg with ⟨%Hnn, %eh, %epk, #Hehd, #Hehf, -⟩
  iunfold hdrFull at Hehf
  icases Hehf with ⟨%Hhn, -, -, #Herevf, -, -⟩
  (try wp_auto)
  have h10 : (W64 1 - W64 1 : w64) = W64 0 := by decide
  ihave Hhcons : etcdWatchConsumer γh 0 (W64 0) $$ [Hhcons Hhcur]
  · unfold etcdWatchConsumer
    iexists []
    rw [← h10]
    iframe Hhcons Hhcur
    ipureintro; rfl
  wp_apply (wp_Collect (etcdstart.stateOk _ (fun σ => iprop(⌜stateHistOk σ⌝))) (fun _ _ => True)
      (fun _ e => iprop(⌜rootEvOk e⌝)) iprop(True) hch γh _ (W64 0) trivial (fun _ _ _ _ => inferInstance)
      (fun c c' v r => etcdstart.stateOk_closeErr _ _ c c' v r)
      (fun n c c' v r hne hI => root_resp _ n c c' v r hne hI))
    $$ [Hhcons] as %esl %eok Hcol
  · iframe; iframe #
    iintro !>; itrivial
  (try wp_auto)
  wp_apply Hhcancel $$ [] as -
  · itrivial
  (try wp_auto)
  cases eok
  · -- the watch ended before root's last write
    (try wp_auto)
    iapply HΦ; ipureintro; right; right; rfl
  ihave ⟨%evs, Hes, -, #Hevs⟩ := Hcol $$ %rfl
  ihave %Hhist' := histOk_of_collected evs $$ Hevs
  (try wp_auto)
  -- `CheckHistory(evs, "z/end")`
  wp_apply (wp_CheckHistory esl evs (DFrac.own 1) endKey Hhist') $$ [Hes] as Hes
  · iframe; try iframe #
  (try wp_auto)
  -- u's watch of `[lo, hi)` from revision 1 (`uctx, ucancel := context.WithCancel(...)`;
  -- `ucli.Watcher.Watch(uctx, lo, WithRange(hi), WithRev(1))`): its events are of `[a, b)`, the
  -- range u may read (`u_resp`)
  wp_apply context.wp_Background
  wp_apply context.wp_WithCancel_Background iprop(True) $$ [$Pctx $Hcci]
    as %uctx %γuctx %ucancel ⟨#Hucancel, #Huctx, -, #uctxFrom⟩
  ihave #uctxO := metadata.outgoingCtxOkC_bgFrom uctx $$ uctxFrom
  ihave #uctxM := metadata.outMD_bgFrom uctx $$ uctxFrom
  (try wp_auto)
  wp_apply wp_WithRange hi as %g1 #Hg1
  wp_apply wp_WithRev (W64 1) as %g2 #Hg2
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %uosl ⟨Huosl, -⟩
  ipersist Huosl
  ihave #Huopts := optsAt_two (GF := GF) _
      ([g1, zero_val GoFunc].set (sint.nat (W64 (0 + 1))) g2) g1 g2 (withRangeM hi) (withRevM (W64 1))
      rfl $$ [Huosl Hg1 Hg2]
  · iframe #
  ihave ⟨%uw, %uwconn, %uwwc, %uwlg, %uwics, #Huwf, #Hucw, -⟩ :=
    client.watcher_of_clientTokAt wp_ErrAny hAs ucl _ (akV R)
      (fun t => auth.tokIssued γa t go!"u") rfl rfl rfl rfl $$ [Pcl Pctx Ppb Hunc HWF Hutk]
  · iframe #
  (try wp_auto)
  have wp_WatchF := wp_Watch false
  simp only [Bool.false_eq_true, ↓reduceIte] at wp_WatchF
  wp_apply (wp_WatchF uw { akV R with conn := uwconn, ics := uwics, wc := uwwc, lg := uwlg }
      ρ.rd.kv uctx ({ Values := ∅, Deadline := none, Done_gn := γuctx, PDone := iprop(True) } :
        context.ContextDesc (IProp GF)) none
      _ _ [withRangeM hi, withRevM (W64 1)] (W64 1) (fun σ => iprop(⌜stateHistOk σ⌝)) 0) $$ []
    as %uch %γu ⟨#Husp, Hucons, Hucur⟩
  · iframe #
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply EtcdGrove.context.watchCtx_of_isContext; isplitl [] <;> iassumption
    isplitr
    · ipureintro; exact ⟨watch_ab_ok.1.1, watch_ab_ok.1.2, by decide⟩
    iintro !> %h
    exact absurd h.2 (Nat.lt_irrefl 0)
  rw [OpFull.watchNorm_of_ne (opWatchModel lo [withRangeM hi, withRevM (W64 1)])
    (by rw [watch_ab_ok.2.1]; decide)]
  ihave #Huch := etcdstart.isRespChan_of_state uch _ γu _ (fun σ => iprop(⌜stateHistOk σ⌝)) _ $$ Husp
  (try wp_auto)
  -- `uevs, ok := etcdstart.Collect(uch, LastIn(evs))`
  wp_apply (wp_LastIn esl evs (DFrac.own 1)) $$ [Hes] as Hes
  · iframe; try iframe #
  ihave Hucons : etcdWatchConsumer γu 0 (W64 0) $$ [Hucons Hucur]
  · unfold etcdWatchConsumer
    iexists []
    rw [← h10]
    iframe Hucons Hucur
    ipureintro; rfl
  wp_apply (wp_Collect (etcdstart.stateOk _ (fun σ => iprop(⌜stateHistOk σ⌝))) (fun _ _ => True)
      (fun _ e => iprop(⌜permittedK go!"u" e.Key'⌝)) iprop(True) uch γu _ (W64 0) trivial
      (fun _ _ _ _ => inferInstance)
      (fun c c' v r => etcdstart.stateOk_closeErr _ _ c c' v r)
      (fun n c c' v r hne hI => u_resp _ ⟨watch_ab_ok.2.1, watch_ab_ok.2.2⟩ _ n c c' v r hne hI))
    $$ [Hucons] as %usl %uok Hucol
  · iframe; iframe #
    iintro !>; itrivial
  (try wp_auto)
  wp_apply Hucancel $$ [] as -
  · itrivial
  (try wp_auto)
  cases uok
  · -- the watch ended before the history's last event in `[lo, hi)`
    (try wp_auto)
    iapply HΦ; ipureintro; right; right; rfl
  ihave ⟨%uevs, Hues, -, #Huevs⟩ := Hucol $$ %rfl
  (try wp_auto)
  -- `for _, e := range uevs { if !Permitted("u", e.Key) { panic(...) } }; return Ok`: every
  -- event's key is u's (`Huevs`)
  ihave %Huel := ownSlice_len $$ Hues
  ihave HU : (∃ (j : w64) (e0 : etcdstart.wev),
      "i" ∷ i_ptr ↦ j ∗ "e" ∷ e_ptr ↦ e0 ∗ "Hues" ∷ usl ↦* uevs ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z usl.len⌝ : IProp GF) $$ [i e Hues]
  · iexists W64 0, _
    iframe
    ipureintro; constructor <;> word
  wp_for HU
  wp_if_destruct
  · have Hlt : sint.Z j < sint.Z usl.len :=
      Classical.byContradiction fun h => by simp [h] at Hif
    have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z usl.len := ⟨Hj.1, Hlt⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem uevs (sint.nat j) as x
    wp_apply wp_load_slice_index usl (sint.Z j) uevs (DFrac.own 1) x Hj.1 $$ [Hues] as Hues
    · iframe; ipureintro; exact Hx_lookup
    ihave %Hux := Huevs $$ %(sint.nat j) %x %Hx_lookup
    (try wp_auto)
    wp_apply wp_Permitted
    rw [decide_eq_true Hux]
    (try wp_auto)
    wp_for_post
    iframe
    iexists j + W64 1, x
    iframe
    ipureintro; constructor <;> word
  · (try wp_auto)
    iapply HΦ; ipureintro; left; rfl

end proof

end etcd_auth
end EtcdGrove
end Perennial
