/-
The proof of `Spec/github_com/mit_pdos/etcd_grove/examples/k8s/compactor/Main.lean` (K4 of
`notes/k8s-compactor-plan.md`). Lean-first.

As `examples/k8s/etcd3`'s `Main` to the served member (the one-member premises in the shared start's
form, `bootPremise_of`; the ghost state `NewServer` takes, `alloc1_false` in compaction mode at
retention `0`; `StartCompactingServer`; `Serve`, the member refusal-free and its KV calls registered,
with the watch server's facts at the address as `compactwatch`'s `Main` serves them, `wk_served_nd`:
no revision writes a key twice, `noDupKeys_of_one`), with the example's invariant allocated at the
member's start state (no key; `cinv_alloc`). Then the writer's client and its readiness check, the
writer (`go writer(wcli)`), and the API servers, each with a client of its own (its KV handle,
`isKv_of_newClient`, and its watcher, `isNewClient_watcher`: the compactor's watch loop runs, Q1 (b)),
forked under a wait group (`sync.join`) that `Main` waits for; the client address claimed for the
cluster from the registry's authority (`epOf_alloc`, Q1 (c), C3), for the API servers sharing the
process's compactor.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.WatchSrv
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Main
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.ready
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.writer
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.apiserver
public import Spec.go_uber_org.zap.NewNop
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.StartCompactingServer
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NewClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Alloc
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Served
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.OneMember
public import Proof.go_etcd_io.etcd.client.v3.KvOfNew
public import Proof.go_etcd_io.etcd.client.v3.InvServerKV
public import Perennial.Proof.sync.Results
public import Spec.context.ErrAny
public import Proof.go_etcd_io.etcd.client.v3.KMClient
public import Proof.go_etcd_io.etcd.client.v3.InvClientNewResult
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.watch.Served
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.NoDup

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_compactor

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Assumptions]

set_option maxHeartbeats 1600000 in
theorem Main.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (wp_StartCompactingServer : etcdstart.StartCompactingServer.spec (GF := GF) (hG := hG))
    (wp_Serve : etcdstart.Serve.spec (GF := GF) (hG := hG))
    (wp_NewClient : etcdstart.NewClient.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_Watch : EtcdGrove.watcher.Watch.spec (GF := GF) (hG := hG))
    (wp_ready : ready.spec (GF := GF) (hG := hG))
    (wp_writer : writer.spec (GF := GF) (hG := hG))
    (wp_apiserver : apiserver.spec (GF := GF) (hG := hG))
    (hne : mvcc.api.names_nonempty.law) (hP : mvcc.api.persistent.law (GF := GF))
    (hR : mvcc.api.mvccState_reachable.law (GF := GF)) (hRS : mvcc.api.mvccReaders_split.law (GF := GF))
    -- (premises to axioms, 2026-11-24: until then the premise `bootMarshal`) `proto.Marshal`'s spec at a boot conf change
    (wp_MarshalBoot : proto.MarshalBootConfChange.spec (GF := GF) (hG := hG)) :
    Main.spec (GF := GF) (hG := hG) := by
  intro N id ctxs boot Hbf Htb HLv Hrb48 HrbN HwbN Hbuq Hrf Hdbo Hms hAs
  wp_start as ⟨Hstart, Htok, #Hprem, Hreg⟩
  -- (hub step 7) the client address's listen right, out of the member's start bundle (to `Serve`)
  icases etcdstart.memberStartRes_client _ _ _ rfl $$ Hstart with ⟨Haddr, Hstart⟩
  iunfold etcdstart.premises at Hprem
  icases Hprem with #Hboot
  -- (premises to axioms, 2026-11-24: until then the premise `bootMarshal`) `proto.Marshal`'s bytes at the
  -- bootstrap log's conf changes, from its trust-boundary spec and the log's bytes (`Hbf.wire`)
  ihave #Hpp : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #Hmarsh := bootMarshal_of_spec wp_MarshalBoot _ _ _ Hbf.wire $$ Hpp
  -- `Main`'s premises in the shared start's form
  ihave #Hb := etcdstart.bootPremise_of N [id] (LogEntry.toEntries boot 0) ctxs
      (etcdstart.dir1 peerAddr id) memberName memberName
      (etcdstart.urls1 memberName peerAddr clientAddr) id (etcdstart.cfgOk memberName memberName)
      (etcdstart.urls1 memberName peerAddr clientAddr) (fun _ h => h) (fun _ h => h) $$ Hboot
  -- `io.EOF` (the server's and the watch client's)
  ihave #Heof : v3rpc.eofVar (GF := GF) $$ []
  · iapply v3rpc.eofVar_of_init
    iPkgInit
  ihave #Heo : client.eofOk (GF := GF) $$ []
  · iapply (client.eofOk_of_init hAs)
    iPkgInit
  ihave #Hcci : context.isClosedchanInit (GF := GF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Pv3 : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_NewNop as %lg #Hlgz
  ihave %Hlg := zapLoggerOk_ne_null lg $$ Hlgz
  (try wp_auto)
  -- the ghost state `NewServer` takes, at retention `0`
  have hblen0 : boot.length = 1 := by rw [Hbf.boot.1]; rfl
  imod (etcdstart.alloc1_falseW hne id ctxs boot Hbf (etcdstart.dir1 peerAddr id)
      (dirOne_member id _) (by omega) (by omega) (cret := 0)) $$ Hmarsh
    with ⟨%γ, %ρ, %E₀, %Φs, %γn, #Hpin, %Hal, Hmb, #Hnet, #Hrnw, Hetcd⟩
  obtain ⟨hvs, hrule, hboot, hγn1, hγn2, hlog, hkr⟩ := Hal
  have hblen : (LogEntry.toEntries boot 0).length ≤ 2 ^ 60 := by
    simp [LogEntry.toEntries, hblen0]
  have Hdirok : netDirOk (etcdstart.dir1 peerAddr id) :=
    dirOne_ok id _ (by intro h; apply Hbf.idLow; rw [h]; decide) (by decide)
  -- (lease 7(b) Phase B (A)) the peer address reserved for the network's raft protocol (`peerAddrsOk γn`), not
  -- listened on: the start bundle is the fresh bundle at the network `γn`
  imod (etcdstart.memberStartRes_fresh1 _ peerAddr _ γn id (by rw [hγn2]; rfl)) $$ Hrnw Hstart with Hfresh
  wp_apply (wp_StartCompactingServer N memberName peerAddr clientAddr (W64 0) lg
      (LogEntry.toEntries boot 0) ctxs (etcdstart.dir1 peerAddr id) id γ ρ E₀ Φs γn .none Htb Hrb48 HrbN
      HwbN hvs hrule hboot hblen hγn1 hγn2 Hdirok
      (by simp [etcdstart.dir1, dirOne]) (rafthttp.bootCfg_dirOne id _) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hkr]; decide) Hbuq Hdbo)
      $$ [Htok Hmb Hfresh]
    as %srv %err Hr
  · iframe; iframe #
  icases Hr with (⟨%Herr, -⟩ | ⟨%Herr, Hup⟩)
  · cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    wp_auto
    iapply HΦ; itrivial
  subst Herr
  wp_auto
  icases etcdstart.memberUp_served _ _ _ _ _ _ _ $$ Hup with ⟨%E, %cfg, %γw, %HEc, #Hreq, #Hrd, #Hlb,
    #Hsf, Hgo, Hlg3, Hbemu, #Hwb, Hstk, -, -⟩
  obtain ⟨HEa, Hau, ⟨γa, HEm⟩, HElg, HEtr, HEw, HEmto⟩ := HEc
  have HEany : E.authMode ≠ .any := by rw [HEm]; exact nofun
  ihave #HpinM := kvWlIsM_none ρ.kv.au ρ.kv $$ Hpin
  -- the example's invariant, at the member's start state (no key)
  have hboot0 : kvModelSt ρ.rd.kv (bootEntries (LogEntry.toEntries boot 0)) = kvStateOf [[], []] := by
    rw [kvModelSt_boot _ (fun _ _ => True) _ (LogEntry.toEntries boot 0)
      (srvBootLogOk_of_BootLog _ _ _ Hbf.boot),
      etcdstart.kvModel_boot _ _ _ (srvBootLogOk_of_BootLog _ _ _ Hbf.boot), hlog]
  rw [hboot0] at *
  imod (cinv_alloc ρ.rd.kv ⊤) $$ Hetcd with ⟨%γc, #Hinv⟩
  -- `Serve(s, clientAddr)`, with the ghost step `wk_served_nd` (the KV specs and the watch server's
  -- facts at the address; watches across a compaction: no revision writes a key twice, from the
  -- invariant, `noDupKeys_of_one`), the member refusal-free (D29) first
  haveI := Hms
  ihave #HzlgC : zapLoggerOk cfg.Logger' $$ []
  · rw [HElg]; iexact Hlgz
  wp_apply (wp_Serve srv clientAddr E { ρ with wait := γw } ρ.rd none cfg
      (fun cid mid R => iprop(⌜R.E = E ∧ noRefusalAt clientAddr⌝ ∗ srvGoRes srv ∗
        client.kvRegsAt (⟨clientAddr, E, ρ.rd, cid, mid⟩ : client.SrvAt GF) ∗
        watchAddrFacts (EtcdGrove.client.srvWEnv R (etcdstart.srvWOf R.E ρ.rd false) ρ.rd clientAddr [] null null go!"k" null ρ.rd.kv))))
    $$ [Haddr Hlg3 Hbemu Hgo Hstk] as %serr Hs
  · iframe; iframe #
    isplitr
    · ipureintro; exact ⟨HEtr, HEw, Hms, Hbuq, HEany, Htb, HEmto⟩
    iintro %gs %lis %cid %mid %R Hg
    ihave Hg := etcdstart.grpcUpM_false _ _ _ _ _ _ _ _ _ _ $$ Hg
    iunfold etcdstart.grpcUp at Hg
    icases Hg with ⟨%C, %q, %p, %pw, %il, %im, %iu, %ims, %is, %svcs, %regs, %sregs, %HC,
      #Hgc, Hgsn, #Hq, #Hkvs, #Hws, #Hil, #Him, #Hiu, #Hims, #His, -, -, Hgo, Hleft, -, #Hics⟩
    obtain ⟨HCA, HCE, Hregs1, Hregs2, hRs, hRE, hRw, hRγ, Hnd, HCn⟩ := HC
    subst hRE
    -- (per-type stage B3) the gRPC run pools, from the serving stocks
    imod (etcdstart.kvServeStocks_pools srv R.E ρ.rd ⊤) $$ Hstk with ⟨#Hrp, #Hrb⟩
    ihave #Hinvs := client.srvKVInvs_of_readM ρ.kv.au srv R.E ρ.rd $$ Hrd
    ihave #Hkf : client.srvKVFacts (EtcdGrove.client.srvWEnv R (etcdstart.srvWOf R.E ρ.rd false) ρ.rd clientAddr [] null null go!"k" null ρ.rd.kv) $$ []
    · iapply client.srvKVFacts_of_off _ ρ.rd (kvSame_refl _) hlog (by omega) rfl rfl
      iexact Hinvs
    -- the store's fact for watches: no revision writes a key twice (each has one change)
    -- the watch path's server facts (R9) and the watch condition
    ihave HWok : v3rpc.srvWOk (etcdstart.srvWOf R.E ρ.rd false) R.wsl v3rpc.wsN $$ []
    · rw [hRw]
      iapply (etcdstart.srvWOk_of_up hP hR srv R.E ρ.rd cfg C (by omega))
      iframe #
    ihave #Hon := srvOnce_of_one
        (EtcdGrove.client.srvWEnv R (etcdstart.srvWOf R.E ρ.rd false) ρ.rd clientAddr [] null null go!"k" null ρ.rd.kv)
        ρ.rd.kv rfl $$ [Hkf]
    · iframe Hkf
      iapply oneChangeAu $$ Hinv
    ihave #Hkva := client.kvServerAt_of_is p srv C.A cid mid C.n $$ Hkvs
    rw [HCA]
    -- (phase 7's switch, SW1) the server bound to its listener by the members' certificate
    ihave ⟨Hgsn, %Hnr⟩ : iprop(grpcSrvAtLis gs lis clientAddr [il, im, iu] [ims, is] svcs regs sregs ∗
        ⌜noRefusalAt clientAddr⌝) $$ [Hgsn]
    · icases Hgsn with (⟨Hgsn, Hlis⟩ | Hb)
      · iapply (EtcdGrove.etcd_noRefusal clientAddr gs q p srv lis R.E
        { ρ with wait := γw } [il, im, iu] [ims, is] svcs regs sregs Hregs1 Hau)
        iframe Hgsn Hlis; iframe #
      · iexact Hb
    ihave Hgsn : iprop((grpcSrvNew gs [il, im, iu] [ims, is] svcs regs sregs ∗ netListenerAt lis clientAddr) ∨
        grpcSrvAtLis gs lis clientAddr [il, im, iu] [ims, is] svcs regs sregs) $$ [Hgsn]
    · iright; iexact Hgsn
    imod (etcd_watch.wk_served_nd hP (EtcdGrove.client.srvWEnv R (etcdstart.srvWOf R.E ρ.rd false) ρ.rd clientAddr [] null null go!"k" null ρ.rd.kv) clientAddr
        gs q p pw srv lis R.E { ρ with wait := γw } ρ.rd cid mid C.n il im iu ims is svcs regs sregs
        Hregs1 rfl rfl hRs rfl (by simp) rfl Hms.watch_impl Hregs2 rfl rfl rfl Hrf Hnd
        (by rw [sync.rwmutex.actualMaxReaders_unseal]; omega) HLv
        (EtcdGrove.client.sint_etcdMaxTxnOps HCn) Hau)
      $$ [Hgsn Hleft HWok] with ⟨Hserv, #HKV, #HWF⟩
    · iframe; iframe #
      isplitr; · ipureintro; exact HEany
      iintro !>
      imodintro
      iunfold idCred
      ipureintro; exact Hrb48
    imodintro
    iframe Hserv HKV HWF Hgo
    ipureintro; exact ⟨rfl, Hnr⟩
  icases Hs with (%Hserr | ⟨%Hserr, %cid, %mid, %R, ⟨%HRQ, Hgo, #Hreg1, #HWF⟩⟩)
  · cases serr with
    | nil => exact absurd rfl Hserr
    | ok ei => ?_
    wp_auto
    iapply HΦ; itrivial
  subst Hserr
  obtain ⟨HRE, Hnr⟩ := HRQ
  wp_auto
  -- the one member: its registrations, its start, refusal-free
  let x : client.SrvAt GF := ⟨clientAddr, E, ρ.rd, cid, mid⟩
  imod (client.srvStart_alloc (GF := GF) [x]) with #Hst
  ihave #Hregs : ([∗list] y ∈ [x], client.kvRegsAt y) $$ []
  · iapply BigSepL.bigSepL_cons.2; iframe Hreg1; iapply BigSepL.bigSepL_nil.2; itrivial
  have hrb : receiptBound GF ≤ 2 ^ 62 := by omega
  have hsame : ∀ y ∈ [x], kvSame y.γr.kv ρ.rd.kv := fun y hy => by
    simp only [List.mem_singleton] at hy; subst hy; exact kvSame_refl _
  have htb : threadBound GF ≤ 2 ^ 30 := by omega
  let V : client.WEnv GF := EtcdGrove.client.srvWEnv R (etcdstart.srvWOf R.E ρ.rd false) ρ.rd clientAddr [] null null go!"k" null ρ.rd.kv
  -- `wcli, err := NewClient(clientAddr, lg)`
  icases etcdstart.srvGoRes_level0 srv $$ Hgo with ⟨Hlt, -⟩
  wp_apply (wp_NewClient clientAddr lg V (by unfold plainEndpoint; decide) htb)
    $$ [$Hlt] as %wcl %werr ⟨Hlt, Hwc⟩
  · iframe #
  icases Hwc with (⟨%Hwerr, #Hwnc, -⟩ | %Hwfail)
  rotate_left
  · obtain ⟨Hwerr, -⟩ := Hwfail
    cases werr with
    | nil => exact absurd rfl Hwerr
    | ok ei => ?_
    wp_auto
    iapply HΦ; itrivial
  subst Hwerr
  wp_auto
  -- `ready(wcli)`
  wp_apply (wp_ready wcl [x] V) $$ [$Hlt] as %b ⟨Hlt, -⟩
  · iframe #
    iExactEq Hwnc; rfl
  cases b
  · (try wp_auto)
    iapply HΦ; itrivial
  (try wp_auto)
  -- the cluster's KV invariant (the read-side law, `apiserver`'s)
  ihave #Hinvs := client.srvKVInvs_of_readM ρ.kv.au srv E ρ.rd $$ Hrd
  iunfold srvKVInvs at Hinvs
  icases Hinvs with ⟨#Hkvi, -⟩
  -- a client of the member: refusal-free, its KV handle
  ihave #Hone1 : client.clientWriteOnce (GF := GF) wcl [clientAddr] $$ []
  · iunfold client.clientWriteOnce; ipureintro
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at ha
    subst ha; exact Hnr
  imod (client.isKv_of_newClient wcl [x] [clientAddr] V ρ.rd.kv rfl hsame hrb)
    $$ [Hwnc Hone1 Hregs] with ⟨%wapi, #Hwkvf, #Hwkv⟩
  · iframe #
  ihave #Hwko : k8s.clientKvOk (GF := GF) wcl ρ.rd.kv $$ []
  · iunfold k8s.clientKvOk; iexists wapi, false; iframe #
  -- `go writer(wcli)`
  wp_apply wp_fork_level0 $$ []
  · iintro Hlt
    (try wp_auto)
    wp_apply (wp_writer wcl ρ.rd.kv γc) $$ [$Hlt] as ⟨Hlt, -⟩
    · iframe #
    (try wp_auto)
    iframe Hlt; try itrivial
  (try wp_auto)
  -- the wait group, in the join idiom
  imod (sync.init_WaitGroup (sync.join.wgjN.@"wg") wg_ptr) $$ wg with ⟨%γwg, #Hwg, Hctr, Hwaiters⟩
  imod (sync.join.init _ γwg) $$ [Hctr Hwaiters] with Hadd
  · iframe #; iframe
  -- the client address, claimed for the cluster (the API servers sharing the process's compactor)
  imod (k8s.epOf_alloc (∅ : GMap GoString GName) clientAddr ρ.rd.kv (fun _ => iprop(True)) rfl)
    $$ Hreg with ⟨%γa, -, #Hep⟩
  ihave #Heps : [∗list] ep ∈ [clientAddr], k8s.epOf (GF := GF) ep ρ.rd.kv (fun _ => iprop(True))
    $$ []
  · iapply BigSepL.bigSepL_singleton.2; iexact Hep
  ihave IH : (∃ (n : w64) (k : w32), "i" ∷ i_ptr ↦ n ∗
      "Hadd" ∷ sync.join.ownAdder wg_ptr k iprop(True) ∗ "Hlt" ∷ levelTok 0 ∗
      "%Hk" ∷ ⌜sint.Z k ≤ sint.Z n ∧ 0 ≤ sint.Z n ∧ sint.Z n ≤ 5 ∧ 0 ≤ sint.Z k⌝ : IProp GF)
    $$ [i Hadd Hlt]
  · iexists _, (W32 0); iframe; ipureintro; decide
  wp_for IH
  wp_if_destruct
  · -- `cli, err := NewClient(clientAddr, lg)`
    wp_apply (wp_NewClient clientAddr lg V (by unfold plainEndpoint; decide) htb)
      $$ [$Hlt] as %cl %cerr ⟨Hlt, Hc⟩
    · iframe #
    icases Hc with (⟨%Hcerr, #Hnc, -⟩ | %Hcfail)
    rotate_left
    · obtain ⟨Hcerr, -⟩ := Hcfail
      cases cerr with
      | nil => exact absurd rfl Hcerr
      | ok ei => ?_
      (try wp_auto)
      wp_for_post
      (try wp_auto)
      wp_apply (sync.join.WaitGroup.wp_Wait iprop(True) k wg_ptr) $$ [Hadd] as -
      · iframe #; iframe
      (try wp_auto)
      iapply HΦ; itrivial
    subst Hcerr
    (try wp_auto)
    ihave #Hone2 : client.clientWriteOnce (GF := GF) cl [clientAddr] $$ []
    · iunfold client.clientWriteOnce; ipureintro
      intro a ha; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at ha
      subst ha; exact Hnr
    imod (client.isKv_of_newClient cl [x] [clientAddr] V ρ.rd.kv rfl hsame hrb)
      $$ [Hnc Hone2 Hregs] with ⟨%capi, #Hckvf, #Hckv⟩
    · iframe #
    ihave #Hcko : k8s.clientKvOk (GF := GF) cl ρ.rd.kv $$ []
    · iunfold k8s.clientKvOk; iexists capi, false; iframe #
    -- its watcher handle, with the watch server's facts (D19f)
    ihave ⟨%w, %conn, %wc, %lgw, %ics, #HWf, #Hcw⟩ := EtcdGrove.isNewClient_watcher wp_ErrAny hAs cl
      [clientAddr] V rfl rfl rfl rfl $$ [Pcli Ppb Pctx Hnc HWF]
    · iframe #
    ihave #Hcwo : k8s.clientWatchOk (GF := GF) cl ρ.rd.kv $$ []
    · iapply (k8s.clientWatchOk_of_client wp_Watch cl w
        { V with conn := conn, ics := ics, wc := wc, lg := lgw } ρ.rd.kv rfl)
      iframe #
    -- `wg.Add(1)`
    wp_apply (sync.join.WaitGroup.wp_Add iprop(True) wg_ptr iprop(True) k) $$ [Hadd]
      as ⟨Hadd, Hdone⟩
    · iframe #; iframe
      ipureintro; omega
    ihave Hadd := sync.join.ownAdder_wand iprop(True) _ _ _ $$ [] Hadd
    · iintro _; itrivial
    (try wp_auto)
    -- `go func() { apiserver(cli, shared); wg.Done() }()`
    wp_apply wp_fork_level0 $$ [Hdone cli shared]
    · iintro Hlt
      (try wp_auto)
      wp_apply (wp_apiserver cl [x] V ρ.rd.raft ρ.rd.kv γc _ hsame hkr) $$ [$Hlt] as ⟨Hlt, -⟩
      · iframe #
        rw [show List.map client.SrvAt.addr [x] = [clientAddr] from rfl]
        iframe #
      (try wp_auto)
      wp_apply sync.join.WaitGroup.wp_Done iprop(True) _ $$ [Hdone]
      · iframe #; iframe
      (try wp_auto)
      iframe Hlt; try itrivial
    (try wp_auto)
    wp_for_post
    iframe
    iexists _, (k + W32 1)
    iframe
    ipureintro
    exact loop_step n k Hk Hif
  · (try wp_auto)
    wp_apply (sync.join.WaitGroup.wp_Wait iprop(True) k wg_ptr) $$ [Hadd] as -
    · iframe #; iframe
    (try wp_auto)
    iapply HΦ; itrivial

end proof

end k8s_compactor
end EtcdGrove
end Perennial
