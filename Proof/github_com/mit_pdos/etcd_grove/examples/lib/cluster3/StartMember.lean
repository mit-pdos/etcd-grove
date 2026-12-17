/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/lib/cluster3/StartMember.lean` (the partition
plan's S3a, 2026-10-20; over the examples' shared start since 2026-10-22, D33; package `partition`'s
`startMember` until 2026-11-05, at linkv3p's configuration). Lean-first (no Rocq counterpart). The
member's start is the shared `etcdstart.NewMember` (the configuration, `NewServer`, its raft
handler served on a listener at the peer address) at the cluster's token and snapshot settings, in
the cluster's compaction mode; then `net.Listen` at the client address, `s.Start()`
(`etcdstart.wp_Start_built`); then the serving steps of linkv3's `Main`, for this member, with the
keepalive policy: `v3rpc.Server(s, nil, nil, opt)` (its configuration from the started server's,
`grpcCfgOk_of_started`, with the watchable store's built part `srvWatchBuilt`), the ghost step
`etcd_kv_started` (etcd's `Put`, `Range`, `DeleteRange` and `Txn` registered at the client address)
with the members' axiom `etcd_noRefusal` before it (D29: the address refusal-free), (W2 of
`notes/watch-cut-plan.md`) the `Watch` stream served there
(`etcd_watch_served_chain`, watchkv's), the runs borrowing from the server's run pools, built from
`memberUp`'s stocks (`etcdstart.kvServeStocks_pools`; per-type stage B3), `go holdToken()`
(`wp_fork_tok_self`: the goroutine never returns; its token, the gRPC slot's until stage B3, is
unused), `go gs.Serve(l)`. Every step's error returns it, with
the thread token.

(lease-mono3's pass 2(a), 2026-11-06, `notes/lease-mono3-plan.md`) In a mode that grants leases
the ghost step is `etcdstart.kv_lease_served_watch` instead (the lease reads, the mode's grant and
listing, the `Watch` stream and the address refusal-free, over `v3rpc.Server`'s and `Listen`'s
results packed as `etcdstart.grpcUp`, as `etcdstart.Serve` packs them).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.WatchSrv
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.cluster3.StartMember
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NewMember
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Start
public import Spec.net.Listen
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Server
public import Spec.google_golang_org.grpc.Server__Serve
public import Spec.google_golang_org.grpc.KeepaliveEnforcementPolicy
public import Proof.go_etcd_io.etcd.client.v3.ServeFromStart
public import Proof.go_etcd_io.etcd.client.v3.ClientPutGet
public import Proof.go_etcd_io.etcd.client.v3.InvServerKV
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.NoRefusal
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.cluster3.holdToken
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.ServedLeaseLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace cluster3

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open etcdstart (httpURL memberBoot memberUp)

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.cluster3.Assumptions]

/-- `servedRegs` in a mode that grants leases, from `kv_lease_served_watch`'s registrations (at the
request names with the wait registry's `w`, which the mode's registrations do not read). -/
private theorem servedRegs_of_lease (m : lease.Mode) (hm : m ≠ .none) (c : GoString) (s : Loc)
    (E : apply.AEnv GF) (ρ : ReqNames) (w : GName) (cid mid : w64) :
    EtcdGrove.client.etcdLeaseReadAt c ∗
        etcdstart.etcdLeaseServedAtW none m c s E { ρ with wait := w } ρ.rd cid mid ⊢
      servedRegs m c s E ρ cid mid := by
  cases m with
  | none => exact absurd rfl hm
  | mono => exact .rfl
  | revocable => exact .rfl

set_option maxHeartbeats 1000000 in
theorem StartMember.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (wp_NewMember : etcdstart.NewMember.spec (GF := GF) (hG := hG))
    (wp_Start : EtcdServer.Start.spec (GF := GF) (hG := hG))
    (wp_Listen : net.Listen.spec (GF := GF) (hG := hG))
    (wp_KEP : grpc.KeepaliveEnforcementPolicy.spec (GF := GF) (hG := hG))
    (wp_Server : v3rpc.Server.spec (GF := GF) (hG := hG))
    (wp_GServe : grpc.Server.Serve.spec (GF := GF) (hG := hG))
    (wp_holdToken : holdToken.spec (GF := GF) (hG := hG))
    (hP : mvcc.api.persistent.law (GF := GF)) (hR : mvcc.api.mvccState_reachable.law (GF := GF))
    (h_grpcCfgOk_of_startedM : EtcdGrove.client.grpcCfgOk_of_startedM.law (GF := GF) (hG := hG))
    (h_raftKV_serverM : v3rpc.raftKV_serverM.law (GF := GF) (hG := hG)) :
    StartMember.spec (GF := GF) (hG := hG) := by
  intro cfg N name peerAddr client peer cluster lg sl₁ sl₂ sl₃ ps bootLog ctxs dir id γ ρ E₀
    Φs γn lm Hcfg
    Htb HLv Hrb48 HrbN HwbN hvs hrule hboot hblen Hγn1 Hγn2 Hdirok Hdir Hdirps HnL Hiu Hpf Hcf Hbuq Hrf Hdbo Hmux Hms
    HlP
  -- `Serve`'s thread bound, from the member's
  haveI : ThreadBoundLe GF (2 ^ 30) := ⟨Nat.le_trans Htb (by decide)⟩
  wp_start as ⟨#Hzlg, Htok, #Hpeer, #Hcl, #Hs1, #Hs2, #Hs3, #Hboot, #Hcci, Hmb, #Hpin, #Hnet, Hfresh⟩
  ihave %Hlg := zapLoggerOk_ne_null lg $$ Hzlg
  -- (lease-mono3) the KV names' lease mode, out of the boot bundle (`kv_lease_served_watch`'s)
  iunfold memberBoot at Hmb
  icases Hmb with ⟨%Hp, Hmb⟩
  have hm : ρ.rd.kv.lm = lm := lease.runCfg_lm Hp.2.2.2.2.2.2.2.1
  ihave Hmb : memberBoot γ ctxs ρ E₀ Φs id lm $$ [Hmb]
  · iunfold memberBoot; iframe; ipureintro; exact Hp
  -- the client address's listen right, out of the fresh bundle (to the client listener); the rest
  -- to `NewMember`
  icases etcdstart.memberFreshRes_client _ _ _ _ rfl $$ Hfresh with ⟨Hcaddr, Hfresh⟩
  ihave #Hsls : [∗map] k ↦ sl ∈ GMap.insert cfg.Name3' sl₃ (GMap.insert cfg.Name2' sl₂
      (GMap.insert cfg.Name1' sl₁ ∅)), sl ↦*□ initURLs3 cfg k $$ []
  · iapply (BigSepM.bigSepM_insert (by
      rw [gmap_get?_eq, GMap.lookup_insert_ne _ _ Hcfg.n23,
        GMap.lookup_insert_ne _ _ Hcfg.n13]; rfl)).2
    isplitr; · iexact Hs3
    iapply (BigSepM.bigSepM_insert (by
      rw [gmap_get?_eq, GMap.lookup_insert_ne _ _ Hcfg.n12]; rfl)).2
    isplitr; · iexact Hs2
    iapply (BigSepM.bigSepM_insert (GMap.lookup_empty _)).2
    isplitr; · iexact Hs1
    iapply BigSepM.bigSepM_empty.2; itrivial
  -- the imports' package facts
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Pv3 : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc $$ []
  · iPkgInit
  -- `io.EOF`, from its package's facts
  ihave #Heof : v3rpc.eofVar (GF := GF) $$ []
  · iapply v3rpc.eofVar_of_init
    iPkgInit
  (try wp_auto)
  -- `etcdstart.NewMember(name, peer, peerAddr, client, cluster, token, snapCount, catchUp, lg)`,
  -- in the cluster's compaction mode
  wp_apply (wp_NewMember N name peerAddr client cfg.Token' cfg.SnapCount' cfg.SnapCatchUp' peer
      cluster lg
      (GMap.insert cfg.Name3' sl₃ (GMap.insert cfg.Name2' sl₂ (GMap.insert cfg.Name1' sl₁ ∅)))
      (initURLs3 cfg) (urlsOk cfg peerAddr client) ps bootLog ctxs dir id γ ρ E₀ Φs γn lm
      (by omega) Hrb48 HrbN HwbN hvs hrule hboot hblen Hγn1 Hγn2 Hdirok Hdir Hdirps
      ⟨rfl, rfl, ⟨_, _, _, rfl⟩, rfl⟩ (fun _ => by rw [Hiu]; exact etcdstart.advOk_httpURL _ (etcdstart.ipv4HostPort_of_addrFits _ Hpf)) Hpf Hcf
      (etcdstart.utf8Keys_insert _ _ _ Hcfg.utf3 (etcdstart.utf8Keys_insert _ _ _ Hcfg.utf2
        (etcdstart.utf8Keys_insert _ _ _ Hcfg.utf1 etcdstart.utf8Keys_empty))) HnL Hbuq Hdbo Hmux) $$ [Htok Hmb Hfresh] as %srv %err Hres
  · iframe; iframe #
  icases Hres with (⟨%Herr, Htok⟩ | ⟨%Herr, Htok, Hmb⟩)
  · -- `NewMember` failed: the error returned
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    wp_auto
    iapply HΦ; ileft; iframe Htok; ipureintro; simp
  subst Herr
  wp_auto
  -- `net.Listen("tcp", client)`: the member's client address, before the server starts
  wp_apply (wp_Listen go!"tcp" client) $$ [Hcaddr] as %clis %cerr Hclis
  · iframe; ipureintro; rfl
  icases Hclis with (⟨%Hcerr, Hclis, Hcleft⟩ | %Hcerr)
  rotate_left
  · cases cerr with
    | nil => exact absurd rfl Hcerr
    | ok ei => ?_
    wp_auto
    iapply HΦ; ileft; iframe Htok; ipureintro; simp
  subst Hcerr
  wp_auto
  -- `s.Start()`
  wp_apply (etcdstart.wp_Start_built wp_Start srv ρ E₀ lg γn id N _ HrbN lm Hrb48) $$ [Hmb Htok] as Hup
  · iframe
  (try wp_auto)
  -- (#92) the member's TLS fallback off, for the flagged start (`kv_lease_served_watch`)
  icases etcdstart.memberUp_cca _ _ _ _ _ _ _ $$ Hup with ⟨Hup, #Hcca⟩
  icases etcdstart.memberUp_served _ _ _ _ _ _ _ $$ Hup with ⟨%E, %cfg, %γw, %HEc, #Hreq, #Hrd, #Hlb,
    #Hsf, Hgo, Hlg3, Hbemu, #Hwb, Hstk, Hctl, #HLR⟩
  obtain ⟨HEa, hau, HEo, HElg, HEtr, HEw, HEmto⟩ := HEc
  -- (no-mode N3 m5a) the store runs (`.on γa`), kept disabled at `au = false`
  have Hany : E.authMode ≠ .any := by obtain ⟨γa, h⟩ := HEo; rw [h]; intro h'; cases h'
  ihave #HpinM : kvWlIsM ρ.kv.au ρ.kv none $$ []
  · rw [hau, kvWlIsM_false]; iexact Hpin
  -- `v3rpc.Server(s, nil, nil, opt)`: its configuration from `NewServer`'s and `Start`'s
  ihave #HzlgC : zapLoggerOk cfg.Logger' $$ []
  · rw [HElg]; iexact Hzlg
  -- the watch runs' thread bound
  have Htbr : threadBound GF ≤ Int.toNat sync.rwmutex.actualMaxReaders := by
    rw [sync.rwmutex.actualMaxReaders_unseal]; omega
  ihave #Hkv0 := h_raftKV_serverM srv E { ρ with wait := γw } ρ.rd none (W64 0) [] .none 0 none $$ []
  · iframe #; ipureintro; exact Hany
  imod (h_grpcCfgOk_of_startedM srv E { ρ with wait := γw } ρ.rd cfg [] ρ.kv.au
      (v3rpc.srvKVAnsM ρ.kv.au srv E { ρ with wait := γw } ρ.rd none (W64 0) [] .none 0 none)) $$ []
    with ⟨%C, #Hgc, %HC⟩
  · iframe #
    rw [HEtr.1]
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply BigSepL.bigSepL_nil.2; itrivial
    · ileft; ipureintro; exact HEtr.2
  -- (2026-10-21, D28) the server option: the keepalive policy, neutral
  (try wp_auto)
  wp_apply wp_KEP as %kv #Hkv
  wp_apply wp_slice_literal (V := GoInterface) [kv]
  try (isplitr; (ipureintro; rfl))
  iintro %gslp ⟨Hgsl, -⟩
  simp only [go.arrayLiteralSize, List.foldl]
  (try wp_auto)
  imod ownSlice_persist _ _ _ $$ Hgsl with #Hgsl
  ihave #Hwpi := srvServeFacts_interval srv E cfg $$ Hsf
  wp_apply (wp_Server Hms srv C _ _ [kv] Hbuq (by omega)) $$ [Hlg3 Hbemu Hgo]
    as %gs ⟨%q, %p, %pw, %pa, %ql, %pl, %pc, %pm, %il, %im, %iu, %ims, %is, %svcs, %regs, %sregs, %cid, %mid,
      %lcid, %lmid, %R,
      Hgsn, %Hregs, -, #Hql, #Hlat, #Hq, #Hkvs, #Hws, %HR, #Hil, #Him, #Hiu, #HiuNR, #HilNR, #HimNR, #Hims, #His, Hlg4,
      Hbemu2, Hgo2, #Hics⟩
  · iframe; iframe #
    ipureintro; rw [HEw]; simp
  -- the registrations' old form (`serverRegsOk`, exact since auth-mediation M1)
  replace Hregs := v3rpc.serverRegsOk_sub Hregs
  haveI := Hms
  -- `go holdToken()`: the forked goroutine never returns (its token, which the gRPC runs needed
  -- until per-type stage B3, is unused: the runs borrow from the server's run pools)
  ihave #Plk : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.cluster3 $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_fork_tok_self as -
  · wp_apply wp_holdToken as Hf
    iexfalso; iexact Hf
  rcases (show lm = .none ∨ lm ≠ .none by cases lm <;> simp) with hlm | hlm
  rotate_left
  · -- (lease-mono3) a mode that grants leases: `Server`'s and `Listen`'s results as `grpcUp` (as
    -- `etcdstart.Serve` packs them), then the lease reads, the mode's registrations, the `Watch`
    -- stream and the address refusal-free (`kv_lease_served_watch`)
    obtain ⟨hRs, hRE, hRw, hRγ, -⟩ := HR
    ihave #Hlu : etcdstart.grpcLeaseUp srv C.A regs $$ []
    · iunfold etcdstart.grpcLeaseUp
      iexists ql, pl, lcid, lmid
      iframe #
      ipureintro; exact Hregs.2.2.2.1
    ihave Hgsn : iprop((grpcSrvNew gs [il, im, iu] [ims, is] svcs regs sregs ∗ netListenerAt clis client) ∨
        (grpcSrvAtLis gs clis client [il, im, iu] [ims, is] svcs regs sregs ∗ ⌜noRefusalAt client⌝))
      $$ [Hgsn Hclis]
    · ileft; iframe Hgsn Hclis
    ihave #Hunr : etcdstart.srvUnaryNR srv il im iu $$ []
    · iunfold etcdstart.srvUnaryNR; iframe #
    ihave Hup : etcdstart.grpcUp srv E { ρ with wait := γw } ρ.rd none gs clis client cid mid R
        $$ [Hgsn Hlg4 Hbemu2 Hgo2 Hcleft]
    · iunfold etcdstart.grpcUp
      iexists C, q, p, pw, il, im, iu, ims, is, svcs, regs, sregs
      iframe; iframe #
      ipureintro
      exact ⟨HC.1, HC.2.1, Hregs.1, Hregs.2.1, hRs, by rw [hRE, HC.2.1], hRw, hRγ, Hregs.2.2.2.2.2,
        by rw [HC.2.2]; exact HEmto⟩
    -- (R9) the watch path's server facts
    haveI := v3rpc.srvWOk_persistent hP (etcdstart.srvWOf E ρ.rd false) R.wsl v3rpc.wsN
    ihave #HWok : v3rpc.srvWOk (etcdstart.srvWOf E ρ.rd false) R.wsl v3rpc.wsN $$ []
    · rw [hRw]
      iapply (etcdstart.srvWOk_of_up hP hR srv E ρ.rd cfg C (by omega))
      iframe #
    ihave #HWl := EtcdGrove.client.srvWLaws_of_ok (etcdstart.srvWOf E ρ.rd false) R.wsl v3rpc.wsN $$ HWok
    -- (#92, until `memberServed` keeps the flags) the address refusal-free, as `memberServed` holds it
    ihave ⟨Hup, %Hnr⟩ := etcdstart.grpcUp_noRefusal srv E { ρ with wait := γw } ρ.rd none gs clis client
      cid mid R hau $$ [Hup]
    · iframe Hup; iframe #
    imod (etcdstart.kv_lease_served_watch srv E { ρ with wait := γw } ρ.rd none gs clis client cid mid R
        Hrb48 (by omega) Hrf (HlP hlm) rfl lm hm Hms.watch_impl (etcdstart.srvWOf E ρ.rd false) rfl
        Htbr HLv hau)
      $$ [Hstk Hup HWok]
      with ⟨⟨%Svc, Hserv⟩, Hgo, #Hlr, Hls, ⟨%pw', #Hws'⟩, %HR', #Hstr, -, #Htb⟩
    · iframe; iframe #
    -- `go gs.Serve(l)`
    wp_apply wp_fork $$ [Hserv]
    · wp_apply (wp_GServe gs clis client Svc) $$ [$Hserv] as %serr -
      ipureintro; exact isPanic_intoVal serr
    (try wp_auto)
    iapply HΦ
    iright
    isplitr; · ipureintro; rfl
    iunfold memberServed
    iexists E, γw, cid, mid
    isplitl []; · ipureintro; exact ⟨HEa, hau, HEo⟩
    isplitl []; · iexact Hreq
    isplitl []; · iexact Hrd
    isplitl []; · iexact Hlb
    isplitl [Hgo]; · iexact Hgo
    isplitl [Hctl]; · iexact Hctl
    isplitl [Hls]
    · iapply (servedRegs_of_lease lm hlm client srv E ρ γw cid mid)
      isplitl []; · iexact Hlr
      iexact Hls
    isplitl []
    · iexists pw', R
      iframe #
      isplitr
      · ipureintro; exact HR'
      -- (phase 7's switch, SW1) what the member serves, at every address serving its table
      iapply etcdstart.tableAt_mono
      iframe Htb
      iintro !> %a ⟨#HRd, #HSv, #Hw⟩
      imodintro
      iunfold memberRegs
      iframe Hw
      iapply (servedRegs_of_lease lm hlm a srv E ρ γw cid mid)
      iframe #
    ipureintro; exact Hnr
  subst hlm
  simp only [memberServed_none]
  -- the run pools, from `memberUp`'s stocks
  imod (etcdstart.kvServeStocks_pools srv E ρ.rd ⊤) $$ Hstk with ⟨#Hrp, #Hrb⟩
  -- (W2) the watch server's environment is the server's
  obtain ⟨hRs, hRE, hRw, hRγ, -⟩ := HR
  rw [HC.2.1] at hRE
  ihave #Hkva := EtcdGrove.client.kvServerAt_of_is p srv C.A cid mid C.n $$ Hkvs
  rw [HC.1]
  -- (D29) the member never refuses: authentication off, a voter (the members' axiom); (phase 7's
  -- switch, SW1) the server comes back bound to its listener
  ihave ⟨Hgsn, %Hnr⟩ := (EtcdGrove.etcd_noRefusal client gs q p srv clis E
      { ρ with wait := γw } [il, im, iu] [ims, is] svcs regs sregs Hregs.1 hau) $$
    [Hgsn Hclis]
  · iframe Hgsn Hclis; iframe #
  -- (W2) the `Watch` stream's run contract, which the start registers (phase 7's switch, SW1)
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  haveI := v3rpc.srvWOk_persistent hP (etcdstart.srvWOf E ρ.rd false) R.wsl v3rpc.wsN
  ihave #HWok : v3rpc.srvWOk (etcdstart.srvWOf E ρ.rd false) R.wsl v3rpc.wsN $$ []
  · rw [hRw]
    iapply (etcdstart.srvWOk_of_up hP hR srv E ρ.rd cfg C (by omega))
    iframe #
  ihave #HWl := EtcdGrove.client.srvWLaws_of_ok (etcdstart.srvWOf E ρ.rd false) R.wsl v3rpc.wsN $$ HWok
  ihave #Hwr := EtcdGrove.v3rpc.etcd_watch_served_chain pw R (etcdstart.srvWOf E ρ.rd false) ims is
      ρ.rd (by rw [hRE]; rfl) Htbr HLv Hms.watch_impl $$ []
  · rw [hRs, hRE]
    iframe #
  ihave Hgsn : iprop((grpcSrvNew gs [il, im, iu] [ims, is] svcs regs sregs ∗ netListenerAt clis client) ∨
      grpcSrvAtLis gs clis client [il, im, iu] [ims, is] svcs regs sregs) $$ [Hgsn]
  · iright; iexact Hgsn
  imod (EtcdGrove.client.etcd_kv_started client gs q p srv clis E { ρ with wait := γw } ρ.rd none
      cid mid C.n il im iu ims is svcs regs sregs
      [EtcdGrove.v3rpc.watchMethod pw R (etcdstart.srvWOf E ρ.rd false)] Hregs.1
      (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact Hregs.2.1) (by simp)
      Hrf Hregs.2.2.2.2.2 rfl HLv (EtcdGrove.client.sint_etcdMaxTxnOps (by rw [HC.2.2]; exact HEmto)) hau)
    $$ [Hgsn Hcleft] with ⟨Hserv, #Hss, #HPut, #HRange, #HDel, #HTxn, #HCmp, #Hsat, #Htab⟩
  · iframe Hgsn Hcleft
    iframe Pv3 Psrv Hreq Hrd Hlb Hkva Hq Hil Him Hiu Hrp Hrb Hwr
    isplitr
    · ipureintro; exact Hany
    isplitr
    · iintro !>
      imodintro
      iunfold idCred
      ipureintro; exact Hrb48
    iexact HpinM
  ihave #Hwst := BigSepL.bigSepL_singleton.1 $$ Hss
  -- (phase 7's switch, SW1) what the member serves, at every address serving its table
  ihave #Htbl : etcdstart.tableAt client
      (fun a => memberRegs .none a srv E ρ cid mid R) $$ []
  · iunfold etcdstart.tableAt
    iexists _, _, _, _, _
    iframe Hsat
    iintro !> %a #Ha
    try dsimp only
    imod Htab $$ %a Ha with ⟨#Hsa, #G1, #G2, #G3, #G4, #G5⟩
    ihave #Hwa := BigSepL.bigSepL_singleton.1 $$ Hsa
    try simp only [EtcdGrove.v3rpc.watchMethod, v3rpc.pbWatchRequestT, v3rpc.pbWatchResponseT]
    ihave #G1' := isGrpcRpcMd_mono_upd _ _ _ _ (EtcdGrove.client.etcdPutSpecEWl_none E _ cid mid) $$ G1
    ihave #G3' := isGrpcRpc_mono _ _ _ _ (EtcdGrove.client.etcdDeleteSpecWl_none E _ cid mid) $$ G3
    ihave #G4' := isGrpcRpcMd_mono_upd _ _ _ _ (EtcdGrove.client.etcdTxnSpecEWl_none E _ _ cid mid) $$ G4
    imodintro
    iunfold memberRegs
    simp only [servedRegs, etcdstart.etcdKVAt_eq]
    iframe #
  try simp only [EtcdGrove.v3rpc.watchMethod, v3rpc.pbWatchRequestT, v3rpc.pbWatchResponseT]
  -- `go gs.Serve(l)`
  wp_apply wp_fork $$ [Hserv]
  · wp_apply (wp_GServe gs clis client _) $$ [$Hserv] as %serr -
    ipureintro; exact isPanic_intoVal serr
  (try wp_auto)
  iapply HΦ
  iright
  isplitr; · ipureintro; rfl
  iexists E, γw, cid, mid
  ihave #HPut' := isGrpcRpcMd_mono_upd _ _ _ _ (EtcdGrove.client.etcdPutSpecEWl_none E _ cid mid) $$ HPut
  ihave #HDel' := isGrpcRpc_mono _ _ _ _ (EtcdGrove.client.etcdDeleteSpecWl_none E _ cid mid) $$ HDel
  ihave #HTxn' := isGrpcRpcMd_mono_upd _ _ _ _ (EtcdGrove.client.etcdTxnSpecEWl_none E _ _ cid mid) $$ HTxn
  iframe Hgo2 HPut' HRange HDel' HTxn' HCmp Hctl
  iframe #
  isplitl []
  · ipureintro
    exact ⟨HEa, hau, HEo⟩
  isplitl []
  · ipureintro; exact ⟨hRs, hRE⟩
  ipureintro; exact Hnr

end proof

end cluster3
end EtcdGrove
end Perennial
