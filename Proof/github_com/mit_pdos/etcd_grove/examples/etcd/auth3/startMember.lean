/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/auth3/startMember.lean` (the auth3 Scope's
A1, 2026-11-14). Lean-first (no Rocq counterpart).

The steps: authkv's `startServer.wp_proof` (the configuration's client URLs and feature gate,
`NewServer.specM true`, `s.Start()` at the auth slot's `on γa`) at the member's name, URLs and the
cluster's map (the caller's, read-only), with `etcdstart.NewMember.wp_proof`'s serving of the raft
handler between `NewServer` and `Start`: `net.Listen` at the peer address (its listen right, from
the fresh bundle), the listener registered with the network's raft protocol, `go http.Serve(l,
s.RaftHandler())` at the member's own peer address. An error of `NewServer` or `Listen` returns it,
with the thread token.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.auth3.startMember
public import Spec.go_etcd_io.etcd.server.v3.features.NewDefaultServerFeatureGate
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__RaftHandler
public import Spec.net.Listen
public import Spec.net.ListenHttp
public import Proof.net.http.Axioms
public import Proof.net.http.MuxLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Served
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_auth3

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.auth3.Assumptions]

theorem startMember.wp_proof
    (wp_FG : features.NewDefaultServerFeatureGate.spec (GF := GF) (hG := hG))
    (wp_NewServer :
      NewServer.specG (GF := GF) (hG := hG))
    (wp_ListenHttp : net.Listen.specHttp (GF := GF) (hG := hG))
    (wp_RaftHandler : EtcdServer.RaftHandler.spec (GF := GF) (hG := hG))
    (wp_Start : EtcdServer.Start.spec (GF := GF) (hG := hG)) :
    startMember.spec (GF := GF) (hG := hG) := by
  intro N name peerAddr client peer cluster lg M iu ps bootLog ctxs dir id γ ρ E₀ Φs γn Htb Hrb48
    HrbN HwbN hvs hrule hboot hblen Hγn1 Hγn2 Hdirok Hdir Hdirps HU Hiu Hpf Hcf HU8 HnL Hdbo Hmux
  wp_start as ⟨#Hzlg, Htok, #Hpeer, #Hcl, #Hsls, #Hboot, #Hcci, Hmb, #Hnet, Hfresh⟩
  -- the peer address's listen right and raft protocol, out of the fresh bundle (to `net.Listen` and
  -- `http.Serve`); the rest to `NewServer`
  icases etcdstart.memberFreshRes_peer _ _ _ _ rfl $$ Hfresh with ⟨⟨Haddr, Hpown⟩, Hfresh⟩
  iunfold etcdstart.raftPeerAt at Hpown
  icases Hpown with ⟨%Hlans, Hpown⟩
  iunfold bootPremise at Hboot
  ihave %Hlg := zapLoggerOk_ne_null lg $$ Hzlg
  iunfold etcdstart.memberBootOn at Hmb
  icases Hmb with ⟨%Hρ, Hsp, Hnboot, #Hsrl, #Hidc, #Hpfxi, #Hidk, #HNZ0, #Hpmint, #Hrdctx,
    Hids, Hwtok, Hidx, Hcok, Hrev, Hnk, Hlw, #Hkvinv, Hreg, %γd, %Hsloc, Hsdir⟩
  obtain ⟨hraft, hc0, hch, hlog, hpfx, hΦs, hNx, hslg, hau, hmlt⟩ := Hρ
  ihave #Pfeat : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.features $$ []
  · iPkgInit
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  (try wp_auto)
  -- the configuration's client URLs
  wp_apply wp_slice_literal
  try (isplitr; (ipureintro; rfl))
  iintro %curls ⟨Hcurls, -⟩
  simp only [go.arrayLiteralSize, List.foldl]
  (try wp_auto)
  wp_apply wp_FG $$ [] as %fgp ⟨%Hfgp, Hfgo⟩
  · (try isplitl []); (try iPkgInit); iright; iexact Hzlg
  -- (#99 boot) the default gate, given up read-only
  imod (ownFeatureGate_default _) $$ Hfgo with ⟨#Hfg, #Hfgc, #Hflc⟩
  (try wp_auto)
  imod ownSlice_persist _ _ _ $$ Hcurls with #Hcurls
  letI : MemStorReg GF := ⟨γ.reg⟩
  have hblen' : γ.boot.length ≤ 2 ^ 60 := by rw [hboot]; exact hblen
  -- `NewServer(cfg)` with auth on
  -- (sweep repairs 1, B4) `ETCD_VERIFY` off, from the member's fresh bundle
  icases etcdstart.memberFreshRes_verify _ _ _ $$ Hfresh with ⟨#Hvoff, Hfresh⟩
  -- (lease 7(b) Phase B) the network's peer URLs' protocol, for `NewServer`'s `#Hpao`
  icases etcdstart.memberFreshRes_net _ _ _ $$ Hfresh with ⟨#Hpao, Hfresh⟩
  have Hcu48 : (2 : Int) ^ 48 ≤ uint.Z (W64 281474976710656) := by word
  wp_apply (wp_NewServer _ ⟨[etcdstart.httpURL peerAddr], [etcdstart.httpURL client], M, iu⟩
      γ id ctxs ρ E₀ N Φs γn dir γd .none hraft (by rw [hboot]; exact hrule)
      (fun _ => Hcu48) hc0 hch hlog
      ⟨by simp, by simp [mvcc.rangeLimitMax]⟩
      (by simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
      v3rpc.maxTxnOpsOk_default (v3compactor.bootCfg_off _ _ _ (by first | rfl | simp))
      hNx Htb Hrb48 HrbN
      hblen' hpfx hΦs ⟨fgp, Hfgp, rfl⟩ Hdirok
      (etcdstart.peerURLsDir_httpURL dir id peerAddr Hdirok Hdir)
      (etcdstart.etcdURLsFit_httpURL peerAddr Hpf) (etcdstart.etcdURLsFit_httpURL client Hcf) (etcdstart.nameFits_of name HnL)
      -- (2026-11-03, the final whole-`bootOk` review) the raft node's and the transport's slots: the
      -- literal's clock, the directory of the peers
      (raftNode.bootCfg_of _ rfl) (lease.minTTLCfg_of _ rfl rfl rfl hmlt.1 hmlt.2) (by rw [hvs]; exact Hdirps)
      ⟨rfl, by word, by word⟩
      -- (2026-11-04, the lease-expiry plan's Part C) the lease slot: auth on grants no lease
      (lease.bootCfg_none _ _ (lease.runCfg_lm hslg))
      -- (2026-11-03, the whole-`bootOk` review) `bootstrap`'s configuration conditions, from the
      -- literal, and the write budget
      (etcdstart.bootCfgOk_of _ rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl)
      ⟨rfl, etcdstart.discoveryZero_len, HU8, dirFits_memberDataDir name HnL⟩
      HwbN)
    $$ [Htok Hnboot Hids Hwtok Hsp Hidx Hcok Hrev Hnk Hlw Hreg Hsdir Hfresh] as %srv %err Hres
  · iframe
    iframe #
    isplitr
    · iapply (bootstrapContractFAt_ofC (GF := GF) _ iprop(emp) _ _ γ id ctxs N dir)
      iapply Hboot
      ipureintro
      refine ⟨?_, HU, hvs, hrule, hboot⟩
      unfold cfgOk; simp [memberDataDir]
    isplitr
    · iunfold bootCfgRO
      isplitr; · iExactEq Hpeer; rfl
      isplitr; · iExactEq Hcurls; rfl
      isplitr; · iExactEq Hcl; rfl
      isplitr; · iexact Hsls
      ipureintro; exact fun _ => by
        rw [show iu = initURLs3 from HU.2.2.2]
        show config.advOk [etcdstart.httpURL peerAddr] (initURLs3 name)
        rw [Hiu]
        exact etcdstart.advOk_httpURL _ (etcdstart.ipv4HostPort_of_addrFits _ Hpf)
    isplitl [Hreg]
    · iunfold memStorRegAuth; iexact Hreg
    -- the WAL's slot (`wal.bootRes`), from the member's fresh bundle
    isplitl [Hfresh]
    · iapply etcdstart.memberFreshRes_boot _ _ _ rfl (srvWalDirOf_lit _); iexact Hfresh
    isplitr; · ipureintro; exact ⟨Hγn1, Hγn2⟩
    isplitr; · ipureintro; exact Hsloc
    isplitr; · ipureintro; exact Hdbo
    ipureintro; exact storage.openMmapOk_of_quota_zero _ rfl rfl
  icases Hres with (⟨⟨%Hsn, %Herr⟩, Htok⟩ | ⟨%Herr, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %HE, Hstk,
    #Hwb, Hbuilt, Hgap, Hserve, Hsv, Hmon, -, Hrc, #Hnm, Htokp, HServeR, #Hlsrv, -, #Hcca, #HBF, -, Hkeep⟩)
  · -- `NewServer` failed: the error returned, with the thread token
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    wp_auto
    iapply HΦ; ileft; iframe Htok; ipureintro; simp
  subst Herr
  wp_auto
  -- `net.Listen("tcp", peerAddr)` (`etcdstart.NewMember`'s)
  ihave #Pnet : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
  · iPkgInit
  wp_apply (wp_ListenHttp go!"tcp" peerAddr) $$ [Haddr] as %lis %lerr Hlis
  · iframe; ipureintro; rfl
  icases Hlis with (⟨%Hlerr, Hlis⟩ | %Hlerr)
  rotate_left
  · cases lerr with
    | nil => exact absurd rfl Hlerr
    | ok ei => ?_
    wp_auto
    iapply HΦ; ileft; iframe Htok; ipureintro; simp
  subst Hlerr
  wp_auto
  -- the listener serves the peer address with the raft protocol (the program start's reservation)
  imod (http.httpListenerAt_of_listener lis peerAddr (raftProto (netRh γn))) $$ Hlis Hpown with Hlis
  -- `go http.Serve(l, s.RaftHandler())`: the member owns its peer address (the directory's)
  have Hown : (netRh γn).owner peerAddr = id := by
    rw [netRh_owner]
    exact netOwner_of_mem γn.dir (by rw [Hγn2]; exact Hdirok.2.1) id peerAddr (by rw [Hγn2]; exact Hdir)
  wp_apply (wp_RaftHandler Hmux srv γn id τ peerAddr Hlans Hown) as %h ⟨%_, Hh⟩
  · iframe #
  (try wp_auto)
  wp_apply wp_fork $$ [Hlis Hh HServeR]
  · -- each handler invocation is also lent its goroutine's token (#85 S1)
    ihave Hh := (http.handlerOk_frame (raftHttpNet (netRh γn)) peerAddr (srvServeRes γn τ) threadTok h) $$ Hh
    wp_apply (http.Serve_ok (raftHttpNet (netRh γn)) lis h peerAddr (srvServeRes γn τ))
      $$ [Hlis Hh HServeR] as %serr -
    · iframe Hh HServeR
      rw [show (raftHttpNet (netRh γn)).proto peerAddr = raftProto (netRh γn) from rfl]
      iexact Hlis
    ipureintro; exact isPanic_intoVal serr
  (try wp_auto)
  obtain ⟨hagree, γa, hγa⟩ := HE
  -- what `Start` takes: the built part with auth on (at the boot state `x₀` and the read loop's
  -- environment `Er`, named once), the monitors off
  obtain ⟨x₀, hx₀⟩ : ∃ x, x = bootKVOn := ⟨_, rfl⟩
  obtain ⟨Er, hEr⟩ : ∃ Er, Er = srvErM ρ E₀ (W64 0) (W64 0) x₀ id (srvTrKey γn γk) (srvTrStopK γk) := ⟨_, rfl⟩
  ihave Hsb := isServerBuilt_of_gapM srv γA ci TM E ρ ρ.rd Er γrn b (W64 0) (W64 0) (W64 0) x₀ N
      $$ [Hbuilt Hgap]
  · subst hEr hx₀
    iframe
  iunfold srvMonitorCfg at Hmon
  icases Hmon with ⟨#Hmc, #Hmd, #Hmf, Hlgm, #Hmw⟩
  ihave #Hoff : srvMonitorsOff srv $$ []
  · iunfold srvMonitorsOff
    isplitr; · iExactEq Hmc; rfl
    isplitr; · iExactEq Hmd; rfl
    isplitr
    · iexists _
      iframe Hmf Hfgc
    -- (wal-link L2) no WAL purge: the literal leaves `MaxWALFiles` zero
    iExactEq Hmw; rfl
  iunfold srvServeBuilt at Hserve
  icases Hserve with ⟨#Hsf, Hbemu, Hlg1, Hlg2⟩
  -- `s.Start()` at the auth slot's `on γa`: the built part as the slot's row
  have hB := isServerBuiltM_C (GF := GF) γa srv γA ci TM E ρ ρ.rd Er γrn b (W64 0) (W64 0)
    (W64 0) x₀ N (hC := hγa)
  ihave Hsb := hB $$ [Hsb Hkeep]
  · iframe Hsb
    iapply (srvStop.slot_intro (γk := γk) (Er := Er) (h := by rw [hEr]; rfl) (hk := by rw [hEr]; rfl)) $$ Hkeep
  ihave #HexReady := srvExpiryReady_off srv E ρ (fun hm => by
    have h : lease.Mode.none = .revocable := (lease.runCfg_lm hslg).symm.trans hm
    exact nomatch h)
  have h' := wp_Start false false srv γA ci TM γa E ρ ρ.rd ρ.rd.raft.raft.boot.length Er γrn b (W64 0) (W64 0) (W64 0) x₀ N
  -- (P10) `Start.spec` at the plain mode: the construction premise and the stop right as before
  simp only [isServerBuiltCL_none, srvStopImgL_none, ← srvStopRight_eq_G] at h'
  simp only [Option.isNone_none, Bool.true_and, srvStopReqK, rnWalTokLM, cond_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hau] at h'
  -- (#99 boot2) the hash monitors off: `Start`'s run configuration
  ihave HoffR := srvMonitorsRun_of_off srv E ρ.rd $$ Hoff
  -- (#102 item 6) an update after `Start` returns, to give the stop right up
  iapply wp_fupd
  wp_apply h' $$ [HoffR Hsb Htok Hlg1 Hlg2 Hsv Hlgm Hrc] as ⟨%γw, #Hreq, #Hrd, ⟨#Hlb, -⟩, Hgo, Hlg3, Hsr, -, ⟨%γg, %ddR, Hkit, Hright⟩⟩
  · iframe; iframe #
    ipureintro; exact ⟨hγa, Hrb48, HrbN, by trivial⟩
  subst hEr hx₀
  icases etcdstart.srvStartReaders_offM srv E ρ.rd $$ Hsr with ⟨Hrslots, Hrun, -⟩
  -- (#102 item 6, 2026-12-27) this member is never stopped: its right given up
  imod srvStopRight_giveUp srv γg E _ _ _ _ _ $$ Hright with #Hnv
  ihave Hopen : srvServeOpen srv E $$ [Hkit]
  · iunfold srvServeOpen
    iexists γg
    isplitr
    · iexact Hnv
    · iexact Hkit
  imodintro
  iapply HΦ
  iright
  isplitr; · ipureintro; rfl
  iexists γa
  have hon : E.authOn = true := by unfold apply.AEnv.authOn; rw [hγa]; rfl
  ihave #Hreq' : isServerReqM E.authOn srv E { ρ with wait := γw } $$ []
  · rw [hon]; iexact Hreq
  ihave #Hrd' : isServerReadM E.authOn srv E ρ.rd $$ []
  · rw [hon]; iexact Hrd
  iclear Hreq Hrd
  ihave #Hlr : etcdstart.srvLeaseRd srv E .none $$ []
  · iapply etcdstart.srvLeaseRd_of_srvInv srv E .none true $$ Hlsrv
  iapply etcdstart.memberUpOn_intro _ _ _ _ _ _ _ E _ γw
  -- (per-type stage B2) the raw run-pool stocks first, framed explicitly; the pure part last (the
  -- configuration is found by the framing)
  isplitr
  rotate_left
  · isplitl [Hstk]
    · iexact Hstk
    isplitl [Hrun]
    · iexact Hrun
    iframe
    iframe #
    isplitl [Htokp]
    · iunfold etcdstart.srvPeerCtl
      iexists τ
      iframe Hnm Htokp
    -- the TLS fallback off: the configuration's `ClientCertAuthEnabled` is the default `false`
    -- (auth-lease S4) the lessor's reader side `Hlr` and the auth store's side `HBF` are framed by
    -- `iframe #` above
    iintro !> #Ht
    iapply srvTLSId_false srv $$ [Ht]
    iframe Ht
    iExactEq Hcca; rfl
  ipureintro; exact ⟨hagree, hγa, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩

end proof

end etcd_auth3
end EtcdGrove
end Perennial
