/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/auth/startServer.lean` (the auth plan's
E3zb, 2026-10-28). Lean-first (no Rocq counterpart).

The steps (`etcdstart.StartServer`'s, `etcdstart.newServer`'s and `etcdstart.wp_Start_built`'s, with auth on):
the peer URL slice and the cluster's map `{authkv ↦ peer}` (read-only from here on, D19r (F)); the
configuration's client URLs and feature gate; `NewServer` with auth on (`NewServer.specM true`: the
simple provider, the TTL `300`), whose post gives the mode `.on γa` and the built part with auth on (`isServerBuilt_of_gapM`); on success
`s.Start()` at the auth slot's `on γa` (`Start.spec`). An error of `NewServer` returns it, with the thread token.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.auth.startServer
public import Spec.go_etcd_io.etcd.server.v3.features.NewDefaultServerFeatureGate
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
namespace etcd_auth

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.auth.Assumptions]

theorem startServer.wp_proof
    (wp_FG : features.NewDefaultServerFeatureGate.spec (GF := GF) (hG := hG))
    (wp_NewServer :
      NewServer.specG (GF := GF) (hG := hG))
    (wp_Start : EtcdServer.Start.spec (GF := GF) (hG := hG)) :
    startServer.spec (GF := GF) (hG := hG) := by
  intro N lg bootLog ctxs dir id γ ρ E₀ Φs γn Htb Hrb48 HrbN HwbN hvs hrule hboot hblen Hγn1 Hγn2
    Hdirok Hdir Hdirps Hdbo
  wp_start as ⟨#Hzlg, Htok, #Hboot, #Hcci, Hmb, #Hnet, Hfresh⟩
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
  -- the peer URL slice and the cluster's map, read-only from here on (D19r (F))
  wp_apply wp_slice_literal
  try (isplitr; (ipureintro; rfl))
  iintro %peer ⟨Hpeer, -⟩
  simp only [go.arrayLiteralSize, List.foldl]
  (try wp_auto)
  wp_apply wp_map_make1 (K := GoString) (V := go_etcd_io.etcd.client.pkg.v3.types.URLs)
    as %pm Hpm
  wp_apply wp_mapInsert $$ Hpm as Hpm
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
  imod ownSlice_persist _ _ _ $$ Hpeer with #Hpeer
  imod ownMap_persist _ _ _ $$ Hpm with #Hpm
  imod ownSlice_persist _ _ _ $$ Hcurls with #Hcurls
  have hsl : ∀ p : Loc, slice.mk p (W64 (max (max (0 + 1) 0) 0)) (W64 (max (max (0 + 1) 0) 0)) =
      slice.mk p (W64 1) (W64 1) := fun _ => rfl
  simp only [hsl] at *
  ihave #Hsls : [∗map] k ↦ sl ∈ GMap.insert go!"authkv" (slice.mk peer (W64 1) (W64 1)) ∅,
      sl ↦*□ (fun _ => [etcdstart.httpURL go!"127.0.0.1:23926"]) k $$ []
  · iapply (BigSepM.bigSepM_insert (GMap.lookup_empty _)).2
    isplitr; · iExactEq Hpeer; rfl
    iapply BigSepM.bigSepM_empty.2; itrivial
  letI : MemStorReg GF := ⟨γ.reg⟩
  have hblen' : γ.boot.length ≤ 2 ^ 60 := by rw [hboot]; exact hblen
  -- `NewServer(cfg)` with auth on
  -- (sweep repairs 1, B4) `ETCD_VERIFY` off, from the member's fresh bundle
  icases etcdstart.memberFreshRes_verify _ _ _ $$ Hfresh with ⟨#Hvoff, Hfresh⟩
  -- (lease 7(b) Phase B) the network's peer URLs' protocol, for `NewServer`'s `#Hpao`
  icases etcdstart.memberFreshRes_net _ _ _ $$ Hfresh with ⟨#Hpao, Hfresh⟩
  have Hcu48 : (2 : Int) ^ 48 ≤ uint.Z (W64 281474976710656) := by word
  wp_apply (wp_NewServer _ ⟨[etcdstart.httpURL go!"127.0.0.1:23926"],
        [etcdstart.httpURL go!"127.0.0.1:23916"],
        GMap.insert go!"authkv" (slice.mk peer (W64 1) (W64 1)) ∅,
        fun _ => [etcdstart.httpURL go!"127.0.0.1:23926"]⟩
      γ id ctxs ρ E₀ N Φs γn dir γd .none hraft (by rw [hboot]; exact hrule)
      (fun _ => Hcu48) hc0 hch hlog
      ⟨by simp, by simp [mvcc.rangeLimitMax]⟩
      (by simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
      v3rpc.maxTxnOpsOk_default (v3compactor.bootCfg_off _ _ _ (by first | rfl | simp))
      hNx Htb Hrb48 HrbN
      hblen' hpfx hΦs ⟨fgp, Hfgp, rfl⟩ Hdirok
      (etcdstart.peerURLsDir_httpURL dir id _ Hdirok Hdir)
      (etcdstart.etcdURLsFit_httpURL go!"127.0.0.1:23926" (by decide))
      (etcdstart.etcdURLsFit_httpURL go!"127.0.0.1:23916" (by decide)) (etcdstart.nameFits_of go!"authkv" (by decide))
      -- (2026-11-03, the final whole-`bootOk` review) the raft node's and the transport's slots: the
      -- literal's clock, the directory of the peers
      (raftNode.bootCfg_of _ rfl) (lease.minTTLCfg_of _ rfl rfl rfl hmlt.1 hmlt.2) (by rw [hvs]; exact Hdirps)
      ⟨rfl, by word, by word⟩
      -- (2026-11-04, the lease-expiry plan's Part C) the lease slot: auth on grants no lease
      (lease.bootCfg_none _ _ (lease.runCfg_lm hslg))
      -- (2026-11-03, the whole-`bootOk` review) `bootstrap`'s configuration conditions, from the
      -- literal, and the write budget
      (etcdstart.bootCfgOk_of _ rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl)
      ⟨rfl, etcdstart.discoveryZero_len, etcdstart.utf8Keys_insert _ _ _ (by decide) etcdstart.utf8Keys_empty,
        dirFits_memberDataDir go!"authkv" (by decide)⟩
      HwbN)
    $$ [Htok Hnboot Hids Hwtok Hsp Hidx Hcok Hrev Hnk Hlw Hreg Hsdir Hfresh] as %srv %err Hres
  · iframe
    iframe #
    isplitr
    · iapply (bootstrapContractFAt_ofC (GF := GF) _ iprop(emp) _ _ γ id ctxs N dir)
      iapply Hboot
      ipureintro
      refine ⟨?_, ⟨rfl, rfl, ⟨_, rfl⟩, rfl⟩, hvs, hrule, hboot⟩
      unfold cfgOk; simp [memberDataDir]
    isplitr
    · iunfold bootCfgRO
      isplitr; · iExactEq Hpeer; rfl
      isplitr; · iExactEq Hcurls; rfl
      isplitr; · iExactEq Hpm; rfl
      isplitr; · iexact Hsls
      ipureintro; exact fun _ => etcdstart.advOk_httpURL _ (etcdstart.ipv4HostPort_of_addrFits _ (by first | assumption | decide))
    isplitl [Hreg]
    · iunfold memStorRegAuth; iexact Hreg
    -- the WAL's slot (`wal.bootRes`), from the member's fresh bundle
    isplitl [Hfresh]
    · iapply etcdstart.memberFreshRes_boot go!"authkv" _ _ rfl (srvWalDirOf_lit go!"authkv"); iexact Hfresh
    isplitr; · ipureintro; exact ⟨Hγn1, Hγn2⟩
    isplitr; · ipureintro; exact Hsloc
    isplitr; · ipureintro; exact Hdbo
    ipureintro; exact storage.openMmapOk_of_quota_zero _ rfl rfl
  icases Hres with (⟨⟨%Hsn, %Herr⟩, Htok⟩ | ⟨%Herr, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %HE, Hstk,
    #Hwb, Hbuilt, Hgap, Hserve, Hsv, Hmon, -, Hrc, #Hnm, Htokp, -, #Hlsrv, -, #Hcca, #HBF, -, Hkeep⟩)
  · -- `NewServer` failed: the error returned, with the thread token
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    wp_auto
    iapply HΦ; ileft; iframe Htok; ipureintro; simp
  subst Herr
  wp_auto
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

end etcd_auth
end EtcdGrove
end Perennial
