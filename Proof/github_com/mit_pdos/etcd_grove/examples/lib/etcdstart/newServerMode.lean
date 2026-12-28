/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/lib/etcdstart/newServerMode.lean` (2026-10-22, D33, as
`newServer`'s; the mode a parameter since 2026-11-02).
Lean-first (no Rocq counterpart).

The steps (putget3's `startMember`'s up to `NewServer`, which were putget's `Main`'s): the
configuration's literal (its client URLs, the feature gate); `NewServer` (at the member's storage
registry, D19r (B): each member's `bootstrap` joins its own; 2026-10-27, the server port: the
member's names', `memberBoot`, until then allocated here) (its premises from the literal, the member's
ghost state and `bootstrap`'s contract); on success, `memberBuilt` from its postcondition
(`isServerBuilt_of_gap`, the monitors off by the configuration's zero check intervals and the
gate's `CompactHashCheck`).

`wp_proofRestart` (restart S7.4, 2026-11-14): the same steps over `NewServer.specR`, at retention `0`,
auth off and no compaction mode: the restarted incarnation's names allocated from the cluster's facts
(`memberRestartFacts_alloc`), the image opened at its witnesses (`memberRestartRes_boot`), the
restart-only rows used there; on success, `memberBuiltR` from the post (the lessor at the snapshot it
recovered, `srvLeaseRd_of_srvInvAt`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.newServerMode
public import Spec.go_etcd_io.etcd.server.v3.features.NewDefaultServerFeatureGate
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServerR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthSrv

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcdstart

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]

/-- `newServerMode`: the glue over `NewServer.specG` (no-mode N3 m5a: at auth on, the deployment's `au = false`; until then `specG false`) (M2's item 14; periodic mode, 2026-11-02; the
`cmp` removal's Stage B′: no compaction mode). -/
theorem newServerMode.wp_proof
    (wp_FG : features.NewDefaultServerFeatureGate.spec (GF := GF) (hG := hG))
    (wp_NewServer :
      NewServer.specG (GF := GF) (hG := hG)) :
    newServerMode.spec (GF := GF) (hG := hG) := by
  intro N name peerAddr client token mode retention snapCount catchUp peer cluster lg M iu Uok ps
    bootLog ctxs dir id γ ρ E₀ Φs γn lm Htb Hrb48 HrbN HwbN hvs hrule hboot hblen Hγn1 Hγn2 Hdirok Hdir Hdirps
    HU Hsrt Hpf Hcf HU8 HnL Hmode Hbuq Hdbo
  wp_start as ⟨#Hzlg, Htok, #Hpeer, #Hcl, #Hsls, #Hboot, #Hcci, Hmb, #Hnet, Hfresh⟩
  ihave %Hlg := zapLoggerOk_ne_null lg $$ Hzlg
  iunfold bootPremise at Hboot
  iunfold memberBoot at Hmb
  icases Hmb with ⟨%Hρ, %Hnsn, Hsp, Hnboot, #Hsrl, #Hidc, #Hpfxi, #Hidk, #HNZ0, #Hpmint, #Hrdctx,
    Hids, Hwtok, Hidx, Hcok, Hrev, Hnk, Hlw, #Hkvinv, Hreg, %γd, %Hsloc, Hsdir⟩
  obtain ⟨hraft, hc0, hch, hlog, hpfx, hΦs, hNx, hslg, hau, hmlt⟩ := Hρ
  -- the imports' package facts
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
  -- (2026-10-27, the server port) the member's storage registry (D19r (B)), its `bootstrap`'s to
  -- join, is the member's names' (`memberBoot`; until then allocated here)
  letI : MemStorReg GF := ⟨γ.reg⟩
  imod ownSlice_persist _ _ _ $$ Hcurls with #Hcurls
  have hblen' : γ.boot.length ≤ 2 ^ 60 := by rw [hboot]; exact hblen
  -- (step 6 of the hubs, 2026-11-03) `NewServer.specG` at auth off, in the member's mode `cmp`; its
  -- mode-indexed rows at `false` are today's (by definition)
  -- (sweep repairs 1, B4) `ETCD_VERIFY` off, from the member's fresh bundle
  icases memberFreshRes_verify _ _ _ $$ Hfresh with ⟨#Hvoff, Hfresh⟩
  -- (lease 7(b) Phase B) the network's peer URLs' protocol, for `NewServer`'s `#Hpao`
  icases memberFreshRes_net _ _ _ $$ Hfresh with ⟨#Hpao, Hfresh⟩
  have wpNS : NewServer.specG (GF := GF) (hG := hG) := wp_NewServer
  wp_apply (wpNS _ ⟨[httpURL peerAddr], [httpURL client], M, iu⟩
      γ id ctxs ρ E₀ N Φs γn dir γd lm hraft (by rw [hboot]; exact hrule) (fun h => absurd h Hnsn) hc0 hch hlog
      ⟨by simp, by simp [mvcc.rangeLimitMax]⟩
      (by simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
      v3rpc.maxTxnOpsOk_default Hmode hNx Htb Hrb48 HrbN
      hblen' hpfx hΦs ⟨fgp, Hfgp, rfl⟩ Hdirok (peerURLsDir_httpURL dir id peerAddr Hdirok Hdir)
      (etcdURLsFit_httpURL peerAddr Hpf) (etcdURLsFit_httpURL client Hcf) (nameFits_of name HnL)
      -- (2026-11-03, the final whole-`bootOk` review) the raft node's and the transport's slots: the
      -- literal's clock, the directory of the peers
      (raftNode.bootCfg_of _ rfl) (lease.minTTLCfg_of _ rfl rfl rfl hmlt.1 hmlt.2) (by rw [hvs]; exact Hdirps)
      -- auth off: the auth mode's premise holds vacuously
      -- (no-mode N3 m5a) the simple token provider with its TTL, the literal's
      ⟨rfl, by word, by word⟩
      -- (2026-11-04, the lease-expiry plan's Part C) the lease slot, at the mode of `memberBoot`'s
      -- running-server premise (`lease.runCfg`), auth off
      (lease.bootCfg_of_run hslg)
      -- (2026-11-03, the whole-`bootOk` review) `bootstrap`'s configuration conditions, from the
      -- literal, and the write budget
      (bootCfgOk_of _ rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) ⟨rfl, discoveryZero_len, HU8, dirFits_memberDataDir name HnL⟩ HwbN)
    $$ [Htok Hnboot Hids Hwtok Hsp Hidx Hcok Hrev Hnk Hlw Hreg Hsdir Hfresh] as %srv %err Hres
  · iframe
    iframe #
    isplitr
    · rw [hau, Bool.not_false]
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
      ipureintro; exact Hsrt
    isplitl [Hreg]
    · iunfold memStorRegAuth; iexact Hreg
    -- the WAL's slot (`wal.bootRes`), from the member's fresh bundle
    isplitl [Hfresh]
    · iapply memberFreshRes_boot _ _ _ rfl (srvWalDirOf_lit _); iexact Hfresh
    isplitr; · ipureintro; exact ⟨Hγn1, Hγn2⟩
    isplitr; · ipureintro; exact Hsloc
    isplitr; · ipureintro; exact Hbuq
    isplitr; · ipureintro; exact Hdbo
    ipureintro; exact storage.openMmapOk_of_quota_zero _ rfl rfl
  icases Hres with (⟨⟨%Hsn, %Herr⟩, Htok⟩ | ⟨%Herr, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %HE, Hstk,
    #Hwb, Hbuilt, Hgap, Hserve, Hsv, Hmon, -, Hrc, #Hnm, Htokp, HServeR, #Hlsrv, #Httl, #Hcca, -, -, Hkeep⟩)
  · -- `NewServer` failed: the error returned
    iapply HΦ; ileft; iframe Htok; ipureintro; exact Herr
  subst Herr
  -- what `Start` takes: the built server, the monitors off
  ihave Hsb := isServerBuilt_of_gapM srv γA ci TM E ρ ρ.rd _ γrn b (W64 0) (W64 0) (W64 0) bootKVOn N
    $$ [Hbuilt Hgap]
  · iframe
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
  ihave #Hlr : srvLeaseRd srv E lm $$ []
  · iapply srvLeaseRd_of_srvInv srv E lm true $$ Hlsrv
  -- (the lease-expiry plan's E3 (c) stage 2) the lease-TTL row's raft part, at the peers
  ihave #Httl' : leaseTTLRowR srv ps $$ []
  · rw [← hvs]; iexact Httl
  -- (R2c-5) the data directory, the slot's (the literal's fields)
  icases srvStop.dataDir srv _ E γrn γk (memberDataDir name) rfl (srvWalDirOf_lit _) $$ Hkeep with ⟨#Hddir, Hkeep⟩
  icases srvStop.retention srv _ E γrn γk $$ Hkeep with ⟨#Hret, Hkeep⟩
  -- (#92) the TLS fallback off: the literal leaves `ClientCertAuthEnabled` false
  ihave #Hcca' : srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ false $$ []
  · iExactEq Hcca <;> rfl
  iapply HΦ
  iright
  isplitr; · ipureintro; rfl
  iframe Htok Httl' Hddir Hret
  iunfold memberBuilt
  obtain ⟨hagree, γa, hγa⟩ := HE
  iexists γA, ci, TM, E, γrn, b, _, γk, τ, γa
  simp only [etcdstart.memberPeerServeRes, Bool.false_eq_true, ↓reduceIte]
  -- (per-type stage B2) the raw stocks framed explicitly (`srvServeStock`)
  isplitr
  rotate_left
  · isplitl [Hstk]
    · iexact Hstk
    iframe
    iframe #
  ipureintro
  exact ⟨hagree, hγa, hau, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- `newServerMode.wp_proof` with the lessor at the caller's name (F7 step 2): over `NewServer.specAt`, the
slot's half passed to `NewServer`, `memberBuiltL` from its post. -/
theorem newServerMode.wp_proofAt
    (wp_FG : features.NewDefaultServerFeatureGate.spec (GF := GF) (hG := hG))
    (wp_NewServer :
      NewServer.specGAt (GF := GF) (hG := hG)) :
    newServerMode.specAt (GF := GF) (hG := hG) := by
  intro N name peerAddr client token mode retention snapCount catchUp peer cluster lg M iu Uok ps
    bootLog ctxs dir id γ ρ E₀ Φs γn lm γl Htb Hrb48 HrbN HwbN hvs hrule hboot hblen Hγn1 Hγn2 Hdirok Hdir Hdirps
    HU Hsrt Hpf Hcf HU8 HnL Hmode Hbuq Hdbo
  wp_start as ⟨Hlslot, #Hpkg0, #Hzlg, Htok, #Hpeer, #Hcl, #Hsls, #Hboot, #Hcci, Hmb, #Hnet, Hfresh⟩
  ihave %Hlg := zapLoggerOk_ne_null lg $$ Hzlg
  iunfold bootPremise at Hboot
  iunfold memberBoot at Hmb
  icases Hmb with ⟨%Hρ, %Hnsn, Hsp, Hnboot, #Hsrl, #Hidc, #Hpfxi, #Hidk, #HNZ0, #Hpmint, #Hrdctx,
    Hids, Hwtok, Hidx, Hcok, Hrev, Hnk, Hlw, #Hkvinv, Hreg, %γd, %Hsloc, Hsdir⟩
  obtain ⟨hraft, hc0, hch, hlog, hpfx, hΦs, hNx, hslg, hau, hmlt⟩ := Hρ
  -- the imports' package facts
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
  -- (2026-10-27, the server port) the member's storage registry (D19r (B)), its `bootstrap`'s to
  -- join, is the member's names' (`memberBoot`; until then allocated here)
  letI : MemStorReg GF := ⟨γ.reg⟩
  imod ownSlice_persist _ _ _ $$ Hcurls with #Hcurls
  have hblen' : γ.boot.length ≤ 2 ^ 60 := by rw [hboot]; exact hblen
  -- (step 6 of the hubs, 2026-11-03) `NewServer.specG` at auth off, in the member's mode `cmp`; its
  -- mode-indexed rows at `false` are today's (by definition)
  -- (sweep repairs 1, B4) `ETCD_VERIFY` off, from the member's fresh bundle
  icases memberFreshRes_verify _ _ _ $$ Hfresh with ⟨#Hvoff, Hfresh⟩
  -- (lease 7(b) Phase B) the network's peer URLs' protocol, for `NewServer`'s `#Hpao`
  icases memberFreshRes_net _ _ _ $$ Hfresh with ⟨#Hpao, Hfresh⟩
  have wpNS : NewServer.specGAt (GF := GF) (hG := hG) := wp_NewServer
  wp_apply (wpNS _ ⟨[httpURL peerAddr], [httpURL client], M, iu⟩
      γ id ctxs ρ E₀ N Φs γn dir γd lm γl hraft (by rw [hboot]; exact hrule) (fun h => absurd h Hnsn) hc0 hch hlog
      ⟨by simp, by simp [mvcc.rangeLimitMax]⟩
      (by simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
      v3rpc.maxTxnOpsOk_default Hmode hNx Htb Hrb48 HrbN
      hblen' hpfx hΦs ⟨fgp, Hfgp, rfl⟩ Hdirok (peerURLsDir_httpURL dir id peerAddr Hdirok Hdir)
      (etcdURLsFit_httpURL peerAddr Hpf) (etcdURLsFit_httpURL client Hcf) (nameFits_of name HnL)
      -- (2026-11-03, the final whole-`bootOk` review) the raft node's and the transport's slots: the
      -- literal's clock, the directory of the peers
      (raftNode.bootCfg_of _ rfl) (lease.minTTLCfg_of _ rfl rfl rfl hmlt.1 hmlt.2) (by rw [hvs]; exact Hdirps)
      -- auth off: the auth mode's premise holds vacuously
      -- (no-mode N3 m5a) the simple token provider with its TTL, the literal's
      ⟨rfl, by word, by word⟩
      -- (2026-11-04, the lease-expiry plan's Part C) the lease slot, at the mode of `memberBoot`'s
      -- running-server premise (`lease.runCfg`), auth off
      (lease.bootCfg_of_run hslg)
      -- (2026-11-03, the whole-`bootOk` review) `bootstrap`'s configuration conditions, from the
      -- literal, and the write budget
      (bootCfgOk_of _ rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) ⟨rfl, discoveryZero_len, HU8, dirFits_memberDataDir name HnL⟩ HwbN)
    $$ [Hlslot Htok Hnboot Hids Hwtok Hsp Hidx Hcok Hrev Hnk Hlw Hreg Hsdir Hfresh] as %srv %err Hres
  · isplitl [Hlslot]; · iexact Hlslot
    iframe
    iframe #
    isplitr
    · rw [hau, Bool.not_false]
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
      ipureintro; exact Hsrt
    isplitl [Hreg]
    · iunfold memStorRegAuth; iexact Hreg
    -- the WAL's slot (`wal.bootRes`), from the member's fresh bundle
    isplitl [Hfresh]
    · iapply memberFreshRes_boot _ _ _ rfl (srvWalDirOf_lit _); iexact Hfresh
    isplitr; · ipureintro; exact ⟨Hγn1, Hγn2⟩
    isplitr; · ipureintro; exact Hsloc
    isplitr; · ipureintro; exact Hbuq
    isplitr; · ipureintro; exact Hdbo
    ipureintro; exact storage.openMmapOk_of_quota_zero _ rfl rfl
  icases Hres with (⟨⟨%Hsn, %Herr⟩, Htok⟩ | ⟨%Herr, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %HE, Hstk,
    #Hwb, Hbuilt, Hgap, Hserve, Hsv, Hmon, -, Hrc, #Hnm, Htokp, HServeR, #Hlsrv, #Httl, #Hcca, -, -, Hkeep⟩)
  · -- `NewServer` failed: the error returned
    iapply HΦ; ileft; iframe Htok; ipureintro; exact Herr
  subst Herr
  -- what `Start` takes: the built server, the monitors off
  ihave Hsb := isServerBuilt_of_gapM srv γA ci TM E ρ ρ.rd _ γrn b (W64 0) (W64 0) (W64 0) bootKVOn N
    $$ [Hbuilt Hgap]
  · iframe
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
  ihave #Hlr : srvLeaseRd srv E lm $$ []
  · iapply srvLeaseRd_of_srvInv srv E lm true $$ Hlsrv
  -- (the lease-expiry plan's E3 (c) stage 2) the lease-TTL row's raft part, at the peers
  ihave #Httl' : leaseTTLRowR srv ps $$ []
  · rw [← hvs]; iexact Httl
  -- (R2c-5) the data directory, the slot's (the literal's fields)
  icases srvStop.dataDir srv _ E γrn γk (memberDataDir name) rfl (srvWalDirOf_lit _) $$ Hkeep with ⟨#Hddir, Hkeep⟩
  icases srvStop.retention srv _ E γrn γk $$ Hkeep with ⟨#Hret, Hkeep⟩
  -- (#84 part 2, B) the TLS fallback off: the literal leaves `ClientCertAuthEnabled` false
  ihave #Hcca' : srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ false $$ []
  · iExactEq Hcca <;> rfl
  iapply HΦ
  iright
  isplitr; · ipureintro; rfl
  iframe Htok Httl' Hddir Hret
  iunfold memberBuiltL
  obtain ⟨hagree, ⟨γa, hγa⟩, hγl⟩ := HE
  iexists γA, ci, TM, E, γrn, b, _, γk, τ, γa
  simp only [etcdstart.memberPeerServeRes, Bool.false_eq_true, ↓reduceIte]
  -- (per-type stage B2) the raw stocks framed explicitly (`srvServeStock`)
  isplitr
  rotate_left
  · isplitl [Hstk]
    · iexact Hstk
    iframe
    iframe #
  ipureintro
  exact ⟨hagree, hγa, hau, rfl, ⟨rfl, rfl⟩, rfl, hγl, rfl⟩

/-- `newServerMode.wp_proof` with `bootstrap`'s contract borrowing a frame `R` (2026-11-27): over `NewServer.specAtA`,
the lessor's slot and auth names allocated here (as `NewServer.wp_proofG`, `wp_proofGAt`), `R` passed to `NewServer`
and back. -/
theorem newServerMode.wp_proofF
    (wp_FG : features.NewDefaultServerFeatureGate.spec (GF := GF) (hG := hG))
    (wp_NewServer :
      NewServer.specGAtA (GF := GF) (hG := hG)) :
    newServerMode.specF (GF := GF) (hG := hG) := by
  intro N name peerAddr client token mode retention snapCount catchUp peer cluster lg M iu Uok ps
    bootLog ctxs dir id γ ρ E₀ Φs γn lm R ThB RcB RcN HwbN hvs hrule hboot hblen Hγn1 Hγn2 Hdirok Hdir Hdirps
    HU Hsrt Hpf Hcf HU8 HnL Hmode Hbuq Hdbo
  have Htb := ThreadBoundLe.le (GF := GF) (2 ^ 28)
  have Hrb48 := ReceiptBoundLe.le (GF := GF) (2 ^ 48)
  have HrbN := ReceiptBoundLe.le (GF := GF) (N + 1)
  wp_start as ⟨HR, #Hpkg0, #Hzlg, Htok, #Hpeer, #Hcl, #Hsls, #Hboot, #Hcci, Hmb, #Hnet, Hfresh⟩
  ihave %Hlg := zapLoggerOk_ne_null lg $$ Hzlg
  iunfold bootPremiseF at Hboot
  iunfold memberBoot at Hmb
  icases Hmb with ⟨%Hρ, %Hnsn, Hsp, Hnboot, #Hsrl, #Hidc, #Hpfxi, #Hidk, #HNZ0, #Hpmint, #Hrdctx,
    Hids, Hwtok, Hidx, Hcok, Hrev, Hnk, Hlw, #Hkvinv, Hreg, %γd, %Hsloc, Hsdir⟩
  obtain ⟨hraft, hc0, hch, hlog, hpfx, hΦs, hNx, hslg, hau, hmlt⟩ := Hρ
  -- the imports' package facts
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
  -- (2026-10-27, the server port) the member's storage registry (D19r (B)), its `bootstrap`'s to
  -- join, is the member's names' (`memberBoot`; until then allocated here)
  letI : MemStorReg GF := ⟨γ.reg⟩
  imod ownSlice_persist _ _ _ $$ Hcurls with #Hcurls
  have hblen' : γ.boot.length ≤ 2 ^ 60 := by rw [hboot]; exact hblen
  -- (step 6 of the hubs, 2026-11-03) `NewServer.specG` at auth off, in the member's mode `cmp`; its
  -- mode-indexed rows at `false` are today's (by definition)
  -- (sweep repairs 1, B4) `ETCD_VERIFY` off, from the member's fresh bundle
  icases memberFreshRes_verify _ _ _ $$ Hfresh with ⟨#Hvoff, Hfresh⟩
  -- (lease 7(b) Phase B) the network's peer URLs' protocol, for `NewServer`'s `#Hpao`
  icases memberFreshRes_net _ _ _ $$ Hfresh with ⟨#Hpao, Hfresh⟩
  have wpNS : NewServer.specGAtA (GF := GF) (hG := hG) := wp_NewServer
  -- the lessor's slot and the auth names (unused with auth off), allocated here
  have hAl : ⊢ |={⊤}=> ∃ γl : GName, ⌜γl ∉ ([] : List GName)⌝ ∗
      ghostMapAuth (GF := GF) γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗ lease.lessorSlot γl :=
    lease.lessorSlot_alloc (Gg := hG.goose_globalGS) ⊤ []
  imod hAl with ⟨%γl, -, Hl, Hslot⟩
  have hAa : ⊢ |==> ∃ γa : auth.AuthNames, srvAuthNamesFresh (GF := GF) γa := srvAuthNamesFresh_alloc
  imod hAa with ⟨%γa, Ha⟩
  wp_apply (wpNS _ ⟨[httpURL peerAddr], [httpURL client], M, iu⟩
      γ id ctxs ρ E₀ N Φs γn dir γd lm γl γa R hraft (by rw [hboot]; exact hrule) (fun h => absurd h Hnsn) hc0 hch hlog
      ⟨by simp, by simp [mvcc.rangeLimitMax]⟩
      (by simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
      v3rpc.maxTxnOpsOk_default Hmode hNx Htb Hrb48 HrbN
      hblen' hpfx hΦs ⟨fgp, Hfgp, rfl⟩ Hdirok (peerURLsDir_httpURL dir id peerAddr Hdirok Hdir)
      (etcdURLsFit_httpURL peerAddr Hpf) (etcdURLsFit_httpURL client Hcf) (nameFits_of name HnL)
      -- (2026-11-03, the final whole-`bootOk` review) the raft node's and the transport's slots: the
      -- literal's clock, the directory of the peers
      (raftNode.bootCfg_of _ rfl) (lease.minTTLCfg_of _ rfl rfl rfl hmlt.1 hmlt.2) (by rw [hvs]; exact Hdirps)
      -- auth off: the auth mode's premise holds vacuously
      -- (no-mode N3 m5a) the simple token provider with its TTL, the literal's
      ⟨rfl, by word, by word⟩
      -- (2026-11-04, the lease-expiry plan's Part C) the lease slot, at the mode of `memberBoot`'s
      -- running-server premise (`lease.runCfg`), auth off
      (lease.bootCfg_of_run hslg)
      -- (2026-11-03, the whole-`bootOk` review) `bootstrap`'s configuration conditions, from the
      -- literal, and the write budget
      (bootCfgOk_of _ rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) ⟨rfl, discoveryZero_len, HU8, dirFits_memberDataDir name HnL⟩ HwbN)
    $$ [Ha HR Hl Hslot Htok Hnboot Hids Hwtok Hsp Hidx Hcok Hrev Hnk Hlw Hreg Hsdir Hfresh] as %srv %err ⟨HR, Hres⟩
  · isplitl [Ha]
    · iexact Ha
    isplitl [Hl Hslot]
    · isplitl [Hl]
      · iexact Hl
      iexact Hslot
    iframe
    iframe #
    isplitr
    · rw [hau, Bool.not_false]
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
      ipureintro; exact Hsrt
    isplitl [Hreg]
    · iunfold memStorRegAuth; iexact Hreg
    -- the WAL's slot (`wal.bootRes`), from the member's fresh bundle
    isplitl [Hfresh]
    · iapply memberFreshRes_boot _ _ _ rfl (srvWalDirOf_lit _); iexact Hfresh
    isplitr; · ipureintro; exact ⟨Hγn1, Hγn2⟩
    isplitr; · ipureintro; exact Hsloc
    isplitr; · ipureintro; exact Hbuq
    isplitr; · ipureintro; exact Hdbo
    ipureintro; exact storage.openMmapOk_of_quota_zero _ rfl rfl
  icases Hres with (⟨⟨%Hsn, %Herr⟩, Htok⟩ | ⟨%Herr, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %HE, -, Hstk,
    #Hwb, Hbuilt, Hgap, Hserve, Hsv, Hmon, -, Hrc, #Hnm, Htokp, HServeR, #Hlsrv, #Httl, #Hcca, -, -, Hkeep⟩)
  · -- `NewServer` failed: the error returned
    iapply HΦ; isplitl [HR]; · iexact HR
    ileft; iframe Htok; ipureintro; exact Herr
  subst Herr
  -- what `Start` takes: the built server, the monitors off
  ihave Hsb := isServerBuilt_of_gapM srv γA ci TM E ρ ρ.rd _ γrn b (W64 0) (W64 0) (W64 0) bootKVOn N
    $$ [Hbuilt Hgap]
  · iframe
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
  ihave #Hlr : srvLeaseRd srv E lm $$ []
  · iapply srvLeaseRd_of_srvInv srv E lm true $$ Hlsrv
  -- (the lease-expiry plan's E3 (c) stage 2) the lease-TTL row's raft part, at the peers
  ihave #Httl' : leaseTTLRowR srv ps $$ []
  · rw [← hvs]; iexact Httl
  -- (R2c-5) the data directory, the slot's (the literal's fields)
  icases srvStop.dataDir srv _ E γrn γk (memberDataDir name) rfl (srvWalDirOf_lit _) $$ Hkeep with ⟨#Hddir, Hkeep⟩
  icases srvStop.retention srv _ E γrn γk $$ Hkeep with ⟨#Hret, Hkeep⟩
  -- (#92) the TLS fallback off: the literal leaves `ClientCertAuthEnabled` false
  ihave #Hcca' : srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ false $$ []
  · iExactEq Hcca <;> rfl
  iapply HΦ
  isplitl [HR]; · iexact HR
  iright
  isplitr; · ipureintro; rfl
  iframe Htok Httl' Hddir Hret
  iunfold memberBuilt
  iexists γA, ci, TM, E, γrn, b, _, γk, τ, γa
  simp only [etcdstart.memberPeerServeRes, Bool.false_eq_true, ↓reduceIte]
  -- (per-type stage B2) the raw stocks framed explicitly (`srvServeStock`)
  isplitr
  rotate_left
  · isplitl [Hstk]
    · iexact Hstk
    iframe
    iframe #
  ipureintro
  exact ⟨HE.1, HE.2.1, hau, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩


/-- `newServerMode` at a restart (see the file header): the glue over `NewServer.specR`. -/
theorem newServerMode.wp_proofRestart
    (hne : mvcc.api.names_nonempty.law)
    (wp_FG : features.NewDefaultServerFeatureGate.spec (GF := GF) (hG := hG))
    (wp_NewServerR :
      NewServer.specR (GF := GF) (hG := hG)) :
    newServerMode.specRestart (GF := GF) (hG := hG) := by
  intro N name peerAddr client token mode retention snapCount catchUp peer cluster lg M iu Uok ps
    bootLog ctxs dir id γ ρ γn ThB RcB RcN HwbN hvs hrule hboot hblen Hγn1 Hγn2 Hdirok Hdir Hdirps
    HU Hsrt Hpf Hcf HnL Hret Hbuq Hdbo
  have Htb := ThreadBoundLe.le (GF := GF) (2 ^ 28)
  have Hrb48 := ReceiptBoundLe.le (GF := GF) (2 ^ 48)
  have HrbN := ReceiptBoundLe.le (GF := GF) (N + 1)
  wp_start as ⟨#Hzlg, Htok, #Hpeer, #Hcl, #Hsls, #Hboot, #Hcci, Hrr, #Hnet, #Hrfs, #Hvoff⟩
  ihave %Hlg := zapLoggerOk_ne_null lg $$ Hzlg
  iunfold bootPremiseR at Hboot
  -- the restarted incarnation's names, from the cluster's facts at the stopped ones
  imod (memberRestartFacts_alloc hne γ ρ id) $$ Hrfs with ⟨%ρ', %E₀, %Φs, ⟨%Hρ', -⟩, Hmb⟩
  iunfold memberRestartBoot at Hmb
  icases Hmb with ⟨%Hρ, %Hnsn, #Hsrl, #Hidc, #Hpfxi, #Hidk, #HNZ0, #Hpmint, #Hrdctx, Hids, Hwtok, Hidx, Hcok, Hrev,
    Hnk, Hlw, #Hkvinv⟩
  obtain ⟨hraft, hc0, hch, hlog, hpfx, hΦs, hNx, hslg, hau, hmlt⟩ := Hρ
  -- the stopped member's image, at its witnesses
  -- (lease 7(b) Phase B) the network's peer URLs' protocol, for `NewServer`'s `#Hpao`
  icases memberRestartRes_net _ _ _ _ _ _ $$ Hrr with ⟨#Hpao, Hrr⟩
  ihave Himg := memberRestartRes_boot _ _ _ _ _ $$ Hrr
  iunfold srvDiskImage at Himg
  icases Himg with ⟨%S, %σ, %i, %A, %D, %mb, %Mr, Himg⟩
  -- the imports' package facts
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
  letI : MemStorReg GF := ⟨γ.reg⟩
  imod ownSlice_persist _ _ _ $$ Hcurls with #Hcurls
  have hblen' : γ.boot.length ≤ 2 ^ 60 := by rw [hboot]; exact hblen
  have wpNS : NewServer.specR (GF := GF) (hG := hG) := wp_NewServerR
  -- (no-mode N3 m5a) the auth names, allocated here (the server is built at `.on γa`)
  have hAa : ⊢ |==> ∃ γa : auth.AuthNames, srvAuthNamesFresh (GF := GF) γa := srvAuthNamesFresh_alloc
  imod hAa with ⟨%γa, Ha⟩
  have hlmr : ρ'.rd.kv.lm ≠ .revocable := by
    have h := lease.bootCfg_lm (lease.bootCfg_of_run (on := false) hslg)
    rw [h]; decide
  wp_apply (wpNS _ ⟨[httpURL peerAddr], [httpURL client], M, iu⟩
      γ id ρ' ρ E₀ N Φs γn dir .none S σ i A D mb Mr γa hraft Hρ' (by rw [hboot]; exact hrule) Hnsn hc0 hch
      hau hlmr hlog ⟨by simp, by simp [mvcc.rangeLimitMax]⟩
      (by simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
      v3rpc.maxTxnOpsOk_default (v3compactor.bootCfg_off _ _ _ (by simpa using Hret)) hNx Htb Hrb48 HrbN
      hblen' hpfx hΦs ⟨fgp, Hfgp, rfl⟩ Hdirok (peerURLsDir_httpURL dir id peerAddr Hdirok Hdir)
      (etcdURLsFit_httpURL peerAddr Hpf) (etcdURLsFit_httpURL client Hcf) (nameFits_of name HnL)
      (raftNode.bootCfg_of _ rfl) (lease.minTTLCfg_of _ rfl rfl rfl hmlt.1 hmlt.2) (by rw [hvs]; exact Hdirps)
      -- (no-mode N3 m5a) the simple token provider with its TTL, the literal's
      ⟨rfl, by word, by word⟩
      (lease.bootCfg_of_run hslg)
      (bootCfgOk_of _ rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) rfl (srvWalDirOf_lit _) HwbN)
    $$ [Ha Htok Himg Hids Hwtok Hidx Hcok Hrev Hnk Hlw] as %srv %err Hres
  · isplitl [Ha]
    · iexact Ha
    iframe
    iframe #
    isplitr
    · iapply Hboot
      ipureintro
      refine ⟨?_, HU, hvs, hrule, hboot⟩
      unfold cfgOk; simp [memberDataDir]
    isplitr
    · iunfold bootCfgRO
      isplitr; · iExactEq Hpeer; rfl
      isplitr; · iExactEq Hcurls; rfl
      isplitr; · iExactEq Hcl; rfl
      isplitr; · iexact Hsls
      ipureintro; exact Hsrt
    isplitr; · ipureintro; exact ⟨Hγn1, Hγn2⟩
    isplitr; · ipureintro; exact Hbuq
    isplitr; · ipureintro; exact Hdbo
    ipureintro; exact storage.openMmapOk_of_quota_zero _ rfl rfl
  icases Hres with (⟨⟨%Hsn, %Herr⟩, Htok⟩ | ⟨%Herr, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %at₀,
    %A', %D', %k0, %HE, Hstk, #Hwb, Hbuilt, Hserve, Hsv, Hmon, Hrc, #Hnm, Htokp, HServeR, Hls, #Hcca, -, -, Hkeep⟩)
  · -- `NewServer` failed: the error returned
    iapply HΦ; ileft; iframe Htok; ipureintro; exact Herr
  subst Herr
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
  -- the lessor at the snapshot it recovered of the image's `lease` bucket
  icases Hls with ⟨%recs, %ls, %mt, -, #Hlsrv⟩
  ihave #Hlr : srvLeaseRd srv E .none $$ []
  · iapply srvLeaseRd_of_srvInvAt srv E false _ $$ Hlsrv
  -- the data directory, the slot's (the literal's fields)
  icases srvStop.dataDir srv _ E γrn γk (memberDataDir name) rfl (srvWalDirOf_lit _) $$ Hkeep with ⟨#Hddir, Hkeep⟩
  icases srvStop.retention srv _ E γrn γk $$ Hkeep with ⟨#Hret, Hkeep⟩
  -- (#92) the TLS fallback off: the literal leaves `ClientCertAuthEnabled` false
  ihave #Hcca' : srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ false $$ []
  · iExactEq Hcca <;> rfl
  iapply HΦ
  iright
  isplitr; · ipureintro; rfl
  iframe Htok Hddir Hret
  iexists ρ', E₀
  isplitr; · ipureintro; exact Hρ'
  iunfold memberBuiltR
  iexists γA, ci, TM, E, γrn, b, _, γk, τ, at₀, A', γa, k0
  simp only [etcdstart.memberPeerServeRes, Bool.false_eq_true, ↓reduceIte]
  isplitr
  rotate_left
  · isplitl [Hstk]
    · iexact Hstk
    iframe
    iframe #
  ipureintro
  exact ⟨HE.1, HE.2.1, hau, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩

end proof

end etcdstart
end EtcdGrove
end Perennial
