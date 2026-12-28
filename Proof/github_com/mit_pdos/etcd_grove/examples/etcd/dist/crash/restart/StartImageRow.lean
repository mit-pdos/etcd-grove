/- Lean-first (no Rocq counterpart).

**The image arm of `Start`: from the restart's built row to the started member** (theorem A, v6 §2.4; member-start
leads 3 and 6, 2026-12-12; I-R, I-W, I-B, I-S, I-CU). `startB_builtRF` proves `MainLogger.startBAt false` (any `stop`, 2026-12-24) at the restart's built
row `builtRF K cfg …` (`NewServerRestartBuilt.lean`, ledger 2026-12-12 (a): the start mode at the server and raft's
restart commit `K.modeAt srv γrn.commit0`, the seam's member fact there (G1), the monitors-off rows (G2)) with
`K = true` (the facade's start law (6) at the image arm): `EtcdServer.Start.spec` at that mode, from the row and the
thread token, to `memberUpAt`, the ready channel's receiver share, the member's network entry and its
`srvServeSlots`. The same row serves both paths (the fresh start is its specialization, v6 §2.3); there are no arms
in it.

Template: `wp_Start_builtLK` and `MainLogger.startB_builtLK` (`server/MemberBuiltK.lean`, `server/MainLoggerRunB.lean`)
Defs tier; nothing imports it yet (the facade's start law takes it at the integration).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerRestartBuilt
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLoggerRunB
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberStop
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Start
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLentOk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopCrash

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart


namespace etcd_dist

section start
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]

/-- (I-R, I-W, I-B, I-S, I-CU) **The start law at the restart's built row** (`MainLogger.startB` at `builtRF`, the
member's keep mode `K = true`): `EtcdServer.Start.spec` at the seam's mode at every server and restart commit
(`K.modeAt s c0`) and the stop image `IL` it escrows, from `builtRF K cfg …` and the thread token, gives
`memberUpAt` (the stop right at `Start`'s escrow `srvStopImgL IL (some (K.modeAt srv γrn.commit0))`), the ready
channel's receiver share, the member's network entry and its `srvServeSlots`. The configuration's pure facts are the
deployment's (`startCfgOk`), the lease mode `.none` (the lessor's row is `builtRF`'s `lease.srvInvAt`, `srvLeaseRd`'s
second arm). The mode is the seam's at the ticket seam `T γA` (`(K.withTickets (T γA)).modeAt`, `builtRE`'s `T`, ledger
2026-12-14 "The restart built row binds its ticket seam"; `T := fun _ => K` is `K.modeAt`). -/
theorem startB_builtRF (K : RestartSeam GF) (IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF)
    {links : ReadNames → Nat → GName → TLink GF}
    {prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF}
    {qo : Option Qp} {T : ApplyNames → RestartSeam GF}
    (wp_Start : ∀ (γA : ApplyNames) (s : Loc) (c0 : Nat), EtcdServer.Start.spec (GF := GF) (hG := hG)
      (some ((K.withTickets (T γA)).modeAt s c0)) IL links prs qo true)
    (Hrb48 : receiptBound GF ≤ 2 ^ 48)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hcfg : startCfgOk cfg)
    (lg : Loc) (γn : NetNames GF) (idm : w64) {stop : Bool} :
    server.MainLogger.startBAt false (fun srv ρ E₀ γl => builtRF K cfg srv ρ E₀ lg γn idm .none γl links prs qo
      (fun γA => (K.withTickets (T γA)).modeAt)) true lg γn idm .none (wt := false) (stop := stop) := by
  obtain ⟨hct, hcw, hmto, hcca, hwd⟩ := hcfg
  intro srv ρ E₀ γl
  iintro %Φ ⟨#Psrv, Hb, Htok⟩ HΦ
  iunfold builtRF at Hb
  icases Hb with ⟨%γa, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %at₀, %A', %D', %i0, %h, %k0, %HE,
    -, -, #Hwb, Hsb, Hserve, Hsv, Hmc, HoffR, Hrc, #Hnm, Htr, Hslots, Hlease, #Hcca, -, Hkeep⟩
  obtain ⟨hcl, hagree, hγa, hγl, -, hMem, hau⟩ := HE
  iunfold srvServeBuilt at Hserve
  icases Hserve with ⟨#Hsf, Hbemu, Hlg1, Hlg2⟩
  iunfold srvMonitorCfg at Hmc
  icases Hmc with ⟨-, -, -, Hmres, -⟩
  -- the ready channel's receiver share (`memberBuiltLK_split`'s)
  iunfold srvReadyCloser at Hrc
  icases Hrc with ⟨Hrch, Hrc⟩
  icases srvReadyCh_recv srv $$ Hrch with ⟨Hrch, #Hrr⟩
  -- the stop's slot at the seam's mode at the server and raft's restart commit, from the keep and G1
  have hslot : srvStop.keepL srv cfg E γrn γk K.RD ⊢ srvStop.slotL (some ((K.withTickets (T γA)).modeAt srv γrn.commit0)) srv E γrn
      (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') idm (srvTrKey γn γk) (srvTrStopK γk) true) :=
    srvStop.slot_introL ((K.withTickets (T γA)).modeAt srv γrn.commit0) srv cfg E γrn γk
      (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') idm (srvTrKey γn γk) (srvTrStopK γk) true) rfl rfl ⟨rfl, rfl, hMem⟩
  icases server.keepL_dataDir srv cfg E γrn γk K.RD hwd $$ Hkeep with ⟨#Hdir, Hkeep⟩
  ihave Hslot := hslot $$ Hkeep
  ihave Hsb : isServerBuiltCL (some ((K.withTickets (T γA)).modeAt srv γrn.commit0)) (.on γa) srv γA ci TM E ρ ρ.rd k0
      (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') idm (srvTrKey γn γk) (srvTrStopK γk) true)
      γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') (2 ^ 48 - 1) (rnWalTokLM true γrn (srvRAddr srv))
      (links ρ.rd k0 ρ.lw) (prs ρ.rd k0 γA.ph.ls) qo
      $$ [Hsb Hslot]
  · iunfold isServerBuiltCL
    simp only [rnWalTokLM, Bool.cond_true]
    iframe Hsb Hslot
  -- (#85 h36) the server's `ClusterVersion()` contract
  icases isServerBuiltCL_cv (some ((K.withTickets (T γA)).modeAt srv γrn.commit0)) (.on γa) srv γA ci TM E ρ ρ.rd
    (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') idm (srvTrKey γn γk) (srvTrStopK γk) true)
    γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') (2 ^ 48 - 1) (rnWalTokLM true γrn (srvRAddr srv))
    (links ρ.rd k0 ρ.lw) (prs ρ.rd k0 γA.ph.ls) qo
    $$ Hsb with ⟨Hsb, #Hcvo⟩
  ihave #HexReady := srvExpiryReady_off srv E ρ (fun _ => hau)
  have h' := wp_Start γA srv γrn.commit0 true (!stop) srv γA ci TM γa E ρ ρ.rd k0
    (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') idm (srvTrKey γn γk) (srvTrStopK γk) true)
    γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') (2 ^ 48 - 1)
  simp only [Option.isNone_some, Bool.false_and] at h'
  iapply wp_fupd
  -- (#99 walx, 2026-12-19) the row's run configuration with the pool (`srvMonitorsRun … true`: the serving stock and
  -- the checks' resources), `Start`'s as is
  wp_apply h' $$ [HoffR Hsb Htok Hlg1 Hlg2 Hsv Hmres Hrch Hrc]
    as ⟨%γw, #Hreq, #Hrd, ⟨#Hlb, #Hrboot⟩, Hgo, Hlg3, Hsr, -, Hright⟩
  · try iframe Psrv
    isplitr
    · ipureintro; exact ⟨hγa, Hrb48, by omega, trivial⟩
    iframe HexReady Hsb Htok Hlg1 Hlg2 Hsv HoffR Hmres
    iunfold srvReadyCloser
    iframe Hrch Hrc
  icases srvStartReaders_onM srv E ρ.rd $$ Hsr with ⟨Hrslots, ⟨#Hpools, #Hrvb⟩, -⟩
  -- the lessor's row at the lease mode `.none`: `srvLeaseRd`'s second arm
  ihave Hlr : srvLeaseRd srv E .none $$ [Hlease]
  · icases Hlease with ⟨%recs, %ls, %mt, -, Hinv⟩
    iunfold srvLeaseRd
    iexists true
    iright
    isplitr
    · ipureintro; rfl
    iexists _
    iexact Hinv
  ihave Hlr : server.memberLeaseReady srv E ρ.rd .none $$ [Hlr]
  · simp only [server.memberLeaseReady, server.memberLeaseAt, reduceCtorEq, ↓reduceIte]; iexact Hlr
  ihave #Hcca' : srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ false $$ []
  · rw [← hcca]; iexact Hcca
  imodintro
  iapply HΦ
  isplitl [Hpools Hrvb Hcvo Hreq Hrd Hlb Hgo Hlg3 Hrslots Hwb Hsf Hbemu Hnm Htr Hlr Hright Hcca']
  · iunfold server.memberUpAt
    iexists E, cfg, γw
    isplitr
    · ipureintro; exact ⟨hagree, hau, ⟨γa, hγa⟩, hcl, hct, hcw, hγl, hmto⟩
    simp only [Bool.cond_false, eq_self, not_true_eq_false, ne_eq, decide_false]
    iframe Hpools Hrvb Hcvo Hreq Hrd Hlb Hgo Hlg3 Hrslots Hwb Hsf Hbemu Hlr Hcca'
    isplitl [Htr]
    · iunfold srvPeerCtl
      iexists τ
      iframe Hnm Htr
    ihave Hr := server.memberStopRow_of srv ρ E idm (fun dd w => srvStopReqK false srv E ρ dd w) stop
      cfg.DataDir' γrn.wal.stop (fun dd => srvStopImgL IL (some ((K.withTickets (T γA)).modeAt srv γrn.commit0)) ρ γrn dd) $$ [Hright]
    · iframe Hdir
      iExactEq Hright; rfl
    iExactEq Hr; rfl
  isplitr
  · iframe Hrr Hrboot
  iexists τ
  iframe Hnm Hslots

/-- (I-R, I-W, I-B, I-S, I-CU) **The start law at the restart's row, at the crash-mode `Start` the facade hands**
(ledger 2026-12-12 (b)): `startB_builtRF` with `Start.spec (some (K.modeAt s c0)) srvStopLeft` from `wpL` at the
mode's facts, at every server and restart commit. -/
theorem startB_builtRF_of (K : RestartSeam GF)
    (wpL : ∀ ℓ : SrvLent GF, SrvLent.startOk (hG := hG) ℓ →
      EtcdServer.Start.spec (GF := GF) (hG := hG) (some ℓ) srvStopLeft (pool := true))
    (hok : ∀ (s : Loc) (c0 : Nat), SrvLent.startOk (hG := hG) (K.modeAt s c0))
    (Hrb48 : receiptBound GF ≤ 2 ^ 48)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hcfg : startCfgOk cfg)
    (lg : Loc) (γn : NetNames GF) (idm : w64) :
    server.MainLogger.startBAt false (fun srv ρ E₀ γl => builtRF K cfg srv ρ E₀ lg γn idm .none γl) true lg γn idm .none
      (wt := false) :=
  startB_builtRF K srvStopLeft (links := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs := fun _ _ _ _ => iprop(True)) (qo := none) (T := fun _ => K)
    (fun _ s c0 => wpL (K.modeAt s c0) (hok s c0)) Hrb48 cfg hcfg lg γn idm

end start

namespace Skel

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]

/-- (I-R, I-W, I-B, I-S, I-CU, I-F) **The start law (6) at every disk state, for a realization whose `BuiltR` is
`builtRE KS`** (the facade's `start.law`, ledger 2026-12-12 (b); at a first start too since the facade's row is one,
2026-12-12). The row supplies `startB_builtRF` with the chosen link selector and the startup proof at that selector. -/
theorem start_of_E (R : ImgR GF) (KS : RestartSeams GF)
    (hR : ∀ L srv ρ E₀ lg γn idm lm γl, R.BuiltR L srv ρ E₀ lg γn idm lm γl = builtRE KS L srv ρ E₀ lg γn idm lm γl)
    (L : GooseLocalGS GF) (γm : GName) (ds : Robust.MemberDur) (lg : Loc) (γn : NetNames GF) (idm : w64) {stop : Bool} :
    letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
    receiptBound GF ≤ 2 ^ 48 →
    server.MainLogger.startBAt (hG := hG) false
      (fun srv ρ E₀ γl => (ImgR.IB R).built γm L ds srv ρ E₀ lg γn idm .none γl) true lg γn idm .none
      (wt := false) (stop := stop) := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  intro Hrb48 srv ρ E₀ γl
  iintro %Φ ⟨#Hpkg, Hb, Htok⟩ HΦ
  simp only [Robust.MemberDiskI.built, ImgR.IB, builtI]
  rw [hR]
  iunfold builtRE at Hb
  icases Hb with ⟨%γw, %γd, %γf, %cfg, %links, %prs, %qo, %T, %Inst, %Hok, %Hstart, Hb⟩
  iapply (startB_builtRF (KS L γw γd γf) srvStopLeft (links := links) (prs := prs) (qo := qo) (T := T) Hstart Hrb48 cfg Hok.1 lg γn idm
    srv ρ E₀ γl) $$ [Hb Htok] HΦ
  iframe Hpkg Hb Htok

end laws

end Skel

end etcd_dist

end EtcdGrove
end Perennial
