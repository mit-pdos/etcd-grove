/- Lean-first (no Rocq counterpart).

**The image arm of `Start`: from the restart's built row to the started member** (theorem A, v6 §2.4; member-start
lead 3, 2026-12-12; I-R, I-W, I-B, I-S, I-CU). `builtRFc K cfg …` is the row `builtRF K …`
(`NewServerRestartBuilt.lean`) as ledger 2026-12-12 (a) proposes it, defined here without editing `builtRF`:
`NewServer`'s configuration `cfg` a parameter (no `∃ cfg`), the seam's member fact at raft's restart commit (G1) and
the monitors-off rows (G2). `startB_builtRFc` proves `MainLogger.startB` at it with `K = true` (the facade's start law
(6) at the image arm): `EtcdServer.Start.spec` at the seam's mode `some K.mode`, from the row and the thread token, to
`memberUpLK true …`, the ready channel's receiver share, the member's network entry and its `srvServeSlots`. The same
row serves both paths (the fresh start is its specialization, v6 §2.3); there are no arms in it.

Template: `wp_Start_builtLK` and `MainLogger.startB_builtLK` (`server/MemberBuiltK.lean`, `server/MainLoggerRunB.lean`)
and `start_of_builtRF` (`StartReplayRow.lean`). Defs tier; nothing imports it yet (proposed, ledger 2026-12-12 (a)).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerRestartBuilt
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLoggerRunB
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

section rows
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The restart's built row as ledger 2026-12-12 (a) proposes it** (I-R, I-W, I-B, I-S, I-CU; proposed, not yet
`builtRF`): `builtRF K …`'s rows at `NewServer`'s configuration `cfg` (a parameter: G2's tie to the deployment's
`cfg`), with (G1) the seam's member fact `K.Mem srv ρ.rd γrn.id γrn.commit0` at the actual raft names `γrn` (what
`srvStop.slot_introL` takes, and `run` reads off the slot for `applyAll.specSnapM (some K.mode)`), (G2)
`srvMonitorsOff srv` (`Start.spec`'s monitors-off rows), and the deployment's auth setting off `ρ.rd.kv.au = false`
(`NewServer.specRCore`'s premise, kept as `memberBuiltLK` keeps it). -/
def builtRFc (K : RestartSeam GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (srv : Loc) (ρ : ReqNames)
    (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF) (idm : w64) (lm : lease.Mode) (γl : GName) : IProp GF :=
  iprop(∃ (γa : auth.AuthNames)
      (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
      (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF) (at₀ : w64)
      (A' : List EntryModel) (D' : backend.Data) (i0 : Fs.Ino) (h : WalH GF) (k0 : Nat),
    ⌜cfg.Logger' = lg ∧ envAgree E E₀ ∧ E.authMode = .on γa ∧ mvcc.api.mvccLeases E.γ = γl ∧
      γrn.wal.h = h ∧ K.Mem srv ρ.rd γrn.id γrn.commit0 ∧ ρ.rd.kv.au = false⌝ ∗
    K.Qo γrn ∗ token γrn.wal.stop ∗ K.Qs i0 h ∗
    srvServeStock srv E ∗
    srvWatchBuilt srv E ∗
    srvBuiltRCL (some K.mode) (.on γa) srv γA ci TM E ρ ρ.rd k0
      (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') idm (srvTrKey γn γk) (srvTrStopK γk))
      γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') (2 ^ 48 - 1) (rnWalTokLK γrn (srvRAddr srv)) ∗
    srvServeBuilt srv E cfg ∗
    srvSVRes srv E ∗
    srvMonitorCfg srv cfg ∗ srvMonitorsOff srv ∗
    srvReadyCloser srv E ∗
    srvNetMember γn srv idm τ ∗ srvTrTok γn τ ∗
    srvServeSlots γn τ ∗
    (∃ (recs : List (w64 × w64 × w64)) (ls : List Loc) (mt : w64),
      ⌜backend.bktEnts ((D'.lookup go!"lease").getD ∅) = recs.map lease.leaseRecEnc ∧
        ls.length = recs.length⌝ ∗
      lease.srvInvAt srv E lm (lease.recMap (recs.zip ls), ∅, lease.recTTLs mt recs)) ∗
    srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
    □ srvAuthStoreOn srv E.authMode E.RD ∗
    srvStop.keepL srv cfg E γrn γk K.RD)

end rows

namespace etcd_dist

section start
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]

/-- (I-R, I-W, I-B, I-S, I-CU) **The start law at the restart's built row** (`MainLogger.startB` at `builtRFc`, the
member's keep mode `K = true`): `EtcdServer.Start.spec` at the seam's mode `some K.mode` and the stop image `IL` it
escrows, from `builtRFc K cfg …` and the thread token, gives `memberUpLK true …` (the stop right at `Start`'s escrow
`srvStopImgL IL (some K.mode)`), the ready channel's receiver share, the member's network entry and its
`srvServeSlots`. The configuration's pure facts are the deployment's (`memberUpLK`'s, as `memberBuiltLK` carries
them), the lease mode `.none` (the lessor's row is `builtRF`'s `lease.srvInvAt`, `srvLeaseRd`'s second arm). -/
theorem startB_builtRFc (K : RestartSeam GF) (IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF)
    (wp_Start : EtcdServer.Start.spec (GF := GF) (hG := hG) (some K.mode) IL)
    (Hrb48 : receiptBound GF ≤ 2 ^ 48)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hcfg : cfg.TracerOptions' = slice.nil ∧ cfg.WatchProgressNotifyInterval' = 0 ∧ cfg.MaxTxnOps' = W64 128 ∧
      cfg.ClientCertAuthEnabled' = false)
    (lg : Loc) (γn : NetNames GF) (idm : w64) :
    server.MainLogger.startB (fun srv ρ E₀ γl => builtRFc K cfg srv ρ E₀ lg γn idm .none γl) true lg γn idm .none := by
  obtain ⟨hct, hcw, hmto, hcca⟩ := hcfg
  intro srv ρ E₀ γl
  iintro %Φ ⟨#Psrv, Hb, Htok⟩ HΦ
  iunfold builtRFc at Hb
  icases Hb with ⟨%γa, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %at₀, %A', %D', %i0, %h, %k0, %HE,
    -, -, -, Hstk, #Hwb, Hsb, Hserve, Hsv, Hmc, #Hoff, Hrc, #Hnm, Htr, Hslots, Hlease, #Hcca, -, Hkeep⟩
  obtain ⟨hcl, hagree, hγa, hγl, -, hMem, hau⟩ := HE
  iunfold srvServeBuilt at Hserve
  icases Hserve with ⟨#Hsf, Hbemu, Hlg1, Hlg2⟩
  iunfold srvMonitorCfg at Hmc
  icases Hmc with ⟨-, -, -, Hmres, -⟩
  -- the ready channel's receiver share (`memberBuiltLK_split`'s)
  iunfold srvReadyCloser at Hrc
  icases Hrc with ⟨Hrch, Hrc⟩
  icases srvReadyCh_recv srv $$ Hrch with ⟨Hrch, #Hrr⟩
  -- the stop's slot at the seam's mode, from the keep and G1
  have hslot : srvStop.keepL srv cfg E γrn γk K.RD ⊢ srvStop.slotL (some K.mode) srv E γrn
      (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') idm (srvTrKey γn γk) (srvTrStopK γk)) :=
    srvStop.slot_introL K.mode srv cfg E γrn γk
      (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') idm (srvTrKey γn γk) (srvTrStopK γk)) rfl hMem
  ihave Hslot := hslot $$ Hkeep
  ihave Hsb : isServerBuiltCL (some K.mode) (.on γa) srv γA ci TM E ρ ρ.rd k0
      (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') idm (srvTrKey γn γk) (srvTrStopK γk))
      γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') (2 ^ 48 - 1) (rnWalTokLM true γrn (srvRAddr srv))
      $$ [Hsb Hslot]
  · iunfold isServerBuiltCL
    simp only [rnWalTokLM, Bool.cond_true]
    iframe Hsb Hslot
  -- (#85 h36) the server's `ClusterVersion()` contract
  icases isServerBuiltCL_cv (some K.mode) (.on γa) srv γA ci TM E ρ ρ.rd
    (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') idm (srvTrKey γn γk) (srvTrStopK γk))
    γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') (2 ^ 48 - 1) (rnWalTokLM true γrn (srvRAddr srv))
    $$ Hsb with ⟨Hsb, #Hcvo⟩
  have h' := wp_Start true srv γA ci TM γa E ρ ρ.rd k0
    (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') idm (srvTrKey γn γk) (srvTrStopK γk))
    γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') (2 ^ 48 - 1)
  iapply wp_fupd
  wp_apply h' $$ [Hsb Htok Hlg1 Hlg2 Hsv Hmres Hrch Hrc]
    as ⟨%γw, #Hreq, #Hrd, #Hlb, Hgo, Hlg3, Hsr, -, %dd, Hright⟩
  · try iframe Psrv
    isplitr
    · ipureintro; exact ⟨hγa, Hrb48, by omega, rfl⟩
    iframe Hsb Htok Hlg1 Hlg2 Hsv Hoff Hmres
    iunfold srvReadyCloser
    iframe Hrch Hrc
  iunfold srvStartReaders at Hsr
  icases Hsr with ⟨Hsr, -⟩
  icases srvStartReaders_split srv ρ.rd $$ Hsr with ⟨Hrslots, Hrun⟩
  -- (#85 S3) the gRPC run pool from the raw stocks and the read loop's slots
  ihave Hpool := srvRunPool_init srv E ρ.rd ⊤ $$ [Hstk Hrun]
  · isplitl [Hstk]
    · iexact Hstk
    iexact Hrun
  imod Hpool with ⟨#Hrp, #Hrvb⟩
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
  ihave #Hcca' : srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ false $$ []
  · rw [← hcca]; iexact Hcca
  imodintro
  iapply HΦ
  isplitl [Hrp Hrvb Hcvo Hreq Hrd Hlb Hgo Hlg3 Hrslots Hwb Hsf Hbemu Hnm Htr Hlr Hright Hcca']
  · iunfold memberUpLK
    iexists E, cfg, γw
    isplitr
    · ipureintro; exact ⟨hagree, hau, ⟨γa, hγa⟩, hcl, hct, hcw, hγl, hmto⟩
    iframe Hrp Hrvb Hcvo Hreq Hrd Hlb Hgo Hlg3 Hrslots Hwb Hsf Hbemu Hlr Hcca'
    isplitl [Htr]
    · iunfold srvPeerCtl
      iexists τ
      iframe Hnm Htr
    iexists dd, γrn.wal.stop
    simp only [Bool.cond_true]
    iexists _
    iexact Hright
  isplitr
  · iexact Hrr
  iexists τ
  iframe Hnm Hslots

/-- **The deployment's configuration facts the start law reads** (I-CU; `memberUpLK`'s, as `memberBuiltLK` carries
them): no tracer, no watch progress notifications, the transaction bound, client certificates off. -/
def startCfgOk (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  cfg.TracerOptions' = slice.nil ∧ cfg.WatchProgressNotifyInterval' = 0 ∧ cfg.MaxTxnOps' = W64 128 ∧
    cfg.ClientCertAuthEnabled' = false

/-- (I-R, I-W, I-B, I-S, I-CU) **The start law at the restart's row, at the crash-mode `Start` the facade hands**
(ledger 2026-12-12 (b)): `startB_builtRFc` with `Start.spec (some K.mode) srvStopLeft` from `wpL` at the mode's facts. -/
theorem startB_builtRFc_of (K : RestartSeam GF)
    (wpL : ∀ ℓ : SrvLent GF, SrvLent.startOk (hG := hG) ℓ →
      EtcdServer.Start.spec (GF := GF) (hG := hG) (some ℓ) srvStopLeft)
    (hok : SrvLent.startOk (hG := hG) K.mode)
    (Hrb48 : receiptBound GF ≤ 2 ^ 48)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hcfg : startCfgOk cfg)
    (lg : Loc) (γn : NetNames GF) (idm : w64) :
    server.MainLogger.startB (fun srv ρ E₀ γl => builtRFc K cfg srv ρ E₀ lg γn idm .none γl) true lg γn idm .none :=
  startB_builtRFc K srvStopLeft (wpL K.mode hok) Hrb48 cfg hcfg lg γn idm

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

/-- **`R.BuiltR`'s realization at the seams `KS`, at the row of ledger 2026-12-12 (a)** (I-R, I-W, I-B, I-S, I-CU;
`builtRE`'s with `builtRFc`): at some names of the stores and `NewServer`'s configuration `cfg`, the deployment's
configuration facts (`startCfgOk`) and the facts of the seam's crash mode that `Start` at it reads
(`SrvLent.startOk`), then the row `builtRFc`. -/
def builtREc (KS : RestartSeams GF) (L : GooseLocalGS GF) (srv : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc)
    (γn : NetNames GF) (idm : w64) (lm : lease.Mode) (γl : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iprop(∃ (γw γd γf : GName) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig),
    ⌜startCfgOk cfg ∧ SrvLent.startOk (KS L γw γd γf).mode⌝ ∗
    builtRFc (KS L γw γd γf) cfg srv ρ E₀ lg γn idm lm γl)

/-- (I-R, I-W, I-B, I-S, I-CU) **The start law (6) at an image, for a realization whose `BuiltR` is `builtREc KS`**
(the facade's `start.law` at `ds = .image x`, ledger 2026-12-12 (b)): from the crash-mode `Start` at every mode with
its facts, `startB_builtRFc_of` at the names and configuration the row binds. -/
theorem start_image_of_Ec (R : ImgR GF) (KS : RestartSeams GF)
    (hR : ∀ L srv ρ E₀ lg γn idm lm γl, R.BuiltR L srv ρ E₀ lg γn idm lm γl = builtREc KS L srv ρ E₀ lg γn idm lm γl)
    (L : GooseLocalGS GF) (γm : GName) (x : _) (lg : Loc) (γn : NetNames GF) (idm : w64) :
    letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
    (∀ ℓ : SrvLent GF, SrvLent.startOk (hG := hG) ℓ →
      EtcdServer.Start.spec (GF := GF) (hG := hG) (some ℓ) srvStopLeft) →
    receiptBound GF ≤ 2 ^ 48 →
    server.MainLogger.startB (hG := hG)
      (fun srv ρ E₀ γl => (ImgR.IB R).built γm L (.image x) srv ρ E₀ lg γn idm .none γl) true lg γn idm .none := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  intro wpL Hrb48 srv ρ E₀ γl
  iintro %Φ ⟨#Hpkg, Hb, Htok⟩ HΦ
  simp only [Robust.MemberDiskI.built, ImgR.IB, builtI]
  rw [hR]
  iunfold builtREc at Hb
  icases Hb with ⟨%γw, %γd, %γf, %cfg, %Hok, Hb⟩
  iapply (startB_builtRFc_of (KS L γw γd γf) wpL Hok.2 Hrb48 cfg Hok.1 lg γn idm srv ρ E₀ γl) $$ [Hb Htok] HΦ
  iframe Hpkg Hb Htok

end laws

end Skel

end etcd_dist

end EtcdGrove
end Perennial
