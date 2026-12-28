/-
**`s.Start()` of a built member** (2026-10-22, D33). Lean-first (no Rocq counterpart).

`wp_Start_built`: `EtcdServer.Start.spec` at the auth slot's `off` (`isServerBuilt_offC`) at what `newServer` returns (`memberBuilt`) and the
thread token: the member started (`memberUp`). `srvServeBuilt`'s two `lgMu` reader slots and
the downgrade monitor's go to `Start`; (per-type stage B2) `NewServer`'s raw stocks
(`srvServeStock`) and the run pool's share of `Start`'s read-loop slots (`srvRunReadStock`) go to
`memberUp`; the dist line's `wp_Start_builtL`/`wp_Start_builtOnL` (and `wp_Start_builtLK`, `MemberBuiltK.lean`) build
the gRPC run pool from them (`srvRunPool_init`) once `Start` returns (#85 S3, 2026-12-05). The step every example's member start took after
`NewServer` (putget's `Main`, putget3's and linkv3p's `startMember`), once; `StartServer` and
`StartMember` use it, with `Start`'s result as a hypothesis.
-/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ExpiryCap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ExpiryRoot

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Defs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.StopKit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MemberLessor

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- See the file header. -/
theorem wp_Start_built (wp_Start : EtcdServer.Start.spec (GF := GF) (hG := hG))
    (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF) (id : w64)
    (N : Nat) (sv : Bool) (HrbN : receiptBound GF ≤ N + 1) (m : lease.Mode := .none)
    (Hrb48 : receiptBound GF ≤ 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        memberBuilt s ρ E₀ lg γn id N sv (m := m) ∗ threadTok }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Start")) (Val #()))
    {{ RET #(); memberUp s ρ E₀ lg γn id m }} := by
  iintro %Φ ⟨#Psrv, Hmb, Htok⟩ HΦ
  iunfold memberBuilt at Hmb
  icases Hmb with ⟨%γA, %ci, %TM, %E, %γrn, %b, %cfg, %γk, %τ, %γa, %HE, Hstk, #Hwb, Hsb, Hserve, Hsv, #Hoff,
    Hlgm, Hrc, #Hnm, Htokp, -, #Hlr, Hkeep, #Hcca⟩
  obtain ⟨hagree, hγa, hau, hcl, hct, hcw, hmto⟩ := HE
  iunfold srvServeBuilt at Hserve
  icases Hserve with ⟨#Hsf, Hbemu, Hlg1, Hlg2⟩
  -- (no-mode N3 m5a) `Start.spec` at the slot's `on γa`: the built part as the slot's row
  have hB := isServerBuiltM_C (GF := GF) γa s γA ci TM E ρ ρ.rd
    (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk)) γrn b
    (W64 0) (W64 0) (W64 0) bootKVOn N (hC := hγa)
  ihave Hsb := hB $$ [Hsb Hkeep]
  · iframe Hsb
    iapply (srvStop.slot_intro (γk := γk)
      (Er := srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk))
      (h := by rfl)) $$ Hkeep
  ihave #HexReady := srvExpiryReady_off s E ρ (fun _ => hau)
  have h' := wp_Start false false s γA ci TM γa E ρ ρ.rd ρ.rd.raft.raft.boot.length
    (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk)) γrn b
    (W64 0) (W64 0) (W64 0) bootKVOn N
  -- (P10) `Start.spec` at the plain mode: the construction premise and the stop right as before
  simp only [isServerBuiltCL_none, srvStopImgL_none, ← srvStopRight_eq_G] at h'
  simp only [Option.isNone_none, Bool.true_and, srvStopReqK, rnWalTokLM, cond_false, Bool.false_eq_true, ↓reduceIte] at h'
  -- the server's member id is the member's (`srvNetMember`'s)
  icases isServerBuiltC_mid (.on γa) s γA ci TM E ρ ρ.rd
    (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk)) γrn b
    (W64 0) (W64 0) (W64 0) bootKVOn N $$ Hsb with ⟨Hsb, #HmidS, -⟩
  ihave #Hnm' := Hnm
  iunfold srvNetMember at Hnm'
  icases Hnm' with ⟨⟨%γdp, #Hpok⟩, -⟩
  iunfold srvProcOk at Hpok
  icases Hpok with ⟨%lp, %cp, %stp, %γrp, -, -, #Hmidp, -⟩
  icombine HmidS Hmidp gives %Hideq
  subst Hideq
  -- (#99 boot2) the hash monitors off: `Start`'s run configuration
  ihave HoffR := srvMonitorsRun_of_off s E ρ.rd $$ Hoff
  wp_apply h' $$ [HoffR Hsb Htok Hlg1 Hlg2 Hsv Hlgm Hrc] as ⟨%γw, #Hreq, #Hrd, ⟨#Hlb, -⟩, Hgo, Hlg3, Hsr, -, Hright⟩
  · iframe; iframe #
    ipureintro; exact ⟨hγa, Hrb48, HrbN, by trivial⟩
  icases srvStartReaders_offM s E ρ.rd $$ Hsr with ⟨Hrslots, Hrun, -⟩
  iapply HΦ
  iunfold memberUp
  iexists E, cfg, γw
  -- (the raw run-pool stocks first, framed explicitly: no bare `iframe` meets their
  -- `srvRevokePoolN`-long lists)
  isplitr
  · ipureintro; exact ⟨hagree, hau, ⟨γa, hγa⟩, hcl, hct, hcw, hmto⟩
  isplitl [Hstk]
  · iexact Hstk
  isplitl [Hrun]
  · iexact Hrun
  iframe Hreq Hrd Hlb
  iframe
  iframe #
  iunfold srvPeerCtl
  iexists τ
  iframe Hnm Htokp

/-- `wp_Start_built` with the lessor at `γl` (F7 step 2): from `memberBuiltL`, `memberUpL`. -/
theorem wp_Start_builtL (wp_Start : EtcdServer.Start.spec (GF := GF) (hG := hG))
    (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF) (id : w64)
    (N : Nat) (sv : Bool) (HrbN : receiptBound GF ≤ N + 1) (m : lease.Mode) (γl : GName)
    (Hrb48 : receiptBound GF ≤ 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        memberBuiltL s ρ E₀ lg γn id N sv m γl ∗ threadTok }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Start")) (Val #()))
    {{ RET #(); memberUpL s ρ E₀ lg γn id m γl }} := by
  iintro %Φ ⟨#Psrv, Hmb, Htok⟩ HΦ
  iunfold memberBuiltL at Hmb
  icases Hmb with ⟨%γA, %ci, %TM, %E, %γrn, %b, %cfg, %γk, %τ, %γa, %HE, Hstk, #Hwb, Hsb, Hserve, Hsv, #Hoff,
    Hlgm, Hrc, #Hnm, Htokp, -, #Hlr, Hkeep, #Hcca⟩
  obtain ⟨hagree, hγa, hau, hcl, hct, hcw, hγl, hmto⟩ := HE
  iunfold srvServeBuilt at Hserve
  icases Hserve with ⟨#Hsf, Hbemu, Hlg1, Hlg2⟩
  -- (no-mode N3 m5a) `Start.spec` at the slot's `on γa`: the built part as the slot's row
  have hB := isServerBuiltM_C (GF := GF) γa s γA ci TM E ρ ρ.rd
    (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk)) γrn b
    (W64 0) (W64 0) (W64 0) bootKVOn N (hC := hγa)
  ihave Hsb := hB $$ [Hsb Hkeep]
  · iframe Hsb
    iapply (srvStop.slot_intro (γk := γk)
      (Er := srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk))
      (h := by rfl)) $$ Hkeep
  ihave #HexReady := srvExpiryReady_off s E ρ (fun _ => hau)
  have h' := wp_Start false false s γA ci TM γa E ρ ρ.rd ρ.rd.raft.raft.boot.length
    (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk)) γrn b
    (W64 0) (W64 0) (W64 0) bootKVOn N
  -- (P10) `Start.spec` at the plain mode: the construction premise and the stop right as before
  simp only [isServerBuiltCL_none, srvStopImgL_none, ← srvStopRight_eq_G] at h'
  simp only [Option.isNone_none, Bool.true_and, srvStopReqK, rnWalTokLM, cond_false, Bool.false_eq_true, ↓reduceIte] at h'
  -- the server's member id is the member's (`srvNetMember`'s)
  icases isServerBuiltC_mid (.on γa) s γA ci TM E ρ ρ.rd
    (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk)) γrn b
    (W64 0) (W64 0) (W64 0) bootKVOn N $$ Hsb with ⟨Hsb, #HmidS, -⟩
  -- (#85 h36) the server's `ClusterVersion()` contract, kept for the peer `/version` route
  icases isServerBuiltC_cv (.on γa) s γA ci TM E ρ ρ.rd
    (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk) (srvTrStopK γk)) γrn b
    (W64 0) (W64 0) (W64 0) bootKVOn N $$ Hsb with ⟨Hsb, #Hcvo⟩
  ihave #Hnm' := Hnm
  iunfold srvNetMember at Hnm'
  icases Hnm' with ⟨⟨%γdp, #Hpok⟩, -⟩
  iunfold srvProcOk at Hpok
  icases Hpok with ⟨%lp, %cp, %stp, %γrp, -, -, #Hmidp, -⟩
  icombine HmidS Hmidp gives %Hideq
  subst Hideq
  -- (#85 S3: an update after `Start` returns, to build the run pool)
  iapply wp_fupd
  -- (#99 boot2) the hash monitors off: `Start`'s run configuration (#99 boot6: without the pool, built below)
  ihave HoffR := srvMonitorsRun_of_off s E ρ.rd $$ Hoff
  wp_apply h' $$ [HoffR Hsb Htok Hlg1 Hlg2 Hsv Hlgm Hrc] as ⟨%γw, #Hreq, #Hrd, ⟨#Hlb, -⟩, Hgo, Hlg3, Hsr, -, Hright⟩
  · iframe; iframe #
    ipureintro; exact ⟨hγa, Hrb48, HrbN, by trivial⟩
  icases srvStartReaders_offM s E ρ.rd $$ Hsr with ⟨Hrslots, Hrun, -⟩
  -- (#85 S3) the gRPC run pool, built from the raw stocks now that `Start` made the read loop's slots
  -- (framed explicitly: no bare `iframe` meets their `srvRevokePoolN`-long lists)
  -- (#102 item 6, 2026-12-27) this member never stops: its right given up
  icases Hright with ⟨%γg, %ddR, Hkit, Hright⟩
  imod srvStopRight_giveUp s γg E _ _ _ _ _ $$ Hright with #Hnv
  ihave Hpool := srvServeOpen_pools s E ρ.rd $$ [Hstk Hrun Hkit]
  · isplitl [Hstk]
    · iexact Hstk
    isplitl [Hrun]
    · iexact Hrun
    iunfold srvServeOpen
    iexists γg
    isplitr
    · iexact Hnv
    · iexact Hkit
  imod Hpool with ⟨#Hrp, #Hvp, #Hrvb⟩
  imodintro
  iapply HΦ
  iunfold memberUpL
  iexists E, cfg, γw
  isplitr
  · ipureintro; exact ⟨hagree, hau, ⟨γa, hγa⟩, hcl, hct, hcw, hγl, hmto⟩
  iframe Hreq Hrd Hlb
  iframe
  iframe #
  iunfold srvPeerCtl
  iexists τ
  iframe Hnm Htokp

/-! ## The auth-on chain with the lessor at `γl` (#50 F7 S2 step 4) -/

/-- **`memberBuiltL` with auth on, at the auth names `γa`** (#50 F7 S2 step 4): `memberBuiltL`'s body with
`E.authMode = .on γa` for `E.authOn = false`, the built part in the mode of the auth slot `AuthC.on γa`
(`isServerBuiltM`, at the boot state `bootKVOn`: the auth-on mode, as
`isServerBuiltM_C` takes it), and what `memberUpOnL` takes besides: the TLS fallback off and the auth store's
`Authenticate` side. `Start` turns it into `memberUpOnL` (`wp_Start_builtOnL`). -/
def memberBuiltOnL (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (N : Nat) (served : Bool) (γa : auth.AuthNames) (m : lease.Mode) (γl : GName) : IProp GF :=
  iprop(∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
      (γrn : RNNames GF) (b : GoInterface) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
      (γk : GName) (τ : SrvTr GF),
    ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧ cfg.Logger' = lg ∧ (cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false ∧ cfg.EnableGRPCGateway' = false) ∧
      cfg.WatchProgressNotifyInterval' = 0 ∧ mvcc.api.mvccLeases E.γ = γl ∧
      -- (no-mode N3 m5a) the deployment's auth setting on (the allocation's `au := true`)
      ρ.rd.kv.au = true ∧
      -- (etcd-grove#98 Serve_dist P2a, 2026-12-19) the configuration's `MaxTxnOps` the default (as `memberBuiltL`)
      cfg.MaxTxnOps' = W64 128⌝ ∗
    srvWatchBuilt s E ∗
    isServerBuiltM s γA ci TM E ρ ρ.rd
      (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk)
        (srvTrStopK γk))
      γrn b (W64 0) (W64 0) (W64 0) bootKVOn N ∗
    srvServeBuilt s E cfg ∗ srvSVRes s E ∗
    -- (#99 boot6, 2026-12-19; until then the raw serving stock and `srvMonitorsOff`) the monitors' run configuration with the gRPC run pool's stocks (`Start.spec`'s at `pool = true`)
    srvMonitorsRun s E ρ.rd true ∗ srvMonitorRes s ∗
    srvReadyCloser s E ∗ srvNetMember γn s id τ ∗ srvTrTok γn τ ∗
    memberPeerServeRes γn τ served ∗
    srvLeaseRd s E m ∗ srvStop.keep s cfg E γrn γk ∗
    □ (srvTLSId s -∗ False) ∗ srvAuthStoreOn s E.authMode E.RD ∗
    -- (etcd-grove#98 Serve_dist P1, 2026-12-19) the token registry (`NewServer_dist`'s post), for `memberUpOnL`
    tokRegistry ρ.rd.raft γa.tok)

/-- **A member started with auth on, with the lessor at `γl`, from its parts** (`memberUpOn_intro`'s, for
`memberUpOnL`): its conjuncts, the views at the slot `AuthC.on γa`'s mode, and the lessor's name; (#85 h36) with the
server's `clusterVersionOk`. -/
theorem memberUpOnL_intro (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc)
    (γn : NetNames GF) (id : w64) (γa : auth.AuthNames) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γw : GName) (m : lease.Mode) (γl : GName) :
    ⌜envAgree E E₀ ∧ E.authMode = .on γa ∧ cfg.Logger' = lg ∧ (cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false ∧ cfg.EnableGRPCGateway' = false) ∧
        cfg.WatchProgressNotifyInterval' = 0 ∧ mvcc.api.mvccLeases E.γ = γl ∧ cfg.MaxTxnOps' = W64 128⌝ ∗
      srvRunPool s E ρ.rd ∗ srvVerPool s E ∗ srvRevokeBuilt s E ∗ clusterVersionOk s ∗
      isServerReqM (AuthC.on γa).isOn s E { ρ with wait := γw } ∗ isServerReadM (AuthC.on γa).isOn s E ρ.rd ∗
      srvAuthLb s E ∗ srvWatchBuilt s E ∗ srvServeFacts s E cfg ∗
      srvGoRes s ∗ srvLgReader s ∗ srvBemuReader s ∗
      ([∗list] _x ∈ List.replicate memberReadN (), srvReadReader s ρ.rd) ∗
      srvPeerCtl γn s id ∗ □ (srvTLSId s -∗ False) ∗ srvAuthStoreOn s E.authMode E.RD ∗
      tokRegistry ρ.rd.raft γa.tok ∗ srvLeaseRd s E m ⊢
    memberUpOnL (GF := GF) s ρ E₀ lg γn id γa m γl := by
  iintro ⟨%HEc, #Hrp, #Hvp, #Hrvb, #Hcvo, #Hreq, #Hrd, #Hlb, #Hwb, #Hsf, Hgo, Hlg3, Hbemu, Hrslots, Hctl, #Htls, #HBF,
    #Hreg, #Hlrd⟩
  iunfold memberUpOnL
  iexists E, cfg, γw
  isplitr; · ipureintro; exact HEc
  iframe Hrp Hvp Hrvb Hcvo Hreq Hrd Hlb Hwb Hsf Htls HBF Hreg Hlrd
  iframe

/-- `wp_Start_builtL` with auth on (#50 F7 S2 step 4): from `memberBuiltOnL`, `memberUpOnL` (`Start` at the auth
slot's `on γa`, as `StartMemberAuth`). (#102 item 6, 2026-12-27) `st`: the caller will stop the member instead of serving
it (`stopUp`), once its readiness gives `srvBootApplied ρ`; its data directory's record is the caller's
(`srvStop.dataDir`). -/
theorem wp_Start_builtOnL (wp_Start : EtcdServer.Start.spec (GF := GF) (hG := hG) (pool := true))
    (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF) (id : w64)
    (N : Nat) (sv : Bool) (HrbN : receiptBound GF ≤ N + 1) (γa : auth.AuthNames) (m : lease.Mode) (γl : GName)
    (Hrb48 : receiptBound GF ≤ 2 ^ 48) (hWR : auth.authStore.WithRoot.specOn (GF := GF) (hG := hG)) (st : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        memberBuiltOnL s ρ E₀ lg γn id N sv γa m γl ∗ srvRootAuth s γa ∗ authExpiryCap true ρ.kv ∗
        (∃ dd : GoString, srvDataDir s dd) ∗ srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗ threadTok }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Start")) (Val #()))
    {{ RET #(); (bif st then stopUp s ρ else memberUpOnL s ρ E₀ lg γn id γa m γl) ∗ srvReadyBoot s ρ }} := by
  iintro %Φ ⟨#Psrv, Hmb, #Hrt, #Hcap, ⟨%ddr, #Hdir⟩, #Hcca, Htok⟩ HΦ
  iunfold memberBuiltOnL at Hmb
  icases Hmb with ⟨%γA, %ci, %TM, %E, %γrn, %b, %cfg, %γk, %τ, %HE, #Hwb, Hsb, Hserve, Hsv, HoffR,
    Hlgm, Hrc, #Hnm, Htokp, -, #Hlr, Hkeep, #Htls, #HBF, #Hreg⟩
  obtain ⟨hagree, hγa, hcl, hct, hcw, hγl, hau, hmto⟩ := HE
  iunfold srvServeBuilt at Hserve
  icases Hserve with ⟨#Hsf, Hbemu, Hlg1, Hlg2⟩
  -- `Start.spec` at the slot's `on γa`: the built part as the slot's row
  have hB := isServerBuiltM_C (GF := GF) γa s γA ci TM E ρ ρ.rd
    (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk)
      (srvTrStopK γk)) γrn b (W64 0) (W64 0) (W64 0) bootKVOn N (hC := hγa)
  ihave Hsb := hB $$ [Hsb Hkeep]
  · iframe Hsb
    iapply (srvStop.slot_intro (γk := γk)
      (Er := srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk)
        (srvTrStopK γk))
      (h := by rfl)) $$ Hkeep
  ihave #HexReady := srvExpiryReady_of_root hWR s E ρ γa hγa $$ []
  · iunfold authExpiryCap at Hcap
    rw [show ρ.kv.au = true from hau]
    iframe Hrt Hcap
    iPkgInit
  have h' := wp_Start false (!st) s γA ci TM γa E ρ ρ.rd ρ.rd.raft.raft.boot.length
    (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk)
      (srvTrStopK γk)) γrn b (W64 0) (W64 0) (W64 0) bootKVOn N
  -- (P10) `Start.spec` at the plain mode: the construction premise and the stop right as before
  simp only [isServerBuiltCL_none, srvStopImgL_none] at h'
  simp only [Option.isNone_none, Bool.true_and, srvStopReqK, rnWalTokLM, cond_false, hau] at h'
  -- the server's member id is the member's (`srvNetMember`'s)
  icases isServerBuiltC_mid (.on γa) s γA ci TM E ρ ρ.rd
    (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk)
      (srvTrStopK γk)) γrn b (W64 0) (W64 0) (W64 0) bootKVOn N $$ Hsb
    with ⟨Hsb, #HmidS, -⟩
  -- (#85 h36) the server's `ClusterVersion()` contract, kept for the peer `/version` route
  icases isServerBuiltC_cv (.on γa) s γA ci TM E ρ ρ.rd
    (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn id (srvTrKey γn γk)
      (srvTrStopK γk)) γrn b (W64 0) (W64 0) (W64 0) bootKVOn N $$ Hsb
    with ⟨Hsb, #Hcvo⟩
  ihave #Hnm' := Hnm
  iunfold srvNetMember at Hnm'
  icases Hnm' with ⟨⟨%γdp, #Hpok⟩, -⟩
  iunfold srvProcOk at Hpok
  icases Hpok with ⟨%lp, %cp, %stp, %γrp, -, -, #Hmidp, -⟩
  icombine HmidS Hmidp gives %Hideq
  subst Hideq
  -- (#85 S3: an update after `Start` returns, to build the run pool)
  iapply wp_fupd
  wp_apply h' $$ [HoffR Hsb Htok Hlg1 Hlg2 Hsv Hlgm Hrc] as ⟨%γw, #Hreq, #Hrd, ⟨#Hlb, #Hrboot⟩, Hgo, Hlg3, Hsr, -, Hright⟩
  · iframe; iframe #
    ipureintro; exact ⟨hγa, Hrb48, HrbN, by trivial⟩
  icases srvStartReaders_onM s E ρ.rd $$ Hsr with ⟨Hrslots, ⟨#Hpools, #Hrvb⟩, -⟩
  imodintro
  iapply HΦ
  iframe Hrboot
  cases st
  rotate_left
  · -- the caller will stop it
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.cond_true]
    icases Hright with ⟨%γg, %dd, -, Hright⟩
    ihave #Hl := srvLeaseRd_lessorRd s E m $$ Hlr
    icases Hl with ⟨#Hl1, #Hl2⟩
    iapply stopUp_intro s ρ E γw γg dd ddr
    rw [show ρ.kv.au = true from hau]
    iframe Hreq Hrd Hlb Hrvb Hpools Hcvo Hl1 Hl2 Hcca Hgo Hlg3 Hdir
    isplitr
    · iintro !> -
      iapply srvRootAuthAt_intro s E.authMode γa hγa
      iexact Hrt
    iexact Hright
  simp only [Bool.not_false, Bool.cond_false]
  ihave ⟨#Hrp, #Hvp⟩ := (srvReqPools_never s E ρ.rd).1 $$ Hpools
  iapply memberUpOnL_intro _ _ _ _ _ _ _ E cfg γw m γl
  simp only [AuthC.isOn]
  isplitr
  rotate_left
  · isplitr
    · iexact Hrp
    isplitr
    · iexact Hvp
    isplitr
    · iexact Hrvb
    isplitr
    · iexact Hcvo
    iframe Hreq Hrd Hlb Hwb Hsf Htls HBF Hreg Hlr
    iframe
    iunfold srvPeerCtl
    iexists τ
    iframe Hnm Htokp
  ipureintro; exact ⟨hagree, hγa, hcl, hct, hcw, hγl, hmto⟩

end proof

end etcdstart
end EtcdGrove
end Perennial
