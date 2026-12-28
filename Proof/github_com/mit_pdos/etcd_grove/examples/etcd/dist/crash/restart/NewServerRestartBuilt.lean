/- Lean-first (no Rocq counterpart).

**The crash-aware built member of a restart** (theorem A M2, restart walk G3 piece 6, zeldovich-proving-3, 2026-12-11;
I-R, I-W, I-B, I-S, I-CU): `builtRF K`, `NewServer.specRCore`'s success rows (`NewServerRestartCoreSpec.lean`) at a
restart's seam `K : RestartSeam` (`NewServerRestartCoreDefs.lean`) and `NewServer`'s configuration `cfg`, with
`NewServer`'s own outputs (the applied log reached, the names it allocates) quantified; as ledger 2026-12-12 (a) states
it: the start mode at the server and raft's restart commit (`K.modeAt srv γrn.commit0`), the seam's member fact there
(G1), the monitors-off rows (G2) and the deployment's auth setting. It is `ImgR.BuiltR`'s realization at the member (the
facade's `.image` arm of `builtI`, ledger 2026-12-11, decision OK (E, #92)), as `builtCF` (`skel/Specs/
NewServerFreshBuilt.lean`) was `ImgR.BuiltC`'s at a first start until 2026-12-12, when the facade's row became one; `builtR.law` says the realization is it. Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerRestartCoreSpec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLentOk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvMonitors
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopCrash
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Start

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section rows
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The crash-aware built member of a restart** (I-R, I-W, I-B, I-S, I-CU; `ImgR.BuiltR`'s realization, restart walk
piece 6; ledger 2026-12-12 (a)): what `NewServer`'s constructors build at a restart whose stores are crash-aware
(`etcdserver/server.go` `NewServer`, before `Start`; `NewServer.specRCore`'s success rows but the thread token), at
`NewServer`'s configuration `cfg` with the run's logger `lg`, at the seam `K`'s start mode at the server and raft's
restart commit `K.modeAt srv γrn.commit0` (the data store's rows, I-B, I-S) and its raft output `K.Qo` (I-R, I-W) and
the facts' rest `K.Qs` (I-CU) (the stop's WAL token `γrn.wal.stop` dropped 2026-12-12, coordinator on Start lead 7's
point (v): nothing reads it): the built part `srvBuiltRCL` at the applied log `A'` reached and
the member's `2 ^ 48 - 1` receipts, the serve, monitor, network and lease rows, and the stop's keep at the mode's
directory row `K.RD`; with (G1) the seam's member fact `K.Mem srv ρ.rd γrn.id γrn.commit0` (what
`srvStop.slot_introL` takes, and `run` reads off the slot for `applyAll.specSnapM`), (G2) `srvMonitorsOff srv`
(`Start.spec`'s monitors-off rows), and the deployment's auth setting off `ρ.rd.kv.au = false`. One row, no arms. -/
def builtRF (K : RestartSeam GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (srv : Loc) (ρ : ReqNames)
    (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF) (idm : w64) (lm : lease.Mode) (γl : GName)
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    (mode : ApplyNames → Loc → Nat → SrvLent GF := fun _ => K.modeAt) : IProp GF :=
  iprop(∃ (γa : auth.AuthNames)
      (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
      (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF) (at₀ : w64)
      (A' : List EntryModel) (D' : backend.Data) (i0 : Fs.Ino) (h : WalH GF) (k0 : Nat),
    ⌜cfg.Logger' = lg ∧ envAgree E E₀ ∧ E.authMode = .on γa ∧ mvcc.api.mvccLeases E.γ = γl ∧
      γrn.wal.h = h ∧ K.Mem srv ρ.rd γrn.id γrn.commit0 ∧ ρ.rd.kv.au = false⌝ ∗
    K.Qo γrn ∗ K.Qs i0 h ∗
    srvWatchBuilt srv E ∗
    srvBuiltRCL (some (mode γA srv γrn.commit0)) (.on γa) srv γA ci TM E ρ ρ.rd k0
      (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') idm (srvTrKey γn γk) (srvTrStopK γk) true)
      γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') (2 ^ 48 - 1) (rnWalTokLK γrn (srvRAddr srv))
      (links ρ.rd k0 ρ.lw) (prs ρ.rd k0 γA.ph.ls) qo ∗
    srvServeBuilt srv E cfg ∗
    srvSVRes srv E ∗
    srvMonitorCfg srv cfg ∗
    -- (#99 walx, 2026-12-19) the monitors' run configuration with the pool (`Start` builds the gRPC run pool from
    -- the serving stock inside it; until then `srvServeStock srv E` beside `srvMonitorsOff srv`)
    srvMonitorsRun srv E ρ.rd true ∗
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

/-- **The deployment's configuration facts the start law reads** (I-CU; as `memberBuiltLK` carries
them): no tracer, no watch progress notifications, the transaction bound, client certificates off,
and (#102 item 6, 2026-12-24) the WAL directory its data directory's (a stop request's `srvDataDir`). -/
def startCfgOk (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  (cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false ∧ cfg.EnableGRPCGateway' = false) ∧ cfg.WatchProgressNotifyInterval' = 0 ∧ cfg.MaxTxnOps' = W64 128 ∧
    cfg.ClientCertAuthEnabled' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'

end rows

namespace etcd_dist
namespace Skel

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable (R : ImgR GF)

/-- (I-S, I-B; ledger "W02 selected member guarantee: the install obligation as a parameter") **The install obligation
of the store at a ticket mode**, per generation and store names: what `SrvLent.memOkSI` asks of the store beyond its
equations and take, and what the crash arm of `applySnapshot` receives (`specSnapM`'s `Inst`). The ordinary member's is
the store's static install law (`selInstG`); the selected owner's the store's identity at the open's apply names (its
install, which changes the ticket, is paid by the snapshot arm). -/
abbrev SelInstG : Type 1 := GooseLocalGS GF → GName → GName → GName → SrvStore GF → Prop

/-- `SelInstG` per apply names. -/
abbrev SelInst : Type 1 := ApplyNames → SelInstG (GF := GF)

/-- The ordinary install obligation: the store's static install law. -/
abbrev selInstG : SelInstG (GF := GF) :=
  fun L _ _ _ => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩; SrvStore.install.law

/-- `selInstG` at every apply names. -/
abbrev selInstDef : SelInst (GF := GF) := fun _ => selInstG

/-- (restart walk piece 6; I-R, I-W, I-B, I-S, I-CU) **`R.BuiltR` is `builtRF` at the member's restart seam**
`KS L γw γd γf` (the seam the member's walk and stores give at the generation `L` and the stores' names `γw γd γf`
that `codeImg` binds) at `NewServer`'s configuration `cfg`, with the deployment's configuration facts (`startCfgOk`)
and the facts of the seam's crash mode at every server and restart commit that `Start` at it reads (`SrvLent.startOk`,
ledger 2026-12-12 (a)/(b)), at the generation's heap `⟨G, atCtx L⟩`, **for every choice of the names** (coordinator
2026-12-11). -/
abbrev builtR.law (KS : RestartSeams GF) : Prop :=
  ∀ (L : GooseLocalGS GF) (γw γd γf : GName) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    srv ρ E₀ lg γn idm lm γl,
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    ⌜startCfgOk cfg ∧ ∀ (s : Loc) (c0 : Nat), SrvLent.startOk ((KS L γw γd γf).modeAt s c0)⌝ ∗
      builtRF (KS L γw γd γf) cfg srv ρ E₀ lg γn idm lm γl ⊢ R.BuiltR L srv ρ E₀ lg γn idm lm γl

/-- I-L, I-B. Construct the member with the startup proof for the exact `(links, prs, qo)`
triple used by its apply invariant and `applyThreadOpt`, for every mode the seam can choose. -/
abbrev builtR.selLinkLaw (KS : RestartSeams GF) (I : SelInstG (GF := GF) := selInstG) : Prop :=
  ∀ (L : GooseLocalGS GF) (γw γd γf : GName) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    srv ρ E₀ lg γn idm lm γl
    (links : ReadNames → Nat → GName → TLink GF)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF)
    (qo : Option Qp),
    letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    ⌜startCfgOk cfg ∧ ∀ (s : Loc) (c0 : Nat), SrvLent.startOkI (I L γw γd γf) ((KS L γw γd γf).modeAt s c0)⌝ ∗
      ⌜∀ (s : Loc) (c0 : Nat), EtcdServer.Start.spec (GF := GF) (hG := hG)
        (some ((KS L γw γd γf).modeAt s c0)) srvStopLeft links prs qo true⌝ ∗
      builtRF (KS L γw γd γf) cfg srv ρ E₀ lg γn idm lm γl links prs qo ⊢ R.BuiltR L srv ρ E₀ lg γn idm lm γl

/-- I-L. Construct the member with the startup proof for exactly the
selector used by its apply invariant, for every mode the seam can choose. -/
abbrev builtR.linkLaw (KS : RestartSeams GF) : Prop :=
  ∀ (L : GooseLocalGS GF) (γw γd γf : GName) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    srv ρ E₀ lg γn idm lm γl (links : ReadNames → Nat → GName → TLink GF),
    letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    ⌜startCfgOk cfg ∧ ∀ (s : Loc) (c0 : Nat), SrvLent.startOk ((KS L γw γd γf).modeAt s c0)⌝ ∗
      ⌜∀ (s : Loc) (c0 : Nat), EtcdServer.Start.spec (GF := GF) (hG := hG)
        (some ((KS L γw γd γf).modeAt s c0)) srvStopLeft links (pool := true)⌝ ∗
      builtRF (KS L γw γd γf) cfg srv ρ E₀ lg γn idm lm γl links ⊢ R.BuiltR L srv ρ E₀ lg γn idm lm γl

/-- I-R, I-W, I-B, I-S, I-CU, I-L. The member binds the names and
configuration of its stores, the `(links, prs, qo)` triple shared by `builtRF` and `Start`, and the ticket seam `T`
its backend open chose (ledger 2026-12-14 "The restart built row binds its ticket seam"): `startOk`, `Start` and
`builtRF` are all at the mode `((KS L γw γd γf).withTickets (T γA)).modeAt`, whose rows but the ticket are the seam's. -/
def builtRE (KS : RestartSeams GF) (L : GooseLocalGS GF) (srv : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc)
    (γn : NetNames GF) (idm : w64) (lm : lease.Mode) (γl : GName) : IProp GF :=
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iprop(∃ (γw γd γf : GName) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
      (links : ReadNames → Nat → GName → TLink GF)
      (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF)
      (qo : Option Qp) (T : ApplyNames → RestartSeam GF) (I : ApplyNames → SrvStore GF → Prop),
    -- (ledger "W02 selected member guarantee: the install obligation as a parameter") the ticket seam's install
    -- obligation `I` (the store's static install law, or the selected store's identity)
    ⌜startCfgOk cfg ∧ ∀ (γA : ApplyNames) (s : Loc) (c0 : Nat),
      SrvLent.startOkI (I γA) (((KS L γw γd γf).withTickets (T γA)).modeAt s c0)⌝ ∗
    ⌜∀ (γA : ApplyNames) (s : Loc) (c0 : Nat), EtcdServer.Start.spec (GF := GF) (hG := hG)
      (some (((KS L γw γd γf).withTickets (T γA)).modeAt s c0)) srvStopLeft links prs qo true⌝ ∗
    builtRF (KS L γw γd γf) cfg srv ρ E₀ lg γn idm lm γl links prs qo
      (fun γA => ((KS L γw γd γf).withTickets (T γA)).modeAt))

/-- I-L, I-B, I-S. **The ticketed built-row law**: bind the chosen `(links, prs, qo)` triple, the ticket seam `T` and
the startup proof at every ticket mode together (ledger 2026-12-14 "The restart built row binds its ticket seam"). -/
theorem builtR_selLinkLawT_of_E (KS : RestartSeams GF)
    (hR : ∀ L srv ρ E₀ lg γn idm lm γl, R.BuiltR L srv ρ E₀ lg γn idm lm γl = builtRE KS L srv ρ E₀ lg γn idm lm γl)
    (L : GooseLocalGS GF) (γw γd γf : GName) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    srv ρ E₀ lg γn idm lm γl
    (links : ReadNames → Nat → GName → TLink GF)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF)
    (qo : Option Qp) (T : ApplyNames → RestartSeam GF) (I : ApplyNames → SrvStore GF → Prop) :
    letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
    ⌜startCfgOk cfg ∧ ∀ (γA : ApplyNames) (s : Loc) (c0 : Nat),
        SrvLent.startOkI (I γA) (((KS L γw γd γf).withTickets (T γA)).modeAt s c0)⌝ ∗
      ⌜∀ (γA : ApplyNames) (s : Loc) (c0 : Nat), EtcdServer.Start.spec (GF := GF) (hG := hG)
        (some (((KS L γw γd γf).withTickets (T γA)).modeAt s c0)) srvStopLeft links prs qo true⌝ ∗
      builtRF (KS L γw γd γf) cfg srv ρ E₀ lg γn idm lm γl links prs qo
        (fun γA => ((KS L γw γd γf).withTickets (T γA)).modeAt) ⊢
    R.BuiltR L srv ρ E₀ lg γn idm lm γl := by
  rw [hR]
  unfold builtRE
  iintro H
  iexists γw, γd, γf, cfg, links, prs, qo, T, I
  iexact H

/-- I-L, I-B. Bind the chosen `(links, prs, qo)` triple and its matching startup proof together. -/
theorem builtR_selLinkLaw_of_E (KS : RestartSeams GF)
    (hR : ∀ L srv ρ E₀ lg γn idm lm γl, R.BuiltR L srv ρ E₀ lg γn idm lm γl = builtRE KS L srv ρ E₀ lg γn idm lm γl) :
    builtR.selLinkLaw R KS := by
  intro L γw γd γf cfg srv ρ E₀ lg γn idm lm γl links prs qo
  -- the default ticket seam: `K.withTickets K` is `K` (structure eta), so the modes are `K.modeAt`
  iintro ⟨%Hok, %Hst, Hb⟩
  iapply (builtR_selLinkLawT_of_E R KS hR L γw γd γf cfg srv ρ E₀ lg γn idm lm γl links prs qo
    (fun _ => KS L γw γd γf) (fun _ => selInstG L γw γd γf))
  isplitr
  · ipureintro; exact ⟨Hok.1, fun _ s c0 => Hok.2 s c0⟩
  isplitr
  · ipureintro; exact fun _ s c0 => Hst s c0
  iExactEq Hb; rfl

/-- I-L. Bind the chosen link and its matching startup proof together (at default `prs = True`, `qo = none`). -/
theorem builtR_linkLaw_of_E (KS : RestartSeams GF)
    (hR : ∀ L srv ρ E₀ lg γn idm lm γl, R.BuiltR L srv ρ E₀ lg γn idm lm γl = builtRE KS L srv ρ E₀ lg γn idm lm γl) :
    builtR.linkLaw R KS := by
  intro L γw γd γf cfg srv ρ E₀ lg γn idm lm γl links
  exact builtR_selLinkLaw_of_E R KS hR L γw γd γf cfg srv ρ E₀ lg γn idm lm γl links (fun _ _ _ _ => iprop(True)) none

/-- I-L. Restart keeps the original server link. The mode's facts give the
startup proof at that link for each server and restart commit. -/
theorem builtR_law_of_E (KS : RestartSeams GF)
    (hR : ∀ L srv ρ E₀ lg γn idm lm γl, R.BuiltR L srv ρ E₀ lg γn idm lm γl = builtRE KS L srv ρ E₀ lg γn idm lm γl)
    (wpL : ∀ L : GooseLocalGS GF, letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
      ∀ ℓ : SrvLent GF, SrvLent.startOk (hG := hG) ℓ →
        EtcdServer.Start.spec (GF := GF) (hG := hG) (some ℓ) srvStopLeft (pool := true)) :
    builtR.law R KS := by
  intro L γw γd γf cfg srv ρ E₀ lg γn idm lm γl
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iintro ⟨%Hok, Hb⟩
  iapply (builtR_linkLaw_of_E R KS hR L γw γd γf cfg srv ρ E₀ lg γn idm lm γl
    (fun γr _ lw => srvLink γr.raft.raft lw))
  isplitr
  · ipureintro; exact Hok
  isplitr
  · ipureintro; exact fun s c0 => wpL L ((KS L γw γd γf).modeAt s c0) (Hok.2 s c0)
  iexact Hb

end laws

end Skel
end etcd_dist

end EtcdGrove
end Perennial
