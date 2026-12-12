/- Lean-first (no Rocq counterpart).

**The crash-aware built member of a restart** (theorem A M2, restart walk G3 piece 6, zeldovich-proving-3, 2026-12-11;
I-R, I-W, I-B, I-S, I-CU): `builtRF K`, `NewServer.specRCore`'s success rows (`NewServerRestartCoreSpec.lean`) at a
restart's seam `K : RestartSeam` (`NewServerRestartCoreDefs.lean`), with `NewServer`'s own inputs (the configuration,
the applied log reached, the names it allocates) quantified. It is `ImgR.BuiltR`'s realization at the member (the
facade's `.image` arm of `builtI`, ledger 2026-12-11, decision OK (E, #92)), as `builtCF` (`skel/Specs/
NewServerFreshBuilt.lean`) is `ImgR.BuiltC`'s at a first start; `builtR.law` says the realization is it. Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerRestartCoreSpec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeImage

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
piece 6): what `NewServer`'s constructors build at a restart whose stores are crash-aware (`etcdserver/server.go`
`NewServer`, before `Start`; `NewServer.specRCore`'s success rows but the thread token), at some configuration `cfg`
with the run's logger `lg`, at the seam `K`'s start mode `K.mode` (the data store's rows, I-B, I-S) and its raft output
`K.Qo` (I-R, I-W), the stop's WAL token and the facts' rest `K.Qs` (I-CU): the built part `srvBuiltRCL (some K.mode)` at
the applied log `A'` reached and the member's `2 ^ 48 - 1` receipts, the serve, monitor, network and lease rows, and
the stop's keep at the mode's directory row `K.RD`. -/
def builtRF (K : RestartSeam GF) (srv : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (idm : w64) (lm : lease.Mode) (γl : GName) : IProp GF :=
  iprop(∃ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γa : auth.AuthNames)
      (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
      (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF) (at₀ : w64)
      (A' : List EntryModel) (D' : backend.Data) (i0 : Fs.Ino) (h : WalH GF) (k0 : Nat),
    ⌜cfg.Logger' = lg ∧ envAgree E E₀ ∧ E.authMode = .on γa ∧ mvcc.api.mvccLeases E.γ = γl ∧
      γrn.wal.h = h⌝ ∗
    K.Qo γrn ∗ token γrn.wal.stop ∗ K.Qs i0 h ∗
    srvServeStock srv E ∗
    srvWatchBuilt srv E ∗
    srvBuiltRCL (some K.mode) (.on γa) srv γA ci TM E ρ ρ.rd k0
      (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') idm (srvTrKey γn γk) (srvTrStopK γk))
      γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') (2 ^ 48 - 1) (rnWalTokLK γrn (srvRAddr srv)) ∗
    srvServeBuilt srv E cfg ∗
    srvSVRes srv E ∗
    srvMonitorCfg srv cfg ∗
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
namespace Skel

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable (R : ImgR GF)

/-- (restart walk piece 6; I-R, I-W, I-B, I-S, I-CU) **`R.BuiltR` is `builtRF` at the member's restart seam**
`KS L γw γd γf` (the seam the member's walk and stores give at the generation `L` and the stores' names `γw γd γf`
that `codeImg` binds: its code's handles, the open stores' rows, raft's keep arm) at the generation's heap
`⟨G, atCtx L⟩`, **for every choice of the names** (coordinator 2026-12-11: `R.BuiltR`'s realization is
`∃ γw γd γf, builtRF (KS L γw γd γf) …`, not a fixed choice): the restart twin of `builtC.law`. -/
abbrev builtR.law [go.Semantics] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (KS : RestartSeams GF) : Prop :=
  ∀ (L : GooseLocalGS GF) (γw γd γf : GName) srv ρ E₀ lg γn idm lm γl,
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    builtRF (KS L γw γd γf) srv ρ E₀ lg γn idm lm γl ⊢ R.BuiltR L srv ρ E₀ lg γn idm lm γl

/-- **`R.BuiltR`'s realization at the seams `KS`** (I-R, I-W, I-B, I-S, I-CU): the restart's built member at some
names of the stores, `∃ γw γd γf, builtRF (KS L γw γd γf) …` (coordinator 2026-12-11: not a fixed choice of names,
so that `builtR.law` holds for every names the walk opens). -/
def builtRE [go.Semantics] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] (KS : RestartSeams GF)
    (L : GooseLocalGS GF) (srv : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF) (idm : w64)
    (lm : lease.Mode) (γl : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iprop(∃ γw γd γf : GName, builtRF (KS L γw γd γf) srv ρ E₀ lg γn idm lm γl)

/-- `builtR.law` holds at a realization whose `BuiltR` is `builtRE KS`. -/
theorem builtR_law_of_E [go.Semantics] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] (KS : RestartSeams GF)
    (hR : ∀ L srv ρ E₀ lg γn idm lm γl, R.BuiltR L srv ρ E₀ lg γn idm lm γl = builtRE KS L srv ρ E₀ lg γn idm lm γl) :
    builtR.law R KS := by
  intro L γw γd γf srv ρ E₀ lg γn idm lm γl
  rw [hR]
  unfold builtRE
  iintro H
  iexists γw, γd, γf
  iexact H

end laws

end Skel
end etcd_dist

end EtcdGrove
end Perennial
