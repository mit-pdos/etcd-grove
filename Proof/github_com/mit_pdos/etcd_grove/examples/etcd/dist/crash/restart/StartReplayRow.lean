/- Lean-first (no Rocq counterpart).

**The restart row and `Start`** (theorem A, v6 §2.4, the zero obstacle; member-start lead, 2026-12-12; I-B, I-R, I-CU).
`ai₀` in every built/run row is the KV model's origin (`kvRunAtOn`: `γr.raft.ai0 = ai₀`, `γr.kv.c0 = c₀`), a
cluster-wide ghost constant (`ServerRaftNames.ai0`, "the composition starts at []"), not the generation's applied
index. The generation's restart point is `γn.a0` (the backend's ghost applied log: applied index `|a0|`), `γn.t0`,
`γn.commit0`, `γn.snap0`. The restart row `srvBuiltRCL` constrains only the origin (`replay_row_facts`);
`EtcdServer.Start.spec` consumes the restart core's row `builtRF` at any `a0`, `at₀`, `commit0` (`start_of_builtRF`),
given two facts `builtRF` does not carry yet (G1, G2). Defs tier; nothing imports it yet.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerRestartBuilt
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Start

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (I-B, I-R) What the restart row forces: the model's origin only. The applied index `g₀ = |γn.a0|` is free, and nothing
mentions `γn.t0`, `γn.commit0` (raft's restored commit, which may exceed `|γn.a0|`). -/
theorem replay_row_facts (lent : Option (SrvLent GF)) (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (Er : RNEnv GF)
    (γn : RNNames GF) (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat) (LW : IProp GF) :
    srvBuiltRCL lent C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW ⊢
      ⌜ai₀ = W64 0 ∧ γn.pre = [] ∧ uint.Z c₀ ≤ uint.Z ai₀ ∧ γr.raft.ai0 = ai₀ ∧ γr.kv.c0 = c₀⌝ ∗
      ∃ g₀ : w64, srvAppliedOwn γr g₀ ∗ ⌜uint.Z g₀ = γn.a0.length⌝ := by
  iintro H
  iunfold srvBuiltRCL at H
  iNamed H
  iunfold srvBuiltRestartRL at HBr
  icases HBr with ⟨%P, -, -, -, -, Hab, -⟩
  iunfold applyBuiltR at Hab
  icases Hab with ⟨%st₀, %a, %t, %f, %g₀, %sa₀, -, %Hg, -, -, -, -, -, -, -, -, -, -, Hown, -, Hkv, -⟩
  iunfold kvRunM at Hkv
  iunfold kvRunAtOn at Hkv
  icases Hkv with ⟨-, %Hk⟩
  obtain ⟨-, -, ⟨hc, hpre, hai⟩⟩ := HEr
  isplitr
  · ipureintro; exact ⟨hai, hpre, hc, Hk.2, Hk.1⟩
  iexists g₀
  iframe Hown
  ipureintro
  have := Hg.2.2
  rw [hai, show uint.Z (W64 0) = 0 from rfl] at this
  omega
end

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (I-B, I-R, I-CU) **`Start` consumes the restart core's built row** (`builtRF K`, `NewServer.specRCore`'s success rows: a
restart at the image's applied log `A'`, applied term `at₀`, raft's restored commit `γrn.commit0`), with
`EtcdServer.Start.spec` at the seam's mode `some K.mode` (proved generically in the mode). No zero fact about the
restart point is used: `ai₀ = 0` is the origin (`rfl`), the receipt pool starts at the generation-local count `0`
(`srvWTBudget`), and the run's `ai ≤ w` is asked only under `clusterNoSnap` (`applyResRL`), which theorem A's
deployment excludes (`MemberBoot.lean:81`).

The two inputs `builtRF` does not carry (the gaps G1 and G2, `notes/specs-only/ledger.md`, 2026-12-12):
* `hMem`: the seam's member fact at raft's restart commit, `K.Mem srv ρ.rd γrn.id γrn.commit0` (`srvStop.slot_introL`;
  `builtRF`'s `γrn` is existential, so it must move inside `builtRF`, from `specRCore`'s post);
* `srvMonitorsOff srv` (from the deployment's `cfg`: `builtRF` keeps `srvMonitorCfg srv cfg` but not the facts
  `CorruptCheckTime = 0` etc. that `memberBuiltLK` carries). -/
theorem start_of_builtRF (K : RestartSeam GF) (IL : SrvLent GF → ReadNames → RNNames GF → GoString → IProp GF)
    (wp_Start : EtcdServer.Start.spec (GF := GF) (hG := hG) (some K.mode) IL)
    (Hrb48 : receiptBound GF ≤ 2 ^ 48)
    (srv : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF) (idm : w64) (lm : lease.Mode)
    (γl : GName)
    (hMem : ∀ γrn : RNNames GF, K.Mem srv ρ.rd γrn.id γrn.commit0) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        builtRF K srv ρ E₀ lg γn idm lm γl ∗ srvMonitorsOff srv ∗ threadTok }}
      (App (Val (srv @!! go.GoType.PointerType EtcdServer.ty @!! go!"Start")) (Val #()))
    {{ RET #(); True }} := by
  iintro %Φ ⟨#Psrv, Hb, #Hoff, Htok⟩ HΦ
  iunfold builtRF at Hb
  icases Hb with ⟨%cfg, %γa, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %at₀, %A', %D', %i0, %h, %k0, %HE,
    HQo, Hstop, HQs, Hstk, Hwb, Hsb, Hserve, Hsv, Hmc, Hrc, Hnm, Htr, Hslots, Hlease, Hcca, Hauth, Hkeep⟩
  obtain ⟨-, -, hγa, -, -⟩ := HE
  iunfold srvServeBuilt at Hserve
  icases Hserve with ⟨-, -, Hlg1, Hlg2⟩
  iunfold srvMonitorCfg at Hmc
  icases Hmc with ⟨-, -, -, Hmres, -⟩
  have h' := wp_Start true srv γA ci TM γa E ρ ρ.rd k0
    (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') idm (srvTrKey γn γk) (srvTrStopK γk))
    γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') (2 ^ 48 - 1)
  have hslot : srvStop.keepL srv cfg E γrn γk K.RD ⊢ srvStop.slotL (some K.mode) srv E γrn
      (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') idm (srvTrKey γn γk) (srvTrStopK γk)) :=
    srvStop.slot_introL K.mode srv cfg E γrn γk
      (srvErM ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') idm (srvTrKey γn γk) (srvTrStopK γk)) rfl (hMem γrn)
  ihave Hslot := hslot $$ Hkeep
  wp_apply h' $$ [Hsb Hslot Htok Hlg1 Hlg2 Hsv Hmres Hrc] as _
  · try iframe Psrv
    isplitr
    · ipureintro; exact ⟨hγa, Hrb48, by omega, rfl⟩
    isplitl [Hsb Hslot]
    · iunfold isServerBuiltCL
      simp only [rnWalTokLM, Bool.cond_true]
      iframe Hsb Hslot
    iframe Htok Hlg1 Hlg2 Hsv Hoff Hmres Hrc
  iapply HΦ
  itrivial
end

end Perennial.EtcdGrove
