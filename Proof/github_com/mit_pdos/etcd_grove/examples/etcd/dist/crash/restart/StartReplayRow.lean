/- Lean-first (no Rocq counterpart).

**The restart row and `Start`** (theorem A, v6 §2.4, the zero obstacle; member-start lead, 2026-12-12; I-B, I-R, I-CU).
`ai₀` in every built/run row is the KV model's origin (`kvRunAtOn`: `γr.raft.ai0 = ai₀`, `γr.kv.c0 = c₀`), a
cluster-wide ghost constant (`ServerRaftNames.ai0`, "the composition starts at []"), not the generation's applied
index. The generation's restart point is `γn.a0` (the backend's ghost applied log: applied index `|a0|`), `γn.t0`,
`γn.commit0`, `γn.snap0`. The restart row `srvBuiltRCL` constrains only the origin (`replay_row_facts`).
(`start_of_builtRF`, the probe that `Start` consumes the restart row at any `a0` given G1 and G2, is superseded by
`StartImageRow.startB_builtRF` now that `builtRF` carries both, ledger 2026-12-12 (a).) Defs tier; nothing imports it.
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
  icases Hab with ⟨%st₀, %a, %t, %f, %g₀, %sa₀, -, %Hg, -, -, -, -, -, -, -, -, -, -, -, Hown, -, Hkv, -⟩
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

end

end Perennial.EtcdGrove
