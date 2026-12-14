/-
**The server's fields with the wait in the auth layer's mode** (`srvFieldsAtM`; no-mode N3 m5a, 2026-12-06: moved
out of `AppliedOn`, for `EtcdServer.revokeExpiredLeases.spec`, which `AppliedOn`'s cone imports).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section fields
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The server's fields in the mode `on`** (`srvFieldsAt` at `false`): the wait in the mode
(`waitInvM`, E3b: its results carry the auth layer's verdict). -/
def srvFieldsAtM (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (v : SrvFields) (Pf : backend.Data → IProp GF := fun _ => iprop(True))
    (NX : Prop := lease.leasesNoExpiry) :
    IProp GF :=
  iprop(srvLgAddr s ↦□ v.lg ∗ zapLoggerOk v.lg ∗
      srvWAddr s ↦□ v.w ∗ waitInvM v.w ρ E ∗
      ⌜E.Pk = (fun _ => batchLockInv γ TM) ∧ v.hook = #E.f ∧ E.f ≠ func.nil⌝ ∗ ⌜srvEnvOk s ρ.kv γ ci E v.cluster ρ.raft.raft ρ.lw⌝ ∗
      hookSpec γ ci cl TM ρ.lw v.hook ∗
      srvLessorAddr s ↦□ v.lessor ∗ lessorOk ρ.kv E.lg ρ.kv.au v.lessor NX ∗
      srvFirstCommitAddr s ↦□ v.firstCommit ∗ srvAlarmStoreAddr s ↦□ v.alarmStore ∗
      srvClusterAddr s ↦□ v.cluster ∗ membership.isRaftCluster v.cluster ∗
      srvQuotaAddr s ↦□ v.quota ∗
      srvLgMuAddr s ↦□ v.lgMu ∗ srvMemberIDAddr s ↦□ v.memberID ∗ srvLeadInv s ∗
      cfgElectionTicksAddr (srvCfgAddr s) ↦□ v.electionTicks ∗
      cfgTickMsAddr (srvCfgAddr s) ↦□ v.tickMs ∗
      isNotifier v.firstCommit ∗ isAlarmStore v.alarmStore ∗ srvBeHooked s γ ci cl E Pf ∗
      -- (#90 LT, ledger Session 22) the environment's lease-map evidence, the server's (`srvLtFix`), and (Part 14) the
      -- lessor's certificate handle at the server's `ltPsi` (`NewLessor`'s `ltPsiPin`), from which `ltLaw` (`srvLtFix.ltLaw`)
      (⌜srvLtFix ρ.rd E⌝ ∗ lease.ltPsiPin (mvcc.api.mvccLeases E.γ) (ltPsi ρ.rd)) ∗
      -- (lease timing S5 stage B, 2026-12-06) the claim fields (`InvLeasePrimary.lean`)
      srvLeaseClaimInv s E.γcl ρ.kv (mvcc.api.mvccLeases E.γ))

instance srvFieldsAtM_persistent (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (v : SrvFields) (Pf : backend.Data → IProp GF) (NX : Prop) :
    Persistent (srvFieldsAtM s γ ci cl TM E ρ v Pf NX) := by
  unfold srvFieldsAtM; infer_instance

/-- **The server's claim fields** (lease timing S5 stage B: `srvFieldsAtM`'s last conjunct). -/
theorem srvFieldsAtM_claim (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (v : SrvFields) (Pf : backend.Data → IProp GF) :
    srvFieldsAtM (GF := GF) s γ ci cl TM E ρ v Pf ⊢ srvLeaseClaimInv s E.γcl ρ.kv (mvcc.api.mvccLeases E.γ) := by
  iintro #Hf
  iunfold srvFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hc⟩
  iexact Hc

/-- (#90 LT, ledger Session 22) **The server's lease-map evidence fix** (`srvFieldsAtM`'s). -/
theorem srvFieldsAtM_ltFix (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (v : SrvFields) (Pf : backend.Data → IProp GF) :
    srvFieldsAtM (GF := GF) s γ ci cl TM E ρ v Pf ⊢ ⌜srvLtFix ρ.rd E⌝ := by
  iintro #Hf
  iunfold srvFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%h, -⟩, -⟩
  ipureintro; exact h

/-- (#90 LT, Part 14) **The lessor's certificate handle at the server's `ltPsi`** (`srvFieldsAtM`'s). -/
theorem srvFieldsAtM_ltPin {NX : Prop} (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (v : SrvFields) (Pf : backend.Data → IProp GF) :
    srvFieldsAtM (GF := GF) s γ ci cl TM E ρ v Pf NX ⊢ lease.ltPsiPin (mvcc.api.mvccLeases E.γ) (ltPsi ρ.rd) := by
  iintro #Hf
  iunfold srvFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, #Hp⟩, -⟩
  iexact Hp

end fields

end EtcdGrove
end Perennial
