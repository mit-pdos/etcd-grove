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
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    -- (D1b, 2026-12-14; ledger) the server's batch-lock data family (`srvBeHooked`'s; default `metaTMR cl`, a constant
    -- default; saved: `rtMeta cl tag`)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ cl)
    -- (ledger "Amendment D1 held family, layer 2") the hook lock's held family (`srvBeHooked`'s; default the lock's)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) :
    IProp GF :=
  iprop(srvLgAddr s ↦□ v.lg ∗ zapLoggerOk v.lg ∗
      srvWAddr s ↦□ v.w ∗ waitInvM v.w ρ E ∗
      ⌜E.Pk = (fun _ => batchLockInv γ TM) ∧ v.hook = #E.f ∧ E.f ≠ func.nil⌝ ∗ ⌜srvEnvOk s ρ.kv γ ci E v.cluster ρ.raft.raft ρ.lw⌝ ∗
      HkS γ ci cl TM ρ.lw v.hook ∗
      srvLessorAddr s ↦□ v.lessor ∗ lessorOk ρ.kv E.lg ρ.kv.au v.lessor ∗
      srvFirstCommitAddr s ↦□ v.firstCommit ∗ srvAlarmStoreAddr s ↦□ v.alarmStore ∗
      srvClusterAddr s ↦□ v.cluster ∗ membership.isRaftCluster v.cluster ∗
      srvQuotaAddr s ↦□ v.quota ∗
      srvLgMuAddr s ↦□ v.lgMu ∗ srvMemberIDAddr s ↦□ v.memberID ∗ leadCell (srvLeadAddr s) cl v.memberID ∗
      cfgElectionTicksAddr (srvCfgAddr s) ↦□ v.electionTicks ∗
      cfgTickMsAddr (srvCfgAddr s) ↦□ v.tickMs ∗
      isNotifier v.firstCommit ∗ isAlarmStore v.alarmStore CorruptionCheck.noSpaceOnly ∗ srvBeHooked s γ ci cl E Pf PrW TMs TMh ∗
      -- (lease timing S5 stage B, 2026-12-06) the claim fields (`InvLeasePrimary.lean`)
      srvLeaseClaimInv s E.γcl ρ.kv)

instance srvFieldsAtM_persistent (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (v : SrvFields) (Pf : backend.Data → IProp GF) (PrW : GMap GoString backend.BktData → IProp GF)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    [∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)] (TMs : TMFam GF) (TMh : ApplyNames → TMFam GF) :
    Persistent (srvFieldsAtM s γ ci cl TM E ρ v Pf PrW HkS TMs TMh) := by
  unfold srvFieldsAtM; infer_instance

/-- **The server's claim fields** (lease timing S5 stage B: `srvFieldsAtM`'s last conjunct). -/
theorem srvFieldsAtM_claim (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (v : SrvFields) (Pf : backend.Data → IProp GF) :
    srvFieldsAtM (GF := GF) s γ ci cl TM E ρ v Pf ⊢ srvLeaseClaimInv s E.γcl ρ.kv := by
  iintro #Hf
  iunfold srvFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hc⟩
  iexact Hc

end fields

end EtcdGrove
end Perennial
