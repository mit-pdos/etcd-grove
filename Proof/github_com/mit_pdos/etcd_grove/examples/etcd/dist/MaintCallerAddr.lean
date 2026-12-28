/- Clients retain the entries they call from the single registered table.
Auth-on deployments keep the exact table used by the original proof. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintService

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode Net
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF] [π : NetProtoGS]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- Every existing method keeps the entire entry, including its refusal flag. -/
def svcIncludes (S T : GrpcSvc GF) : Prop :=
  ∀ name e, S name = some e → T name = some e

/-- The actual registered service may also handle other calls, e.g. Snapshot. -/
def maintCallerAt (a : GoString) (Γ : DistView) (wl : Option KVWl) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF) (fl : Nat → IProp GF) : IProp GF :=
  iprop(∃ (σ : NetSlotGS) (Svc : GrpcSvc GF),
    grpcAddrAt (Gg := Gg) (π := π) (σ := σ) a Svc ∗
    ⌜svcIncludes (etcdSvcMaintW Γ wl mid H fl) Svc⌝ ∗
    ⌜Γ.auth = true → Svc = etcdSvcW Γ wl mid⌝)

instance maintCallerAt_persistent (a : GoString) (Γ : DistView) (wl : Option KVWl) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF) (fl : Nat → IProp GF) :
    Persistent (maintCallerAt a Γ wl mid H fl) := by
  unfold maintCallerAt; infer_instance

theorem maintCallerAt_of_exact (a : GoString) (Γ : DistView) (wl : Option KVWl) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF) (fl : Nat → IProp GF) :
    etcdAddrAtMaintW a Γ wl mid H fl ⊢ maintCallerAt a Γ wl mid H fl := by
  unfold etcdAddrAtMaintW maintCallerAt
  iintro ⟨%σ, #Ha⟩
  iexists σ, etcdSvcMaintW Γ wl mid H fl
  iframe Ha
  isplitl []
  · ipureintro; exact fun _ _ he => he
  ipureintro; exact etcdSvcMaintW_authOn Γ wl mid H fl

theorem callerAddrAt_of_maintCaller (a : GoString) (Γ : DistView) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF) (fl : Nat → IProp GF) :
    maintCallerAt a Γ none mid H fl ⊢ callerAddrAt a Γ mid := by
  unfold maintCallerAt callerAddrAt
  iintro ⟨%σ, %Svc, #Ha, %hinc, %ha⟩
  iexists σ, Svc
  iframe Ha
  isplitl []
  · ipureintro
    intro name e he
    rcases etcdSvcMaintW_serves Γ mid H fl name e he with h | ⟨hn, fl', h⟩
    · exact .inl (hinc name e h)
    · exact .inr ⟨hn, fl', hinc name _ h⟩
  ipureintro; exact ha

end Perennial.EtcdGrove.etcd_dist
end
