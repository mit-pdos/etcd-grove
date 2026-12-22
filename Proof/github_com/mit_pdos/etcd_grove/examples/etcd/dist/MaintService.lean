/- The auth-off deployment that enables Maintenance uses one table for
all its RPCs. Other deployments retain their existing address protocol. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S2Interim
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintWire

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Net

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The ordinary table plus the Maintenance methods when auth is
off. The server instantiates H with the cluster's committed hash relation. -/
def etcdSvcMaintW (Γ : DistView) (wl : Option KVWl) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF) : GrpcSvc GF := fun name =>
  etcdSvcW Γ wl mid name <|> if Γ.auth = false then etcdMaintSvc H name else none

/-- Every existing entry keeps its complete contract and refusal flag. -/
theorem etcdSvcMaintW_preserves (Γ : DistView) (wl : Option KVWl) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF) (name : GoString) (e : GrpcSvcEntry GF)
    (he : etcdSvcW (GF := GF) Γ wl mid name = some e) :
    etcdSvcMaintW Γ wl mid H name = some e := by
  unfold etcdSvcMaintW
  rw [he]; rfl

theorem etcdSvcMaintW_authOn (Γ : DistView) (wl : Option KVWl) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF) (ha : Γ.auth = true) :
    etcdSvcMaintW Γ wl mid H = etcdSvcW Γ wl mid := by
  funext name
  unfold etcdSvcMaintW
  rw [if_neg (by simp [ha])]
  cases etcdSvcW (GF := GF) Γ wl mid name <;> rfl

/-- No legacy method occupies a Maintenance name. -/
theorem etcdSvcMaintW_entry (Γ : DistView) (wl : Option KVWl) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF) (ha : Γ.auth = false)
    (name : GoString) (e : GrpcSvcEntry GF) (he : etcdMaintSvc H name = some e) :
    etcdSvcMaintW Γ wl mid H name = some e := by
  have hn : etcdSvcW (GF := GF) Γ wl mid name = none := by
    unfold etcdSvcW
    rw [if_pos ha]
    unfold etcdMaintSvc at he
    split at he
    · subst name; rfl
    split at he
    · subst name; rfl
    split at he
    · subst name; rfl
    split at he
    · subst name; rfl
    split at he
    · subst name; rfl
    split at he
    · subst name; rfl
    cases he
  unfold etcdSvcMaintW
  rw [hn, if_pos ha, he]
  rfl

variable [π : NetProtoGS]

/-- One address protocol shared by the member and all clients. -/
def etcdAddrAtMaintW (a : GoString) (Γ : DistView) (wl : Option KVWl) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF) : IProp GF :=
  iprop(∃ σ : NetSlotGS, grpcAddrAt (Gg := Gg) (π := π) (σ := σ) a (etcdSvcMaintW Γ wl mid H))

instance etcdAddrAtMaintW_persistent (a : GoString) (Γ : DistView) (wl : Option KVWl) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF) :
    Persistent (etcdAddrAtMaintW a Γ wl mid H) := by
  unfold etcdAddrAtMaintW; infer_instance

end Perennial.EtcdGrove.etcd_dist
end
