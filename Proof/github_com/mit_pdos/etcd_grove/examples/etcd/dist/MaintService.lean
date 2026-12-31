/- The auth-off deployment that enables Maintenance uses one table for
all its RPCs. Other deployments retain their existing address protocol. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KvFloorName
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
off. The server instantiates H with the cluster's committed hash relation. `Range` is served at the
member's floor `fl` (#102 item 9, `rangeEntF`; a member that keeps none serves it at `fun _ => False`). -/
def etcdSvcMaintW (Γ : DistView) (wl : Option KVWl) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF) (fl : Nat → IProp GF) : GrpcSvc GF := fun name =>
  if Γ.auth = false then
    if name = go!"/etcdserverpb.KV/Range" then some (rangeEntF Γ.kv fl)
    else etcdSvcW Γ wl mid name <|> etcdMaintSvc Γ.kv H name
  else etcdSvcW Γ wl mid name

/-- `Range`'s entry. -/
theorem etcdSvcMaintW_range (Γ : DistView) (wl : Option KVWl) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF) (fl : Nat → IProp GF) (ha : Γ.auth = false) :
    etcdSvcMaintW (GF := GF) Γ wl mid H fl go!"/etcdserverpb.KV/Range" = some (rangeEntF Γ.kv fl) := by
  unfold etcdSvcMaintW
  rw [if_pos ha, if_pos rfl]

/-- Every existing entry but `Range`'s keeps its complete contract and refusal flag. -/
theorem etcdSvcMaintW_serves (Γ : DistView) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF) (fl : Nat → IProp GF) :
    svcServes Γ mid (etcdSvcMaintW Γ none mid H fl) := by
  intro name e he
  rw [etcdSvc_eq_W] at he
  unfold etcdSvcMaintW
  by_cases ha : Γ.auth = false
  · by_cases hn : name = go!"/etcdserverpb.KV/Range"
    · exact .inr ⟨hn, fl, by rw [if_pos ha, if_pos hn]⟩
    · left; rw [if_pos ha, if_neg hn, he]; rfl
  · left; rw [if_neg ha, he]

theorem etcdSvcMaintW_authOn (Γ : DistView) (wl : Option KVWl) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF) (fl : Nat → IProp GF) (ha : Γ.auth = true) :
    etcdSvcMaintW Γ wl mid H fl = etcdSvcW Γ wl mid := by
  funext name
  unfold etcdSvcMaintW
  rw [if_neg (by simp [ha])]

/-- No legacy method occupies a Maintenance name. -/
theorem etcdSvcMaintW_entry (Γ : DistView) (wl : Option KVWl) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF) (fl : Nat → IProp GF) (ha : Γ.auth = false)
    (name : GoString) (e : GrpcSvcEntry GF) (he : etcdMaintSvc Γ.kv H name = some e) :
    etcdSvcMaintW Γ wl mid H fl name = some e := by
  have hr : name ≠ go!"/etcdserverpb.KV/Range" := by
    rintro rfl
    simp (config := { decide := true }) [etcdMaintSvc] at he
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
  rw [if_pos ha, if_neg hr, hn, he]
  rfl

variable [π : NetProtoGS]

/-- One address protocol shared by the member and all clients. -/
def etcdAddrAtMaintW (a : GoString) (Γ : DistView) (wl : Option KVWl) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF) (fl : Nat → IProp GF) : IProp GF :=
  iprop(∃ σ : NetSlotGS, grpcAddrAt (Gg := Gg) (π := π) (σ := σ) a (etcdSvcMaintW Γ wl mid H fl))

instance etcdAddrAtMaintW_persistent (a : GoString) (Γ : DistView) (wl : Option KVWl) (mid : w64)
    (H : w64 → w64 → w32 → IProp GF) (fl : Nat → IProp GF) :
    Persistent (etcdAddrAtMaintW a Γ wl mid H fl) := by
  unfold etcdAddrAtMaintW; infer_instance

end Perennial.EtcdGrove.etcd_dist
end
