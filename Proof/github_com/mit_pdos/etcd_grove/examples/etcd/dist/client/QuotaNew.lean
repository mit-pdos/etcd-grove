/-
Lean-first (no Rocq counterpart).

# The quota workload's clients, from its share (#102 item 16)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QuotaClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QuotaDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QuotaWorkDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AddrPlain
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintEndpoint
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

open Iris.ProofMode in
/-- A member's Maintenance service at the cluster's names, whatever its `HashKV` answers (persistent). -/
def quMember (γ : KVNames) (ep : GoString) : IProp GF :=
  iprop(∃ H : w64 → w64 → w32 → IProp GF, maintService γ H ep)

instance quMember_persistent (γ : KVNames) (ep : GoString) : Persistent (quMember (GF := GF) γ ep) := by
  unfold quMember; infer_instance

/-- **A registered member serves Maintenance** (proved in the linking module: `quotaReg_law_holds`). -/
abbrev quotaReg.law : Prop :=
  ∀ [π : NetProtoGS] (Γ : DistView) (ep : GoString), Γ.auth = false →
    (∃ (mid : w64) (H : w64 → w64 → w32 → IProp GF) (fl : Nat → IProp GF),
      etcdAddrAtMaintW (Gg := hG.goose_globalGS) ep Γ none mid H fl) ⊢ quMember (GF := GF) Γ.kv ep

open Iris.ProofMode in
theorem quMembers_of_regs (hreg : quotaReg.law (GF := GF) (hG := hG)) [π : NetProtoGS] (Γ : DistView)
    (eps : List GoString) (ha : Γ.auth = false) :
    quotaRegs (Gg := hG.goose_globalGS) Γ eps ⊢
      ⌜∀ ep ∈ eps, Net.addrOk ep = true⌝ ∗ [∗list] ep ∈ eps, quMember (GF := GF) Γ.kv ep := by
  iintro H
  iunfold quotaRegs at H
  icases H with ⟨%h, H⟩
  isplitr
  · ipureintro; exact h.2
  iapply (BigSepL.bigSepL_mono (fun {_ _} _ => hreg Γ _ ha)) $$ H

open Iris.ProofMode in
/-- **A new client at members is the workload's.** -/
theorem quCl_of_new [π : NetProtoGS] (cl : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) (ha : Γ.auth = false) :
    isNewClient cl eps V ∗ clientNoProxy cl ∗ membersAt (Gg := hG.goose_globalGS) eps Γ ∗
      clientMaintenance cl eps cfg ∗ ([∗list] ep ∈ eps, quMember (GF := GF) Γ.kv ep) ⊢ quCl Γ cl eps := by
  iintro ⟨#Hnc, #Hnp, #Hms, #Hmt, #Hmem⟩
  ihave ⟨%api, #Hkc⟩ := kvClient_of_new cl eps V Γ $$ [Hnc Hnp Hms]
  · iframe #
  iunfold clientMaintenance at Hmt
  icases Hmt with ⟨#Hrem, -⟩
  iunfold clientRemoteAt at Hrem
  icases Hrem with ⟨%mp, %conn, #Hf, #Ho, #Hco⟩
  iunfold quCl
  isplitl []
  · ipureintro; exact ha
  iexists api, mp, V
  iframe #
  iunfold alarmReceiver
  iexists conn
  iframe #
  iapply (isGrpcRpcsMd_of_each (Req := pbAlarmRequest) (Rep := pbAlarmResponse)
    go!"/etcdserverpb.Maintenance/Alarm" (maintSpecMd (etcdAlarmSpecT Γ.kv)) (quMember Γ.kv) (fun a => ?_) eps) $$ Hmem
  iintro #H
  iunfold quMember at H
  icases H with ⟨%HH, #H⟩
  iunfold maintService at H
  icases H with ⟨-, -, #H⟩
  simp only [isGrpcRpcsMd]
  iexact H

open Iris.ProofMode in
/-- **A new client at one member is the member's.** -/
theorem quMem_of_new [π : NetProtoGS] (cl : Loc) (ep : GoString) (V : WEnv GF) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) (ha : Γ.auth = false) (hu : cfg.Username' = [])
    (hep : Net.addrOk ep = true) :
    isNewClient cl [ep] V ∗ clientNoProxy cl ∗ membersAt (Gg := hG.goose_globalGS) [ep] Γ ∗
      clientMaintenance cl [ep] cfg ∗ quMember (GF := GF) Γ.kv ep ⊢
      quMem (maintenanceReceiver (quMember Γ.kv)) Γ cl ep := by
  iintro ⟨#Hnc, #Hnp, #Hms, #Hmt, #Hmem⟩
  iunfold quMem
  isplitl []
  · iapply quCl_of_new cl [ep] V Γ cfg ha
    iframe #
  iapply maintClient_ready (quMember Γ.kv) cl ep
  iframe Hmem
  iapply clientMaintenance_singleton cl ep cfg hu (addrOk_passthroughBytes hep) $$ Hmt

/-- **The member `ep`'s part of the members.** -/
theorem membersAt_get [π : NetProtoGS] (eps : List GoString) (Γ : DistView) (t : Nat) (ep : GoString)
    (h : eps[t]? = some ep) :
    membersAt (Gg := hG.goose_globalGS) eps Γ ⊢ membersAt (Gg := hG.goose_globalGS) [ep] Γ := by
  unfold membersAt
  iintro #H
  iapply BigSepL.bigSepL_singleton.2
  iapply (BigSepL.bigSepL_lookup h) $$ H

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
