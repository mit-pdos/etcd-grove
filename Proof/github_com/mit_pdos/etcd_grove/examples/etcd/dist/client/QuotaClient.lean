/-
Lean-first (no Rocq counterpart).

# The clients of the quota workload (#102 item 16)

`quCl`: a client of the endpoints `eps`, its `KV` and its `Maintenance`; `quMem`: a client of one member, whose `Defragment`
dials it.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QuotaWorkDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientNoSpace
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QuotaCalls
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintEndpoint
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CompactCallsDist

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- **A client `cl` of the endpoints `eps` of the auth-off cluster `Γ`** (persistent): its `KV`, never answered "no space"
to a read, a delete or a compaction, and its `Maintenance`. -/
def quCl [π : NetProtoGS] (Γ : DistView) (cl : Loc) (eps : List GoString) : IProp GF :=
  iprop(⌜Γ.auth = false⌝ ∗ ∃ (api mp : Loc) (V : WEnv GF), kvClientAt cl api eps V Γ ∗
    clientF cl go!"Maintenance" ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty) #mp : GoInterface) ∗
    alarmReceiver Γ.kv mp eps)

instance quCl_persistent [π : NetProtoGS] (Γ : DistView) (cl : Loc) (eps : List GoString) :
    Persistent (quCl (GF := GF) Γ cl eps) := by
  unfold quCl; infer_instance

/-- **A client of the member at `ep`** (persistent), whose `Defragment` receiver is `R`'s. -/
def quMem [π : NetProtoGS] (R : Loc → GoString → IProp GF) (Γ : DistView) (cl : Loc) (ep : GoString) : IProp GF :=
  iprop(quCl Γ cl [ep] ∗ maintClient R cl ep)

instance quMem_persistent [π : NetProtoGS] (R : Loc → GoString → IProp GF) [∀ mp ep, Persistent (R mp ep)]
    (Γ : DistView) (cl : Loc) (ep : GoString) : Persistent (quMem R Γ cl ep) := by
  unfold quMem; infer_instance

open Iris.ProofMode in
/-- Its `*kv` over the endpoints. -/
theorem kvObjAt_of_kvClientAt [π : NetProtoGS] (cl api : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) :
    kvClientAt cl api eps V Γ ⊢ kvObjAt api eps := by
  iintro #H
  iunfold kvClientAt at H
  icases H with ⟨#Hcl, -, #Hkf, -⟩
  iunfold isNewClient at Hcl
  icases Hcl with ⟨-, -, ⟨%api', #Hkf', #Hobj⟩, -⟩
  ihave %Hag := typedPointsto_agree_wand _ _ _ _ _ $$ Hkf Hkf'
  have hapi : api' = api := by
    have h := ((interface_mkOk_inj _ _ _ _).1 Hag).2
    exact (go.intoVal_inj h).symm
  subst hapi
  iexact Hobj

/-- An error `errors.Is` compares with `ErrNoSpace` (persistent). -/
abbrev quErr (err : GoInterface) : IProp GF := iprop(⌜err ≠ GoInterface.nil⌝ ∗ statusErrOk err)

/-- **What the reads and the compaction may answer**: nothing, or an error that is not "no space" (persistent). -/
abbrev quAllowed (err : GoInterface) : IProp GF :=
  iprop(⌜err = GoInterface.nil⌝ ∨ quErr err ∗ client.notNoSpaceErr err)

end defs

end etcd_dist_client
end EtcdGrove
end Perennial
