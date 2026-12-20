/- A caller needs its methods to be present with their original entries.
It does not require every other name to be unregistered. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S2Interim

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProofMode Net

section view
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF]

attribute [local instance] GooseGlobalGS.gooseInvGS

variable [π : NetProtoGS]

/-- Caller knowledge per endpoint, including the same member index on
each client's unary and streaming views of the endpoint. -/
def callerMembersAt (eps : List GoString) (Γ : DistView) : IProp GF :=
  iprop([∗list] a ∈ eps, ∃ mid : w64, callerAddrAt (GF := GF) a Γ mid)

instance callerMembersAt_persistent (eps : List GoString) (Γ : DistView) :
    Persistent (callerMembersAt (GF := GF) eps Γ) := by
  unfold callerMembersAt; infer_instance

theorem callerMembersAt_of_members (eps : List GoString) (Γ : DistView) :
    membersAt (GF := GF) eps Γ ⊢ callerMembersAt eps Γ := by
  iintro H
  iExactEq H; rfl

end view

end Perennial.EtcdGrove.etcd_dist
end
