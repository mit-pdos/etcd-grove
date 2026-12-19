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

/-- A single real service at `a`, preserving every member method with
its original specification and refusal flag. Auth-on stays exact. -/
def callerAddrAt (a : GoString) (Γ : DistView) (mid : w64) : IProp GF :=
  iprop(∃ (σ : NetSlotGS) (Svc : GrpcSvc GF),
    grpcAddrAt (Gg := Gg) (π := π) (σ := σ) a Svc ∗
    ⌜∀ name e, etcdSvc (GF := GF) Γ mid name = some e → Svc name = some e⌝ ∗
    ⌜Γ.auth = true → Svc = etcdSvc Γ mid⌝)

instance callerAddrAt_persistent (a : GoString) (Γ : DistView) (mid : w64) :
    Persistent (callerAddrAt (GF := GF) a Γ mid) := by
  unfold callerAddrAt; infer_instance

theorem callerAddrAt_of_addr (a : GoString) (Γ : DistView) (mid : w64) :
    etcdAddrAt (GF := GF) a Γ mid ⊢ callerAddrAt a Γ mid := by
  unfold callerAddrAt etcdAddrAt
  iintro ⟨%σ, #Ha⟩
  iexists σ, (etcdSvc (GF := GF) Γ mid)
  iframe Ha
  isplitl []
  · ipureintro; exact fun _ _ h => h
  ipureintro; exact fun _ => rfl

theorem callerAddrAt_authOn (a : GoString) (Γ : DistView) (mid : w64) (ha : Γ.auth = true) :
    callerAddrAt (GF := GF) a Γ mid ⊢ etcdAddrAt a Γ mid := by
  unfold callerAddrAt etcdAddrAt
  iintro ⟨%σ, %Svc, #Ha, -, %h⟩
  have heq := h ha
  subst Svc
  iexists σ
  iexact Ha

/-- Caller knowledge per endpoint, including the same member index on
each client's unary and streaming views of the endpoint. -/
def callerMembersAt (eps : List GoString) (Γ : DistView) : IProp GF :=
  iprop([∗list] a ∈ eps, ∃ mid : w64, callerAddrAt (GF := GF) a Γ mid)

instance callerMembersAt_persistent (eps : List GoString) (Γ : DistView) :
    Persistent (callerMembersAt (GF := GF) eps Γ) := by
  unfold callerMembersAt; infer_instance

theorem callerMembersAt_of_members (eps : List GoString) (Γ : DistView) :
    membersAt (GF := GF) eps Γ ⊢ callerMembersAt eps Γ := by
  unfold membersAt callerMembersAt
  iintro H
  iapply (BigSepL.bigSepL_mono (fun {_ _} _ => ?_)) $$ H
  iintro ⟨%mid, Ha⟩
  iexists mid
  iapply callerAddrAt_of_addr $$ Ha

theorem callerMembersAt_authOn (eps : List GoString) (Γ : DistView) (ha : Γ.auth = true) :
    callerMembersAt (GF := GF) eps Γ ⊢ membersAt eps Γ := by
  unfold callerMembersAt membersAt
  iintro H
  iapply (BigSepL.bigSepL_mono (fun {_ _} _ => ?_)) $$ H
  iintro ⟨%mid, Ha⟩
  iexists mid
  iapply callerAddrAt_authOn _ Γ mid ha $$ Ha

end view

end Perennial.EtcdGrove.etcd_dist
end
