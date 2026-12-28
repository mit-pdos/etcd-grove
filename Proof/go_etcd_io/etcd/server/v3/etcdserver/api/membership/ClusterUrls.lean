/- Cluster mutex shared by voter snapshots and peer URL updates.
A policy on each member ID can admit several endpoint lists. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The URL policy can allow multiple endpoints per member. At equality with the
boot directory this is definitionally the original cluster lock. -/
def membership.rcLockInvAllowed (c : Loc) (RM : membership.RcSide GF) (γcv : GName)
    (allow : w64 → List GoString → Prop) : IProp GF :=
  iprop(∃ (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM),
    membership.memAt c (1 : Qp).half ms mem ∗
    ⌜GMap.size ms ≤ 2 ^ 62 ∧ ∀ k mm, mem !! k = some mm → allow k mm.peerURLs⌝ ∗
    ∃ (lid : w64) (rp : Loc) (rm : GMap w64 Bool), membership.rcLocalIDAddr c ↦□ lid ∗
      membership.rcRemovedAddr c ↦ rp ∗ rp ↦$ rm ∗ RM lid ms mem rm ∗ membership.rcVerSlot c γcv ∗
      membership.rcDgSlot c)

def membership.isRaftClusterAllowed (c : Loc) (RM : membership.RcSide GF) (allow : w64 → List GoString → Prop) :
    IProp GF :=
  iprop(∃ γcv : GName, (∃ γm, sync.isMutex γm (membership.rcMutexAddr c) (membership.rcLockInvAllowed c RM γcv allow)))

instance membership.isRaftClusterAllowed_persistent (c : Loc) (RM : membership.RcSide GF)
    (allow : w64 → List GoString → Prop) :
    Persistent (membership.isRaftClusterAllowed (GF := GF) c RM allow) := by
  unfold membership.isRaftClusterAllowed; infer_instance

theorem membership.isRaftClusterAllowed_fixed (c : Loc) (RM : membership.RcSide GF)
    (U : w64 → Option (List GoString)) :
    membership.isRaftClusterAllowed c RM (fun k urls => U k = some urls) =
      membership.isRaftClusterGU c RM U := rfl

/-- A voter snapshot needs the mutex but leaves its URL policy unchanged. -/
abbrev membership.VoterLock (GF : BundledGFunctors) := Loc → membership.RcSide GF → IProp GF

abbrev membership.allowedLock (allow : w64 → List GoString → Prop) : membership.VoterLock GF :=
  fun c RM => membership.isRaftClusterAllowed c RM allow

theorem membership.isRaftClusterG_allowed (c : Loc) (RM : membership.RcSide GF) :
    membership.isRaftClusterG c RM ⊢ ∃ allow, membership.isRaftClusterAllowed c RM allow := by
  unfold membership.isRaftClusterG
  iintro ⟨%U, H⟩
  iexists (fun k urls => U k = some urls)
  rw [membership.isRaftClusterAllowed_fixed]
  iexact H

end spec

end EtcdGrove
end Perennial
