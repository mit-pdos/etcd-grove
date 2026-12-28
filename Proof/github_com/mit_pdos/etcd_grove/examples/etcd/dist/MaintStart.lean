/- Install one service for a member before it starts. The indexed member
address survives a restart and the clients share the same table. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintClientView
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintHashAgree
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.ClusterStartClock

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProofMode Net CorruptionCheck
open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3 etcdstart leasetiming

variable {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
  [GoGlobalContext] [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The same committed log for all members, fixed before any server
has a local storage registry or a heap. Member `mid` serves `Range` at its KV floor `kf mid`. -/
abbrev maintAddrAt (kf : w64 → Option GName) (c : ClusterNames) (a : GoString) (mid : w64) : IProp GF :=
  etcdAddrAtMaintW a c.view none mid (hashAnswerOk ⟨c.γ, [], W64 0⟩ c.γk) (kvFloorSeen (kf mid))

/-- `a` is the address of some member, with some floor: what the Maintenance clients need. -/
abbrev maintAddrAny (c : ClusterNames) (a : GoString) : IProp GF :=
  iprop(∃ (mid : w64) (fl : Nat → IProp GF),
    etcdAddrAtMaintW a c.view none mid (hashAnswerOk ⟨c.γ, [], W64 0⟩ c.γk) fl)

theorem maintAddr_set (E : CoPset) (kf : w64 → Option GName) (c : ClusterNames) (a : GoString) (mid : w64) :
    ⊢ regCtx (Gg := G) -∗ addrUnset (Gg := G) a ={E}=∗ maintAddrAt (GF := GF) kf c a mid := by
  iintro #Hr Hu
  imod depSlots_alloc (Gg := G) E with ⟨%σ, #Hs⟩
  imod grpc_addr_set (Gg := G) (σ := σ) E a
    (etcdSvcMaintW (GF := GF) c.view none mid (hashAnswerOk ⟨c.γ, [], W64 0⟩ c.γk) (kvFloorSeen (kf mid)))
    $$ Hr Hs Hu with #Ha
  imodintro
  unfold maintAddrAt etcdAddrAtMaintW
  iexists σ
  iexact Ha

theorem maintClientsAt_start (kf : w64 → Option GName) (c : ClusterNames) (ns : List ClusterMember) :
    ⊢ regCtx (Gg := G) -∗ ([∗list] m ∈ ns, addrUnset (Gg := G) m.client) ={⊤}=∗
      [∗list] m ∈ ns, maintAddrAt (GF := GF) kf c m.client m.id := by
  induction ns with
  | nil =>
    iintro - -
    imodintro
    iempintro
  | cons m ns ih =>
    iintro #Hr Hs
    icases BigSepL.bigSepL_cons.1 $$ Hs with ⟨Ha, Hs⟩
    imod (maintAddr_set ⊤ kf c m.client m.id) $$ Hr Ha with #Hat
    imod ih $$ Hr Hs with #Hcs
    imodintro
    iapply BigSepL.bigSepL_cons.2
    iframe #

/-- The member's exact address as indexed by its boot predicate. -/
theorem maintClientsAt_member (kf : w64 → Option GName) (c : ClusterNames) (d : Deployment) (i : Nat) (m : Member)
    (hi : d.members[i]? = some m) :
    ([∗list] n ∈ cmsD d, maintAddrAt (GF := GF) kf c n.client n.id) ⊢
      maintAddrAt kf c ((d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client) (d.ids.getD i (W64 0)) := by
  obtain ⟨hid, hcl⟩ := members_getD_ids d i m hi
  rw [hid, hcl, cmsD_eq, BigSepL.bigSepL_map]
  iintro H
  iapply BigSepL.bigSepL_lookup hi $$ H

/-- The exact address precondition consumed by `wp_RunMaint_at`. -/
theorem maintClientsAt_eps (kf : w64 → Option GName) (c : ClusterNames) (d : Deployment) :
    ([∗list] n ∈ cmsD d, maintAddrAt (GF := GF) kf c n.client n.id) ⊢
      [∗list] a ∈ d.members.map Member.client, maintAddrAny c a := by
  rw [cmsD_eq, BigSepL.bigSepL_map, BigSepL.bigSepL_map]
  iintro H
  iapply (BigSepL.bigSepL_mono (fun {_ _} _ => ?_)) $$ H
  iintro Ha
  iexists _, _
  iexact Ha

theorem maintClientsAt_callers (kf : w64 → Option GName) (c : ClusterNames) (d : Deployment) :
    ([∗list] n ∈ cmsD d, maintAddrAt (GF := GF) kf c n.client n.id) ⊢
      callerMembersAt (d.members.map Member.client) c.view := by
  iintro H
  iapply callerMembersAt_of_maint _ c.view (hashAnswerOk (GF := GF) ⟨c.γ, [], W64 0⟩ c.γk)
  iapply maintClientsAt_eps kf c d $$ H

end Perennial.EtcdGrove.etcd_dist
end
