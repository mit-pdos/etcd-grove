module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup.catchupMissing
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup.grant
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup.leases
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup.listed
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_leasecatchup

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup.Assumptions]


/-- Extract the listing registration used by the revocable catch-up client. -/
theorem bridge_listing (γn : NetNames GF) (s : Loc) (id : w64) (ρ : ReqNames) (E : apply.AEnv GF)
    (cid mid : w64) (R : v3rpc.WSrv GF) (b c : GoString) (γ : SrvRaft) :
    cluster3.memberAt γn s id ρ E cid mid R b c γ .revocable ⊢
      isGrpcRpc b go!"/etcdserverpb.Lease/LeaseLeases" (etcdLeaseLeasesSpecLive (mvcc.api.mvccLeases E.γ)) := by
  iintro #Hm
  iunfold cluster3.memberAt at Hm
  icases Hm with ⟨#Hb, -⟩
  iunfold cluster3.memberRegs at Hb
  icases Hb with ⟨#Hs, -⟩
  isimp only [cluster3.servedRegs, etcdstart.etcdLeaseGrantPastAt] at Hs
  icases Hs with ⟨-, -, -, #HL⟩
  iframe #

/-- The local grant handler also accepts the client's prefix. -/
theorem bridge_grant (γn : NetNames GF) (s : Loc) (id : w64) (ρ : ReqNames) (E : apply.AEnv GF)
    (cid mid : w64) (R : v3rpc.WSrv GF) (b c : GoString) (γ : SrvRaft) :
    cluster3.memberAt γn s id ρ E cid mid R b c γ .revocable ⊢
      isGrpcRpc b go!"/etcdserverpb.Lease/LeaseGrant" (catchupGrant E ρ) := by
  iintro #Hm
  iunfold cluster3.memberAt at Hm
  icases Hm with ⟨#Hb, -⟩
  iunfold cluster3.memberRegs at Hb
  icases Hb with ⟨#Hs, -⟩
  isimp only [cluster3.servedRegs, etcdstart.etcdLeaseGrantPastAt] at Hs
  icases Hs with ⟨-, #HG, -⟩
  iExactEq HG; rfl

set_option maxHeartbeats 1200000 in
theorem catchupMissing.wp_proof
    (wp_grant : grant.spec (GF := GF) (hG := hG))
    (wp_leases : leases.spec (GF := GF) (hG := hG))
    (wp_listed : listed.spec (GF := GF) (hG := hG)) :
    catchupMissing.spec (GF := GF) (hG := hG) := by
  intro cl V ρ E id P hAs hg ha
  wp_start as ⟨Hlt, #Hnc, #HG, #HL, #HKR, #HP⟩
  (try wp_auto)
  wp_apply (wp_grant cl (W64 1) [clusterCfg.Bridge1'] V (catchupGrant E ρ)
      (fun m => etcd_dist.grantPast (mvcc.api.mvccLeases E.γ) ρ.kv P m.id))
      $$ [$Hlt] as %g %gerr ⟨Hlt,Hg⟩
  · iframe #
    isplitl; rotate_left; · ipureintro; exact hAs
    imodintro; inext
    iunfold catchupGrant
    iright
    iunfold etcd_dist.leaseGrantBarrierV
    iframe HKR
    isplitr
    · ipureintro; rfl
    iexists P
    isplitr
    · iright; iexact HP
    iintro %m H; iexact H
  icases Hg with (⟨%Hgerr, %m, -, Hpast⟩ | %Hfail)
  rotate_left
  · cases gerr with
    | nil => exact absurd rfl Hfail
    | ok ei => ?_
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Hgerr
  icases etcd_dist_client.grantPast_missing _ ρ.kv P id m.id hg ha $$ Hpast with ⟨%j, #Hlb, #Hgone⟩
  (try wp_auto)
  wp_apply (wp_leases cl [clusterCfg.Bridge1'] V (etcdLeaseLeasesSpecLive (mvcc.api.mvccLeases E.γ))
      (fun m => iprop(∃ k : Nat, ⌜j ≤ k⌝ ∗ lease.leaseIdsAt (mvcc.api.mvccLeases E.γ) k m.ids)))
    $$ [$Hlt] as %ls %lerr ⟨Hlt,Hls⟩
  · iframe #
    isplitl; rotate_left; · ipureintro; exact hAs
    imodintro; inext
    iunfold etcdLeaseLeasesSpecLive, etcdLeaseLeasesSpecLiveW
    iexists j
    iframe Hlb
    iintro %m H; iexact H
  icases Hls with (⟨%Hlerr, %m, %sl, #Hslf, #Hsl, %k, %Hjk, #Hids⟩ | %Hfail)
  · subst Hlerr
    imod Hgone $$ %k %m.ids %Hjk Hids with %hout
    (try wp_auto)
    wp_apply (wp_listed ls sl m.ids id) $$ []
    · iframe #
    rw [decide_eq_false hout]
    (try wp_auto)
    iapply HΦ; iframe Hlt
  · cases lerr with
    | nil => exact absurd rfl Hfail
    | ok ei => ?_
    (try wp_auto)
    iapply HΦ; iframe Hlt

end proof

end etcd_leasecatchup
end EtcdGrove
end Perennial
