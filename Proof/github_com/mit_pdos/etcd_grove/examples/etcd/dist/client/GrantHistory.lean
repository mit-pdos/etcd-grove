module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageLeasesOn

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseGrantBarrier

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode etcd_dist go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

private theorem grantLog_append (P Q : List EntryModel) :
    srvGrantLog (P ++ Q) = srvGrantLog P ++ srvGrantLog Q := by
  unfold srvGrantLog logRevGrantIds
  rw [List.filter_append, List.filterMap_append]

/-- A lease present after a revocation would require a second grant of the same id. -/
private theorem missing_mono (k : KVNames) {P B : List EntryModel}
    (hp : P <+: B) (hn : (srvGrantLog B).Nodup) (id : w64)
    (hg : id ∈ srvGrantLog P) (ha : id ∉ (kvLeases k P).ids) :
    id ∉ (kvLeases k B).ids := by
  intro h
  obtain ⟨Q, rfl⟩ := hp
  obtain ⟨p, hmem, rfl⟩ := List.mem_map.mp h
  unfold kvLeases kvFold claimMask at hmem
  rw [claimMaskFrom_append, kvRaftOfOn_append] at hmem
  rcases kvRaftOfOn_table_mem _ _ _ _ p hmem with h | h
  · exact ha (List.mem_map.mpr ⟨p, h, rfl⟩)
  rw [grantLog_append] at hn
  exact absurd rfl ((List.nodup_append.1 hn).2.2 _ hg _ (srvGrantLog_claimMask h))

/-- A later listing either still shows the first grant, or yields a portable
prefix containing its grant and recording its subsequent disappearance. -/
theorem grantPast_first (γ : GName) (k : KVNames) (id : w64) :
    grantPast (GF := GF) γ k [] id ⊢ ∃ j : Nat, lease.lessorLb γ j ∗
      □ (∀ n : Nat, ∀ ids : List w64, ⌜j ≤ n⌝ -∗ lease.leaseIdsAt γ n ids ={⊤}=∗
        ⌜id ∈ ids⌝ ∨ ∃ B : List EntryModel, monoListLbOwn k.rlog B ∗
          ⌜id ∈ srvGrantLog B ∧ id ∉ (kvLeases k B).ids⌝) := by
  unfold grantPast grantListingFloor
  iintro ⟨%L, %hl, %j, #Hlb, #Hfloor⟩
  iexists j; iframe Hlb
  iintro !> %n %ids %hle #Hids
  imod Hfloor $$ %n %ids %hle Hids with ⟨%B, #HB, %hb⟩
  imodintro
  by_cases hi : id ∈ ids
  · ileft; ipureintro; exact hi
  iright; iexists B; iframe HB
  ipureintro
  refine ⟨?_, fun h => hi ((hb.2.2 id).mpr h)⟩
  obtain ⟨Q, rfl⟩ := hb.1
  rw [grantLog_append]
  exact List.mem_append_left _ hl.2

/-- The client can forget the log after it has obtained the post-grant floor. -/
theorem grantPast_missing (γ : GName) (k : KVNames)
    (P : List EntryModel) (id fresh : w64) (hg : id ∈ srvGrantLog P) (ha : id ∉ (kvLeases k P).ids) :
    grantPast (GF := GF) γ k P fresh ⊢ ∃ j : Nat, lease.lessorLb γ j ∗
      □ (∀ n : Nat, ∀ ids : List w64, ⌜j ≤ n⌝ -∗ lease.leaseIdsAt γ n ids ={⊤}=∗ ⌜id ∉ ids⌝) := by
  unfold grantPast grantListingFloor
  iintro ⟨%L, %hl, %j, #Hlb, #Hfloor⟩
  iexists j; iframe Hlb
  iintro !> %n %ids %hle #Hids
  imod Hfloor $$ %n %ids %hle Hids with ⟨%B, -, %hb⟩
  imodintro; ipureintro
  exact fun h => missing_mono k (hl.1.trans hb.1) hb.2.1 id hg ha ((hb.2.2 id).mp h)

end Perennial.EtcdGrove.etcd_dist_client
