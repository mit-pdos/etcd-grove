/- A fresh grant orders two observations from different members. The first
member's missing id was previously granted, so it cannot reappear in a
suffix of the same committed log. No assumption on clock progress is needed. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseStableView
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseGrantBarrier
@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.leaseview

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts]

theorem missing_mono (k : KVNames) (hm : k.lm = .revocable) {P B : List EntryModel}
    (hp : P <+: B) (hn : (srvGrantLog B).Nodup) (id : w64)
    (hg : id ∈ srvGrantLog P) (ha : id ∉ (kvLeases k P).ids) :
    id ∉ (kvLeases k B).ids := by
  intro h
  obtain ⟨p, hmem, rfl⟩ := List.mem_map.mp h
  have hv : validLog k B := ⟨fun h => by simp [hm] at h, fun _ => hn⟩
  exact ha (List.mem_map.mpr ⟨p, rev_mem k hp hm hv p hg hmem, rfl⟩)

variable [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
  [go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- The fresh id is in the second member's log. Its grant did not occur
in the first observed prefix, so the two prefixes compare in only one direction. -/
theorem barrier_prefix (k : KVNames) (P B : List EntryModel) (fresh : w64)
    (hf : fresh ∉ srvGrantLog P) (hb : fresh ∈ srvGrantLog B) :
    monoListLbOwn (GF := GF) k.rlog P ∗ monoListLbOwn k.rlog B ⊢ ⌜P <+: B⌝ := by
  iintro ⟨#HP, #HB⟩
  ihave %hc := mono_list_lb_valid k.rlog P B $$ HP HB
  ipureintro
  exact hc.resolve_right fun h => hf ((grantLog_prefix h).subset hb)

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
  exact ⟨(grantLog_prefix hb.1).subset hl.2, fun h => hi ((hb.2.2 id).mpr h)⟩

/-- The client can forget the log after it has obtained the post-grant floor. -/
theorem grantPast_missing (γ : GName) (k : KVNames) (hm : k.lm = .revocable)
    (P : List EntryModel) (id fresh : w64) (hg : id ∈ srvGrantLog P) (ha : id ∉ (kvLeases k P).ids) :
    grantPast (GF := GF) γ k P fresh ⊢ ∃ j : Nat, lease.lessorLb γ j ∗
      □ (∀ n : Nat, ∀ ids : List w64, ⌜j ≤ n⌝ -∗ lease.leaseIdsAt γ n ids ={⊤}=∗ ⌜id ∉ ids⌝) := by
  unfold grantPast grantListingFloor
  iintro ⟨%L, %hl, %j, #Hlb, #Hfloor⟩
  iexists j; iframe Hlb
  iintro !> %n %ids %hle #Hids
  imod Hfloor $$ %n %ids %hle Hids with ⟨%B, -, %hb⟩
  imodintro; ipureintro
  exact fun h => missing_mono k hm (hl.1.trans hb.1) hb.2.1 id hg ha ((hb.2.2 id).mp h)

/-- Translate the grant's published position to a lower bound on all later listings,
even when a different generation of the member answers the listing. -/
theorem stable_listing_floor (γ : GName) (k : KVNames) (hm : k.lm = .revocable)
    (P L : List EntryModel) (hp : P <+: L) :
    stable (GF := GF) γ k ∗ monoListLbOwn k.rlog L ∗ lease.lessorLb γ L.length ⊢
      grantListingFloor γ k P := by
  unfold stable histInv grantListingFloor
  iintro ⟨⟨%r, #Hp, -, #Hi, -⟩, #HL, #Hlb⟩
  iexists L.length; iframe Hlb
  iintro !> %n %ids %hle #Hids
  iunfold lease.leaseIdsAt at Hids
  icases Hids with ⟨%σ, %hs, #Hat⟩
  ihave #Hx := at_idx γ r n σ $$ [$Hp $Hat]
  iinv Hi with ⟨%M, >%hv, >#HM, >#Hcap, >Hh⟩ Hcl
  ihave %hx := mono_list_auth_idx_lookup r.1 1 _ _ _ $$ Hh Hx
  imod Hcl $$ [Hh] with -
  · inext; iexists M; iframe HM Hcap Hh; ipureintro; exact hv
  have h := (List.getElem?_eq_some_iff.mp hx).choose
  rw [history_length] at h
  have hlen : (M.take n).length = n := by rw [List.length_take, Nat.min_eq_left (by omega)]
  ihave #HB := monoListLbOwn_le _ (List.take_prefix n M) $$ HM
  ihave %hc := mono_list_lb_valid k.rlog L (M.take n) $$ HL HB
  have hle' : L <+: M.take n := by
    rcases hc with hpre | hpre
    · exact hpre
    · have := hpre.length_le
      have heq := hpre.eq_of_length (by omega)
      rw [heq]; exact List.prefix_rfl
  imodintro; iexists M.take n; iframe HB
  ipureintro
  rw [snapshot_at k M n σ hx] at hs
  exact ⟨hp.trans hle', (hv.prefix (List.take_prefix n M)).2 hm,
    fun u => (hs.2 u).trans (snap_mem _ _ _)⟩

end Perennial.EtcdGrove.etcd_dist.leaseview
