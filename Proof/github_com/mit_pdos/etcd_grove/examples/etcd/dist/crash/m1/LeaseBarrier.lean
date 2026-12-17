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
