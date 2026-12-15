/- Publish a successful grant against the stable member history before
returning its reply. The receipt fixes the physical prefix and lease table. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseBootFloor
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.GrantReceipt
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseBarrier
@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [pkg : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [HasExt idIssueExt] [HasExt Net.netExt] [HasExt reflectExt] [go_etcd_io.raft.v3.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions] [go_etcd_io.etcd.client.v3.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem grantSeen (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView) (mid id ttl : w64)
    (hk : kvCongr ρ.kv Γ.kv) (hm : Γ.kv.lm ≠ .none) :
    isServerReadM ρ.kv.au s E ρ.rd ∗ serveLeaseLink Γ mid E ∗ grantReceipt E ρ id ttl ∗ notCrashed ⊢
      |={⊤}=> notCrashed ∗ ∃ L, ⌜leaseview.validLog Γ.kv L ∧ id ∈ (kvLeases Γ.kv L).ids ∧
          (Γ.kv.lm = .revocable → (id,ttl) ∈ kvLeases Γ.kv L)⌝ ∗
        monoListLbOwn Γ.kv.rlog L ∗ leaseview.seen (Γ.ls mid) L.length := by
  simp only [serveLeaseLink, hm, ↓reduceIte, grantReceipt]
  iintro ⟨#Hrd, ⟨#Hs, #Hlive, %hrow⟩, ⟨%P, #HP, %hp, #Hids⟩, Hnc⟩
  ihave ⟨#Hrl, #Hkv, %hrows⟩ := leaseReadFacts s E ρ $$ Hrd
  have heq : ρ.kv.lm = Γ.kv.lm := hk.2.2.2.2.2.2.2.2.1
  have hlg : E.lg = true := apply.AEnv.lg_true_of_lm (by rw [← hrows, heq]; exact hm)
  imod authon.kvInvOn_c0 ρ.raft ρ.kv ⊤ (fun _ _ => CoPset.mem_full) $$ Hkv with %hc
  imod server.kvInv_startLog ρ.raft ρ.kv $$ Hkv with %hr
  have hr' : ρ.raft.raft.log = Γ.kv.rlog := hr.symm.trans hk.2.2.2.2.2.2.1
  imod leaseRequested_eqv ρ P hc $$ [$Hrl $Hkv $HP] with ⟨%L, %h, #HL⟩
  obtain ⟨he,hl⟩ := h
  rw [heq] at hl hp
  have hv : leaseview.validLog Γ.kv L := ⟨fun h => h ▸ hl.1, hl.2.1⟩
  have ht := hl.2.2.trans (kvLeases_kvCongr hk L)
  rw [ht] at hp
  rw [ht]
  imod published_mark E ρ.rd Γ.kv P L he hlg hrow $$ [$Hrl $HL $Hids] with #Hids
  iunfold srvReqLogLb at HL
  rw [hr']
  imod leaseview.observe (Γ.ls mid) Γ.kv (mvcc.api.mvccLeases E.γ) L hv ⊤ (fun _ _ => CoPset.mem_full)
      $$ [$Hlive $Hnc $HL $Hids] with ⟨Hnc, #Hseen⟩
  imodintro; iframe Hnc; iexists L; iframe HL Hseen
  ipureintro; exact ⟨hv, hp.2.2⟩

theorem grantObserve_mono (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView) (mid : w64)
    (hk : kvCongr ρ.kv Γ.kv) (hm : Γ.kv.lm = .mono) (m : w64 × w64) :
    isServerReadM ρ.kv.au s E ρ.rd ∗ serveLeaseLink Γ mid E ⊢
      grantObserve E ρ (fun _ id => iprop(∃ i : Nat, lease.leaseGrantedAt (Γ.ls mid) i id)) m := by
  unfold grantObserve
  iintro ⟨#Hrd, #Hlink⟩
  iexists []
  isplitr
  · ileft; ipureintro; rfl
  iintro !> %id - #Hr Hnc
  have hn : Γ.kv.lm ≠ .none := by rw [hm]; decide
  imod grantSeen s E ρ Γ mid id m.1 hk hn $$ [$Hrd $Hlink $Hr $Hnc] with ⟨Hnc, %L, %hl, #HL, #Hseen⟩
  simp only [serveLeaseLink, hn, ↓reduceIte]
  icases Hlink with ⟨#Hs, -⟩
  imod leaseview.stable_grant (Γ.ls mid) Γ.kv L hl.1 hm id hl.2.1 ⊤ (fun _ _ => CoPset.mem_full)
    $$ [$Hs $HL $Hseen] with #Hg
  imodintro; iframe Hnc; iexists L.length; iexact Hg

theorem grantObserve_live (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView) (mid : w64)
    (hk : kvCongr ρ.kv Γ.kv) (hm : Γ.kv.lm = .revocable) (m : w64 × w64) :
    isServerReadM ρ.kv.au s E ρ.rd ∗ serveLeaseLink Γ mid E ⊢
      grantObserve E ρ (fun req id => iprop(∃ (i : Nat) (l : Loc),
        lease.leaseLiveFrom (Γ.ls mid) i id l ∗ lease.leaseReqIs (Γ.ls mid) id req.1)) m := by
  unfold grantObserve
  iintro ⟨#Hrd, #Hlink⟩
  iexists []
  isplitr
  · ileft; ipureintro; rfl
  iintro !> %id - #Hr Hnc
  have hn : Γ.kv.lm ≠ .none := by rw [hm]; decide
  imod grantSeen s E ρ Γ mid id m.1 hk hn $$ [$Hrd $Hlink $Hr $Hnc] with ⟨Hnc, %L, %hl, #HL, #Hseen⟩
  simp only [serveLeaseLink, hn, ↓reduceIte]
  icases Hlink with ⟨#Hs, -⟩
  imod leaseview.stable_grant_live (Γ.ls mid) Γ.kv L hl.1 hm id m.1 (hl.2.2 hm) ⊤ (fun _ _ => CoPset.mem_full)
    $$ [$Hs $HL $Hseen] with ⟨⟨%l, #Hg⟩, #Ht⟩
  imodintro; iframe Hnc; iexists L.length, l; iframe Hg Ht

/-- Compare the caller's earlier observation with the requested log published
by this grant. The lease observation remains usable across a member restart. -/
theorem grantObserve_past (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView) (mid : w64)
    (hk : kvCongr ρ.kv Γ.kv) (hm : Γ.kv.lm = .revocable) (P : List EntryModel) (m : w64 × w64) :
    isServerReadM ρ.kv.au s E ρ.rd ∗ serveLeaseLink Γ mid E ∗
      (⌜P = []⌝ ∨ monoListLbOwn Γ.kv.rlog P) ⊢
      grantObserve E ρ (fun _ id => grantPast (Γ.ls mid) Γ.kv P id) m := by
  unfold grantObserve
  iintro ⟨#Hrd, #Hlink, #Hprior⟩
  iexists P
  isplitr
  · icases Hprior with (%he | #HP)
    · ileft; ipureintro; exact he
    iright
    rw [hk.2.2.2.2.2.2.1]
    iframe HP
    ipureintro; exact hk.2.2.2.2.2.2.2.2.1.trans hm
  iintro !> %id %hf #Hr Hnc
  have hn : Γ.kv.lm ≠ .none := by rw [hm]; decide
  imod grantSeen s E ρ Γ mid id m.1 hk hn $$ [$Hrd $Hlink $Hr $Hnc] with ⟨Hnc, %L, %hl, #HL, #Hseen⟩
  have hg := leaseview.granted Γ.kv L id hl.2.1
  ihave %hp : iprop(⌜P <+: L⌝) $$ []
  · icases Hprior with (%he | #HP)
    · ipureintro; rw [he]; exact List.nil_prefix
    iapply leaseview.barrier_prefix Γ.kv P L id hf hg $$ [$HP $HL]
  simp only [serveLeaseLink, hn, ↓reduceIte]
  icases Hlink with ⟨#Hs, -⟩
  imod leaseview.stable_at (Γ.ls mid) Γ.kv L hl.1 ⊤ CoPset.subseteq_top
    $$ [$Hs $HL $Hseen] with #Hat
  ihave #Hlb := lease.lessorAt_lb _ _ _ $$ Hat
  imodintro; iframe Hnc
  iunfold grantPast; iexists L
  isplitr
  · ipureintro; exact ⟨hp, hg⟩
  iapply leaseview.stable_listing_floor (Γ.ls mid) Γ.kv hm L L List.prefix_rfl $$ [$Hs $HL $Hlb]

theorem leaseview.stable_zero (γ : GName) (k : KVNames) :
    leaseview.stable (GF := GF) γ k ⊢ |={⊤}=> lease.lessorLb γ 0 := by
  unfold leaseview.stable lease.lessorLb leaseview.histInv
  iintro ⟨%r, #Hp, -, #Hi, -⟩
  iinv Hi with ⟨%M, >%hm, >#HM, >#Hcap, >Hh⟩ Hcl
  ihave #Hlb := monoListLbOwn_get r.1 1 _ $$ Hh
  imod Hcl $$ [Hh] with -
  · inext; iexists M; iframe HM Hcap Hh; ipureintro; exact hm
  imodintro; iexists r, leaseview.history k M; iframe Hp Hlb
  ipureintro; rw [leaseview.history_length]; omega
