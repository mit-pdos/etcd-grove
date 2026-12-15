/- A revocable listing observes a snapshot in the member's current lessor.
The local snapshot used by the run must follow the caller's requested-log
floor. The resulting observation becomes a floor for the next generation. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseServeMonoLinked

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseBootFloor

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.leaseview

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [pkg : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- A local floor indexed by the requested-log position. A later read of
the local history has the lease set of some prefix at least this long. -/
def listingFloor (k : KVNames) (localL : GName) (i : Nat) : IProp GF :=
  iprop(∃ j, lease.lessorLb localL j ∗
    □ ∀ (n : Nat) (ids : List w64), ⌜j ≤ n⌝ -∗ lease.leaseIdsAt localL n ids ={⊤}=∗
      ∃ P, monoListLbOwn k.rlog P ∗ markedAt localL k n P.length ∗
       ⌜i ≤ P.length ∧ validLog k P ∧ ∀ id, id ∈ ids ↔ id ∈ (kvLeases k P).ids⌝)

instance listingFloor_persistent (k : KVNames) (localL : GName) (i : Nat) :
    Persistent (listingFloor (GF := GF) k localL i) := by
  unfold listingFloor; infer_instance

theorem ids_observe (γ : GName) (k : KVNames) (localL : GName)
    (P : List EntryModel) (ids : List w64) (n : Nat) (hv : validLog k P)
    (he : ∀ id, id ∈ ids ↔ id ∈ (kvLeases k P).ids) :
    stable (GF := GF) γ k ∗ floorLive γ k localL ∗ monoListLbOwn k.rlog P ∗
      lease.leaseIdsAt localL n ids ∗ markedAt localL k n P.length ∗ notCrashed ⊢ |={⊤}=>
      notCrashed ∗ lease.leaseIdsAt γ P.length ids := by
  iintro ⟨#Hs, #Hf, #HP, #Hids, #Htag, Hnc⟩
  iunfold lease.leaseIdsAt at Hids
  icases Hids with ⟨%σ, %hids, #Hat⟩
  ihave #Hlocal : lease.leaseIdsAt (GF := GF) localL n (kvLeases k P).ids $$ []
  · iunfold lease.leaseIdsAt; iexists σ; iframe Hat
    ipureintro
    refine ⟨?_, fun id => (he id).symm.trans (hids.2 id)⟩
    unfold kvLeases kvFold
    exact kvRaftOfOn_table_nodup _ _ _ _ List.nodup_nil
  imod observe γ k localL P hv ⊤ CoPset.subseteq_top $$ [Hnc] with ⟨Hnc, #Hseen⟩
  · iframe Hf HP Hnc; iexists n; iframe Hlocal Htag
  imod stable_at γ k P hv ⊤ CoPset.subseteq_top $$ [$Hs $HP $Hseen] with #Hst
  imodintro; iframe Hnc
  iunfold lease.leaseIdsAt; iexists snap k P; iframe Hst
  ipureintro
  exact ⟨hids.1, fun id => (he id).trans (snap_mem k P id).symm⟩

/-- Split the lifetime of the unary RPC at its first and final steps. A
failed RPC has no successful observation to publish. -/
theorem leasesRun_live_at (γ : GName) (k : KVNames) (localL : GName)
    (ql : Loc) (ics : List GoFunc) :
    stable (GF := GF) γ k ∗ floorLive γ k localL ∗
      (□ ∀ i : Nat, seen γ i -∗ |NC={⊤}=> listingFloor k localL i) ∗
      leasesRun ql ics (GrpcSpec.md (etcdLeaseLeasesSpecLive localL)) ⊢
      leasesRun ql ics (GrpcSpec.md (etcdLeaseLeasesSpecLive γ)) := by
  unfold leasesRun grpcRunOkMd
  iintro ⟨#Hs, #Hf, #Hstart, #Hrun⟩
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HT, Hlc, Hctx, Hrc, Hd, Hch, HSpec⟩ HΨ
  iunfold grpcSpecAt at HSpec
  icases HSpec with ⟨%md, #Hmd, Hspec, Herr⟩
  iunfold etcdLeaseLeasesSpecLive, etcdLeaseLeasesSpecLiveW at Hspec
  icases Hspec with ⟨%i, #Hi, Hk⟩
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod stable_lb γ k i ⊤ CoPset.subseteq_top $$ [$Hs $Hi] with #Hseen
  imod Hstart $$ %i Hseen Hnc with ⟨Hnc, #Hfloor⟩
  iunfold listingFloor at Hfloor
  icases Hfloor with ⟨%j, #Hj, #Hlater⟩
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  iapply wp_ncfupd_post _ _ rfl
  iapply Hrun $$ %m %(fun x => iprop(|NC={⊤}=> Φ x)) %Ψe %ci %cd %dec %ui [HT Hlc Hctx Hrc Hd Hch Hk Herr]
  · iframe HT Hlc Hctx Hrc Hd Hch
    iunfold grpcSpecAt
    iexists md; iframe Hmd
    isplitr [Herr]
    rotate_left
    · iexact Herr
    iunfold etcdLeaseLeasesSpecLive, etcdLeaseLeasesSpecLiveW
    iexists j; iframe Hj
    iintro %resp ⟨%n, %hjn, #Hids⟩ Hnc
    imod Hlater $$ %n %resp.ids %hjn Hids with ⟨%P, #HP, #Htag, %hp⟩
    imod ids_observe γ k localL P resp.ids n hp.2.1 hp.2.2 $$ [$Hs $Hf $HP $Hids $Htag $Hnc] with ⟨Hnc, #Hids'⟩
    imodintro; iframe Hnc
    iapply Hk $$ %resp
    iexists P.length; iframe Hids'
    ipureintro; exact hp.1
  inext
  iintro %resp %err ⟨HT, Hout, He, #Hse⟩ Hnc
  by_cases he : err = GoInterface.nil
  · icases Hout $$ %he with ⟨%l, %m', %hresp, Hsend, HΦ⟩
    imod HΦ $$ Hnc with ⟨Hnc, HΦ⟩
    imodintro; iframe Hnc
    iapply HΨ; iframe HT He Hse
    iintro -
    iexists l, m'; iframe Hsend HΦ; ipureintro; exact hresp
  · imodintro; iframe Hnc
    iapply HΨ; iframe HT He Hse
    iintro %h; contradiction


variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [HasExt idIssueExt] [HasExt Net.netExt] [HasExt reflectExt] [go_etcd_io.raft.v3.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem listingFloor_of_server (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (Γ : DistView) (mid : w64)
    (hk : kvCongr ρ.kv Γ.kv) (hm : Γ.kv.lm = .revocable) :
    isServerReadM ρ.kv.au s E ρ.rd ∗ serveLeaseLink Γ mid E ∗
      server.memberTag E ρ.rd ∗ lease.lessorRdInv (mvcc.api.mvccLeases E.γ) ⊢
      □ ∀ i : Nat, seen (Γ.ls mid) i -∗ |NC={⊤}=> listingFloor Γ.kv (mvcc.api.mvccLeases E.γ) i := by
  have hn : Γ.kv.lm ≠ .none := by rw [hm]; decide
  simp only [serveLeaseLink, hn, ↓reduceIte, server.memberTag]
  iintro ⟨#Hrd, ⟨-, #Hlive, -⟩, ⟨%ht, #Hmonitor⟩, #Hri⟩
  let γl := mvcc.api.mvccLeases E.γ
  iintro !> %i #Hi Hnc
  imod local_floor (Γ.ls mid) Γ.kv γl i ⊤ CoPset.subseteq_top $$ [$Hlive $Hnc $Hi]
    with ⟨Hnc, %P, %j, %hp, #HP, #Hids, #Htag⟩
  iunfold markedAt at Htag
  rw [ite_eq_left hm]
  icases Htag with ⟨%A, #Htag, %hlen⟩
  iunfold lease.leaseIdsAt at Hids
  icases Hids with ⟨%σ,-,#Hat⟩
  ihave #Hlb := lease.lessorAt_lb γl j σ $$ Hat
  ihave ⟨#Hrl,#Hkv,-⟩ := leaseReadFacts s E ρ $$ Hrd
  imod authon.kvInvOn_c0 ρ.raft ρ.kv ⊤ (fun _ _ => CoPset.mem_full) $$ Hkv with %hc
  imod server.kvInv_startLog ρ.raft ρ.kv $$ Hkv with %hr
  have hr' : ρ.raft.raft.log = Γ.kv.rlog := hr.symm.trans hk.2.2.2.2.2.2.1
  imodintro; iframe Hnc
  iunfold listingFloor; iexists j; iframe Hlb
  iintro !> %n %ids %hjn #Hids
  imod leaseTags.read γl ρ.rd A j n ids hjn $$ [$Hmonitor $Hri $Htag $Hids]
    with ⟨%B,#HB,#Htag',%hb⟩
  imod leaseRequested_eqv ρ B hc $$ [$Hrl $Hkv $HB] with ⟨%L,%hl,#HL⟩
  imod requestedLength ρ.raft B L hl.1 $$ [$Hrl $HL] with %hlen'
  have heq : ρ.kv.lm = Γ.kv.lm := hk.2.2.2.2.2.2.2.2.1
  have hv : validLog Γ.kv L := by
    rw [heq] at hl
    exact ⟨fun h => h ▸ hl.2.1,hl.2.2.1⟩
  have hle : i ≤ L.length := by
    rw [hlen']
    exact Nat.le_trans hp.1 (Nat.le_trans hlen (opsOf_prefix (hb.1.map EntryModel.toLE)).length_le)
  have he : ∀ id, id ∈ ids ↔ id ∈ (kvLeases Γ.kv L).ids := by
    have hb := hb.2
    rw [ht.2, List.nil_append,hl.2.2.2,kvLeases_kvCongr hk L] at hb
    exact hb
  iunfold srvReqLogLb at HL
  rw [hr']
  imodintro; iexists L; iframe HL
  isplitr
  · iunfold markedAt; rw [ite_eq_left hm]
    iexists B; iframe Htag'; ipureintro; exact Nat.le_of_eq hlen'
  ipureintro; exact ⟨hle,hv,he⟩

theorem leasesRun_live (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (Γ : DistView) (mid : w64) (ql : Loc) (ics : List GoFunc)
    (hk : kvCongr ρ.kv Γ.kv) (hm : Γ.kv.lm = .revocable) :
    isServerReadM ρ.kv.au s E ρ.rd ∗ serveLeaseLink Γ mid E ∗
      server.memberTag E ρ.rd ∗ lease.lessorRdInv (mvcc.api.mvccLeases E.γ) ∗
      leasesRun ql ics (GrpcSpec.md (etcdLeaseLeasesSpecLive (mvcc.api.mvccLeases E.γ))) ⊢
      leasesRun ql ics (GrpcSpec.md (etcdLeaseLeasesSpecLive (Γ.ls mid))) := by
  iintro ⟨#Hrd, #Hlink, #Htag, #Hri, #Hrun⟩
  ihave #Hfloor := listingFloor_of_server s E ρ Γ mid hk hm $$ [$Hrd $Hlink $Htag $Hri]
  have hn : Γ.kv.lm ≠ .none := by rw [hm]; decide
  simp only [serveLeaseLink, hn, ↓reduceIte]
  icases Hlink with ⟨#Hs, #Hlive, -⟩
  iapply leasesRun_live_at (Γ.ls mid) Γ.kv (mvcc.api.mvccLeases E.γ) ql ics
  iframe Hs Hlive Hfloor Hrun

end Perennial.EtcdGrove.etcd_dist.leaseview

#print axioms Perennial.EtcdGrove.etcd_dist.leaseview.leasesRun_live
