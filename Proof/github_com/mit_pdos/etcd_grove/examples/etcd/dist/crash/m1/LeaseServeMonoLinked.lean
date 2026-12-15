/- At the first step of a listing, replay the caller's stable grant witnesses
against the member's current lessor. A single live-generation token covers
the entire conversion and is returned before the handler runs. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeOffLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseMemberFloor

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.leaseview

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [pkg : go_etcd_io.etcd.server.v3.lease.Assumptions]

theorem grants_local (γ : GName) (k : KVNames) (localL : GName)
    (hm : k.lm = .mono) (G : List w64) :
    stable (GF := GF) γ k ∗ floorLive γ k localL ∗ lease.lessorModeIs localL true ∗
      notCrashed ∗ ([∗list] id ∈ G, ∃ i : Nat, lease.leaseGrantedAt γ i id) ⊢
      |={⊤}=> notCrashed ∗ [∗list] id ∈ G, ∃ j : Nat, lease.leaseGrantedAt localL j id := by
  induction G with
  | nil =>
    iintro ⟨-, -, -, Hnc, -⟩
    imodintro; iframe Hnc
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | cons id G ih =>
    iintro ⟨#Hs, #Hf, #Hm, Hnc, HG⟩
    icases BigSepL.bigSepL_cons.1 $$ HG with ⟨⟨%i, #Hi⟩, HG⟩
    imod granted_local γ k localL i id hm ⊤ CoPset.subseteq_top CoPset.subseteq_top
      $$ [$Hs $Hf $Hm $Hnc $Hi] with ⟨Hnc, Hj⟩
    imod ih $$ [$Hs $Hf $Hm $Hnc $HG] with ⟨Hnc, HG⟩
    imodintro; iframe Hnc
    iapply BigSepL.bigSepL_cons.2
    iframe Hj HG

theorem leasesRun_mono (γ : GName) (k : KVNames) (localL : GName)
    (ql : Loc) (ics : List GoFunc) (hm : k.lm = .mono) :
    stable (GF := GF) γ k ∗ floorLive γ k localL ∗ lease.lessorModeIs localL true ∗
      leasesRun ql ics (GrpcSpec.md (etcdLeaseLeasesSpec localL)) ⊢
      leasesRun ql ics (GrpcSpec.md (etcdLeaseLeasesSpec γ)) := by
  unfold leasesRun grpcRunOkMd
  iintro ⟨#Hs, #Hf, #Hm, #Hrun⟩
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HT, Hlc, Hctx, Hrc, Hd, Hch, HSpec⟩ HΨ
  iunfold grpcSpecAt at HSpec
  icases HSpec with ⟨%md, #Hmd, Hspec, Herr⟩
  iunfold etcdLeaseLeasesSpec, etcdLeaseLeasesSpecW at Hspec
  icases Hspec with ⟨%G, HG, Hk⟩
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod grants_local γ k localL hm G $$ [$Hs $Hf $Hm $Hnc $HG] with ⟨Hnc, HG⟩
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  iapply Hrun $$ %m %Φ %Ψe %ci %cd %dec %ui [HT Hlc Hctx Hrc Hd Hch HG Hk Herr] HΨ
  iframe HT Hlc Hctx Hrc Hd Hch
  iunfold grpcSpecAt
  iexists md
  iframe Hmd
  isplitr [Herr]
  rotate_left
  · iexact Herr
  iunfold etcdLeaseLeasesSpec, etcdLeaseLeasesSpecW
  iexists G
  iframe HG Hk

end Perennial.EtcdGrove.etcd_dist.leaseview
