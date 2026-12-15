/- Select the grant observation for each invocation, before entering the
handler. Retrying the call reuses only a persistent log lower bound. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseGrantBarrier
@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
  [EM : EtcdModel GF]

def grantBothV (γ : GName) (k : KVNames) :
    w64 × w64 → (LeaseGrantRespM → IProp GF) → IProp GF :=
  fun req Φ => iprop(etcdLeaseGrantSpecLiveV γ k req Φ ∨ leaseGrantBarrierV γ k req Φ)

theorem grantRun_both (γ : GName) (k localK : KVNames) (hk : kvCongr localK k)
    (mh : val) (srv : GoInterface) (ics : List GoFunc) :
    grpcRunOkMd (GF := GF) (Req := pbLeaseGrantRequest) (Rep := pbLeaseGrantResponse)
      mh srv ics (GrpcSpec.md (leaseRightPre localK (etcdLeaseGrantSpecLive γ))) ∗
    (□ ∀ P : List EntryModel, (⌜P = []⌝ ∨ monoListLbOwn k.rlog P) -∗
      grpcRunOkMd (Req := pbLeaseGrantRequest) (Rep := pbLeaseGrantResponse) mh srv ics
        (GrpcSpec.md (leaseRightPre localK (etcdLeaseGrantSpecGR
          (fun _ id => grantPast γ k P id) (fun m => m.2 = W64 0))))) ⊢
      grpcRunOkMd (Req := pbLeaseGrantRequest) (Rep := pbLeaseGrantResponse)
        mh srv ics (leaseSpecMd (grantBothV γ k)) := by
  unfold grpcRunOkMd
  iintro ⟨#Hplain, #Hpast⟩
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HT, Hlc, Hctx, Hrc, Hd, Hch, HSpec⟩ HΨ
  iunfold grpcSpecAt at HSpec
  icases HSpec with ⟨%md, #Hmd, Hspec, Herr⟩
  iunfold grantBothV at Hspec
  icases Hspec with (Hspec | Hspec)
  · iapply Hplain $$ %m %Φ %Ψe %ci %cd %dec %ui [HT Hlc Hctx Hrc Hd Hch Hspec Herr] HΨ
    iframe HT Hlc Hctx Hrc Hd Hch
    iunfold grpcSpecAt
    iexists md; iframe Hmd
    isplitr [Herr]
    · have h := etcdLeaseGrantSpecLiveV_M (Gg := hG.goose_globalGS) (EM := EM) γ k localK hk m Φ
      unfold leaseRightPre at h
      unfold leaseRightPre etcdLeaseGrantSpecLive
      iapply h $$ Hspec
    · iexact Herr
  · iunfold leaseGrantBarrierV at Hspec
    icases Hspec with ⟨#HKR, %hr, %P, #HP, H⟩
    ihave #Hrun := Hpast $$ %P HP
    iapply Hrun $$ %m %Φ %Ψe %ci %cd %dec %ui [HT Hlc Hctx Hrc Hd Hch H Herr] HΨ
    iframe HT Hlc Hctx Hrc Hd Hch
    iunfold grpcSpecAt
    iexists md; iframe Hmd
    isplitr [Herr]
    · unfold leaseRightPre etcdLeaseGrantSpecGR etcdLeaseGrantSpecGRW etcdLeaseGrantSpecGW
      rw [kvLeaseRight_kvCongr hk]
      iframe HKR
      isplitr
      · ipureintro; exact hr
      iintro %r - - HG
      iapply H $$ %r HG
    · iexact Herr

end Perennial.EtcdGrove.etcd_dist
