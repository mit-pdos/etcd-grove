/- Lean-first. The received-snapshot step at the member and data store (I-S). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataSnapOps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.DataStoreKB

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3
open Perennial.EtcdGrove.Skel.Model (Img)
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- I-S. Recover the committed prefix for D64 from the file's own image
certificate. A positive index has a matching committed entry. -/
theorem recv_image_lb (γ : SrvRaft) (j : w64) (V : backend.Data) :
    srvImageM (GF := GF) γ j V ⊢
      ∃ C : List LogEntry, (skelK γ.cl).Clb C ∗ ⌜Img skelP C (dataOf V) ∧ metaIdx V = j⌝ := by
  iintro #Himg
  ihave %hv := srvImageM_meta_not_pre γ j V $$ Himg
  iunfold srvImageM at Himg
  iunfold srvImageOn at Himg
  icases Himg with ⟨-, (%hj | #Hp)⟩
  · iexists []
    isplitr
    · isimp only [skelK, skelClb]
      iapply isCommittedLogLb_nil γ.cl
    ipureintro
    refine ⟨(Img_dataOf_iff [] V).2 ?_, hv.1⟩
    rw [hv.1, hj]
    exact Nat.le_refl 0
  iunfold srvCIPair at Hp
  icases Hp with ⟨%C, %e, #Hlog, %hp⟩
  iexists C
  isimp only [skelK, skelClb]
  iframe Hlog
  ipureintro
  refine ⟨(Img_dataOf_iff C V).2 ?_, hv.1⟩
  rw [hv.1]
  have h := (List.getElem?_eq_some_iff.1 hp.2.1).1
  omega

/-- I-S. The live receive step. While the data store is open, join its
abstract half to the member's, insert the image at its certified index,
record the receipt in this store's generation and commit the same change
to the member. The WAL can use the persistent result directly. -/
theorem recv_member_record (γ : SrvRaft) (RH WH RU FU : IProp GF) (id : w64)
    (γw γd γc γt γa γsd γf : GName) (g : DataGB) (hg : gnAtB g γf)
    (WLb : Nat → IProp GF) (k : Nat) (j : w64) (V : backend.Data) (d : DA)
    (M : CoPset) (hN : (↑memberUN : CoPset) ⊆ M) :
    ⊢ memberInvU (GF := GF) (skelK γ.cl) RH WH RU FU γ.cl id γw γd γc γt γa -∗
      snapAvailR γa k -∗ srvImageM γ j V -∗ snapSaved γsd j -∗
      dataAbsU γd (1 : Qp).half d -∗ recRowB g.γrc γf WLb d -∗
      |NC={M}=> (dataAbsU γd (1 : Qp).half (daRecv (uint.nat j) V d) ∗
        recRowB g.γrc γf WLb (daRecv (uint.nat j) V d) ∗
        snapAvailR γa (uint.nat j) ∗ □ bkImage.srvSnapSd γsd γf j) := by
  iintro #Hmi #Hav #Himg #Hsaved Hd Hrow Hnc
  icases recv_image_lb γ j V $$ Himg with ⟨%C, #Hlb, %hv⟩
  ihave Hau := serve_recv (skelK γ.cl) (skelK_Clb_cmp γ.cl) RH WH RU FU γ.cl id
    γw γd γc γt γa (uint.nat j) k V (dataOf V) C M hN $$ Hmi Hav Hlb
  ihave Hacc := osAUncX_unfold _ _ _ M $$ Hau
  unfold osAUncXPre
  imod Hacc $$ Hnc with ⟨%x, Hα, Hnc, Hcl⟩
  icases dataAbsU_agree γd _ _ _ _ $$ Hα Hd with %hx
  subst x
  iunfold dataAbsU at Hα Hd
  imod ghostVar_update_halves (daRecv (uint.nat j) V d) γd _ _ $$ Hα Hd with ⟨Hα, Hd⟩
  imod recRowB_daRecv g.γrc γf WLb j V d (gnAtB_rcAtF hg) $$ Hrow with ⟨Hrow, #Hrec⟩
  icases Hcl with ⟨-, Hco⟩
  imod Hco $$ %() [Hα] with #Hav'
  · isplitr
    · ipureintro
      exact recvPre_of_da γ.cl C _ V d hv.1 (by rw [hv.2]; exact Nat.le_refl _)
    iunfold dataAbsU; iexact Hα
  imodintro
  iunfold dataAbsU
  iframe Hnc Hd Hrow Hav'
  iintro !>
  iapply srvSnapSd_of_rec γsd γf j $$ [$Hrec $Hsaved]

end Perennial.EtcdGrove.etcd_dist.Skel
