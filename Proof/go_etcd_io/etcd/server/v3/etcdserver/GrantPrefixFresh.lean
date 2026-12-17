/- Compare the id held by a caller of LeaseGrant with a previously observed
request-log prefix before handing the id to the proposal. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.GrantReceipt
@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [go.Semantics] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem grantIdOwn_fresh (γ : ServerRaftNames) (k : KVNames) (rq : apply.IRRModel)
    (P : List EntryModel) (id : w64) (hm : k.lm = .revocable)
    (hg : rqRevGrantId k.lm rq = some id) :
    kvInv (GF := GF) γ k ∗ monoListLbOwn k.rlog P ∗ grantIdOwn k rq ⊢
      |={⊤}=> grantIdOwn k rq ∗ ⌜id ∉ srvGrantLog P⌝ := by
  iintro ⟨#Hinv, #Hlb, Hg⟩
  by_cases hin : id ∈ srvGrantLog P
  · iunfold kvInv at Hinv
    icases Hinv with ⟨#Hinv, -⟩
    iinv Hinv with >Hi Hclose
    icases Hi with ⟨%L, HL, -, -, %Hok, -, HG, -⟩
    have hr : k.rlog = γ.raft.log := Hok.2.2.2.2.2.2.1
    iunfold srvRLog at HL
    isimp only [hr] at Hlb
    ihave %Hp := mono_list_auth_lb_valid γ.raft.log _ L P $$ HL Hlb
    iunfold kvGrantDepM at HG
    icases HG with ⟨HG, -⟩
    iunfold kvGrantIds at HG
    icases HG with ⟨%U, %hu, HUs⟩
    iunfold grantIdOwn at Hg
    isimp only [hg] at Hg
    icases Hg with ⟨%u, %hgu, Hu⟩
    have hin' : id ∈ logRevGrantIds k.lm L := by
      rw [hm]
      obtain ⟨e, he, hid⟩ := List.mem_filterMap.mp hin
      exact List.mem_filterMap.mpr ⟨e, Hp.2.subset (List.mem_filter.mp he).1, hid⟩
    rw [hu.1] at hin'
    obtain ⟨v, hv, hvu⟩ := List.mem_map.mp hin'
    have hp : idPfx u ∈ k.gps := by rw [hgu.2]; exact (hu.2.2.2 hm).1
    have heq : v &&& leaseIdMask = u &&& leaseIdMask := hvu.trans hgu.1
    have he : v = u := by
      apply leaseIdMask_inj_pfx _ _ _ heq
      apply list_inj_on_of_nodup_map (hu.2.2.2 hm).2 (hu.2.2.1 v hv) hp
      rw [← idPfx_leaseIdMask, ← idPfx_leaseIdMask, heq]
    subst v
    icases BigSepL.bigSepL_mem_acc (Φ := fun i => idUnclaimed (GF := GF) k.ids i) hv $$ HUs
      with ⟨Hu', -⟩
    iunfold idUnclaimed at Hu Hu'
    ihave %hne := ghostMapElem_ne k.ids.issued u u (DFrac.own 1) _ _ $$ Hu Hu'
    exact absurd rfl hne
  · imodintro; iframe Hg; ipureintro; exact hin

end Perennial.EtcdGrove
