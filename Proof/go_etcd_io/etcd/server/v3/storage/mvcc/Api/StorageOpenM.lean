/- Lean-first (no Rocq counterpart).
**etcd's backend opened as a storage, at the backend's mode tag** (d4-hSC, 2026-12-10): `etcdStorage_openM.law`
and `backendRestM_open.law` (`EtcdBackendM.lean`), `StorageOpen.lean`'s proof at a tag: the stop channels pass
through to the client's rest.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.PrStamp

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackendM
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackendM
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc
namespace api

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- I-B, I-L. Open the storage from the backend parts used by MVCC.
A snapshot may need its announcement before the storage opens. The caller
keeps the named hook, stop channels, tracked buckets and auth readers.
The existential backend handle accepts a distinct post-hook resource. -/
theorem etcdStorage_openM.of_partsForStamped (bk : KBReal) (Pk : IProp GF)
    (D : backend.Data) (L : Log) (c : Int) (u : Bool)
    (Pr : GMap GoString backend.BktData → IProp GF)
    (hP : bridgeParams bk.P) (hlp : leaseParams bk.P) (hcm : bk.cm = true) :
    □ (∀ γ b', keySized (GF := GF) γ bk.P b') ∗ mvccImage D L c u ∗
      backend.isBackend bk.γB bk.P (mvccW bk.gx) Pk bk.be Pr ∗ backend.rdPool bk.γB bk.P bk.be ∗
      backend.bViewC bk.γB 1 (backend.vData bk.P (D, ⟨∅, W64 0⟩)) true ∗
      backend.rdStock bk.γB bk.P bk.be ∗ backend.dlInit bk.γB ∗ backend.fkCl bk.γB bk.P D ∗
      backend.srSlot bk.γB bk.be ∗ mvccWReg bk.gx ∗ mvcc.rbUpdAllFor bk.γB Pr ∗
      backend.wbTok bk.γB ∗ backend.wbTok bk.γB ∗ □ (⧗ 1 ={⊤}=∗ backend.wbTok bk.γB) ∗
      storageRest (etcdStorage bk) ={⊤}=∗
      prStamp bk.gx Pr ∗ mvccStorageFor (etcdStorage bk) Pk L c u ∗
      backend.rdTok bk.γB bk.P bk.be ∗ backend.rdTok bk.γB bk.P bk.be := by
  rw [etcdStorage_rest]
  iintro ⟨#Hsz, Himg, #HnB, #HnPool, HnV, HnRT, HnDl, HnFk, HnSr, Hreg, #HU, Hw1, Hw2, #Hsup, Hops⟩
  iunfold mvccImage at Himg
  icases Himg with ⟨#Hrc, %Himg⟩
  iunfold backend.rdStock at HnRT
  icases rep_sub _ 2 backend.rdStockN (by rw [backend.rdStockN_val]; omega) $$ HnRT with ⟨HnRT, Hrt2⟩
  simp only [List.replicate]
  icases BigSepL.bigSepL_cons.1 $$ Hrt2 with ⟨Hrt1, Hrt2⟩
  icases BigSepL.bigSepL_cons.1 $$ Hrt2 with ⟨Hrt2, -⟩
  imod mvccWReg_fix bk.gx Pr $$ Hreg with ⟨Hreg, #Hstamp⟩
  imodintro
  iframe Hstamp Hrt1 Hrt2
  iunfold mvccStorageFor
  iexists bk, D
  isplitr
  · ipureintro; exact ⟨rfl, hP, hcm, Himg, hlp⟩
  iunfold mvccW at HnB
  iframe Hrc
  isplitr
  · iexists Pr; iframe HnB HU Hstamp
  iframe HnPool Hsz HnV HnDl HnFk HnSr HnRT Hreg Hw1 Hw2 Hsup Hops

theorem etcdStorage_openM.of_partsFor (bk : KBReal) (Pk : IProp GF)
    (D : backend.Data) (L : Log) (c : Int) (u : Bool)
    (Pr : GMap GoString backend.BktData → IProp GF)
    (hP : bridgeParams bk.P) (hlp : leaseParams bk.P) (hcm : bk.cm = true) :
    □ (∀ γ b', keySized (GF := GF) γ bk.P b') ∗ mvccImage D L c u ∗
      backend.isBackend bk.γB bk.P (mvccW bk.gx) Pk bk.be Pr ∗ backend.rdPool bk.γB bk.P bk.be ∗
      backend.bViewC bk.γB 1 (backend.vData bk.P (D, ⟨∅, W64 0⟩)) true ∗
      backend.rdStock bk.γB bk.P bk.be ∗ backend.dlInit bk.γB ∗ backend.fkCl bk.γB bk.P D ∗
      backend.srSlot bk.γB bk.be ∗ mvccWReg bk.gx ∗ mvcc.rbUpdAllFor bk.γB Pr ∗
      backend.wbTok bk.γB ∗ backend.wbTok bk.γB ∗ □ (⧗ 1 ={⊤}=∗ backend.wbTok bk.γB) ∗
      storageRest (etcdStorage bk) ={⊤}=∗
      mvccStorageFor (etcdStorage bk) Pk L c u ∗
      backend.rdTok bk.γB bk.P bk.be ∗ backend.rdTok bk.γB bk.P bk.be := by
  iintro H
  imod etcdStorage_openM.of_partsForStamped bk Pk D L c u Pr hP hlp hcm $$ H with ⟨-, Hout⟩
  imodintro; iexact Hout

theorem etcdStorage_openM.of_parts (bk : KBReal) (Pk : IProp GF)
    (D : backend.Data) (L : Log) (c : Int) (u : Bool)
    (Pr : GMap GoString backend.BktData → IProp GF)
    (hP : bridgeParams bk.P) (hlp : leaseParams bk.P) (hcm : bk.cm = true) :
    □ (∀ γ b', keySized (GF := GF) γ bk.P b') ∗ mvccImage D L c u ∗
      backend.isBackend bk.γB bk.P (mvccW bk.gx) Pk bk.be Pr ∗ backend.rdPool bk.γB bk.P bk.be ∗
      backend.bViewC bk.γB 1 (backend.vData bk.P (D, ⟨∅, W64 0⟩)) true ∗
      backend.rdStock bk.γB bk.P bk.be ∗ backend.dlInit bk.γB ∗ backend.fkCl bk.γB bk.P D ∗
      backend.srSlot bk.γB bk.be ∗ mvccWReg bk.gx ∗ mvcc.rbUpdAll Pr ∗
      backend.wbTok bk.γB ∗ backend.wbTok bk.γB ∗ □ (⧗ 1 ={⊤}=∗ backend.wbTok bk.γB) ∗
      storageRest (etcdStorage bk) ={⊤}=∗
      mvccStorageFor (etcdStorage bk) Pk L c u ∗
      backend.rdTok bk.γB bk.P bk.be ∗ backend.rdTok bk.γB bk.P bk.be := by
  iintro ⟨#Hsz, Himg, #HnB, #HnPool, HnV, HnRT, HnDl, HnFk, HnSr, Hreg, #HU, Hw1, Hw2, #Hsup, Hops⟩
  ihave #HU' := rbUpdAll_for bk.γB Pr $$ HU
  iapply etcdStorage_openM.of_partsFor bk Pk D L c u Pr hP hlp hcm
    $$ [$Hsz $Himg $HnB $HnPool $HnV $HnRT $HnDl $HnFk $HnSr $Hreg $HU' $Hw1 $Hw2 $Hsup $Hops]

/-- **`etcdStorage_openM.law`**: as `etcdStorage_open.law_holds`, the stop channels at the tag `t`, into
`backendRestM … t`. -/
theorem etcdStorage_openM.law_holds : etcdStorage_openM.law (GF := GF) := by
  intro bk Pk K D L c u t Pr Hk hP hlp hcm
  iintro ⟨#Hsz, Himg, Hpost, Hreg, #HU, Hw1, Hw2, #Hsup, Hops⟩
  icases (backend.newPostKPM_named bk.γB bk.P (fun _ => mvccW bk.gx) Pk K bk.be D t Pr Hk) $$ Hpost with
    ⟨#HnBS, #HnSC, HnK, HnV, HnH, HnRB, #HnPool, HnRA, HnRT, HnDl, HnFk, HnSr⟩
  ihave #HnB := backend.isBackendS_isBackend _ _ _ _ _ _ bk.be (Pr bk.γB) $$ HnBS
  imod etcdStorage_openM.of_parts bk (Pk bk.γB) D L c u (Pr bk.γB) hP hlp hcm
    $$ [$Hsz $Himg $HnB $HnPool $HnV $HnRT $HnDl $HnFk $HnSr $Hreg $HU $Hw1 $Hw2 $Hsup $Hops]
    with ⟨Hstorage, Hrt1, Hrt2⟩
  imodintro
  iframe Hstorage Hrt1 Hrt2
  iunfold backendRestM
  iframe HnK HnH HnRB HnPool HnRA
  iexists _, _, _
  iframe HnB HnSC

/-- **`backendRestM_open.law`**: `backendRestM` is its parts. -/
theorem backendRestM_open.law_holds : backendRestM_open.law (GF := GF) := by
  intro γB P K b D t
  unfold backendRestM
  exact .rfl

end laws

#print axioms etcdStorage_openM.law_holds
#print axioms backendRestM_open.law_holds

end api
end mvcc
end EtcdGrove
end Perennial
