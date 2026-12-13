/- Lean-first (no Rocq counterpart).
**etcd's backend opened as a storage, at the backend's mode tag** (d4-hSC, 2026-12-10): `etcdStorage_openM.law`
and `backendRestM_open.law` (`EtcdBackendM.lean`), `StorageOpen.lean`'s proof at a tag: the stop channels pass
through to the client's rest.
-/
module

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

/-- **`etcdStorage_openM.law`**: as `etcdStorage_open.law_holds`, the stop channels at the tag `t`, into
`backendRestM … t`. -/
theorem etcdStorage_openM.law_holds : etcdStorage_openM.law (GF := GF) := by
  intro bk Pk K D L c u t Pr Hk hP hlp hcm
  rw [etcdStorage_rest]
  iintro ⟨#Hsz, Himg, Hpost, Hreg, #HU, Hw1, Hw2, #Hsup, Hops⟩
  iunfold mvccImage at Himg
  icases Himg with ⟨#Hrc, %Himg⟩
  icases (backend.newPostKPM_named bk.γB bk.P (fun _ => mvccW bk.gx) Pk K bk.be D t Pr Hk) $$ Hpost with
    ⟨#HnBS, #HnSC, HnK, HnV, HnH, HnRB, #HnPool, HnRA, HnRT, HnDl, HnFk, HnSr⟩
  ihave #HnB := backend.isBackendS_isBackend _ _ _ _ _ _ bk.be (Pr bk.γB) $$ HnBS
  iunfold backend.rdStock at HnRT
  -- (the server's request, 2026-11-06) two of the counted slots' tokens for the client
  icases rep_sub _ 2 backend.rdStockN (by rw [backend.rdStockN_val]; omega) $$ HnRT
    with ⟨HnRT, Hrt2⟩
  simp only [List.replicate]
  icases BigSepL.bigSepL_cons.1 $$ Hrt2 with ⟨Hrt1, Hrt2⟩
  icases BigSepL.bigSepL_cons.1 $$ Hrt2 with ⟨Hrt2, -⟩
  imodintro
  iframe Hrt1 Hrt2
  isplitr [HnK HnH HnRB HnPool HnRA]
  · iunfold mvccStorageFor
    iexists bk, D
    isplitr
    · ipureintro; exact ⟨rfl, hP, hcm, Himg, hlp⟩
    iunfold mvccW at HnB
    iunfold mvccWReg at Hreg
    iframe Hrc
    isplitr
    · iexists _; iframe HnB HU
    iframe HnPool Hsz HnV HnDl HnFk HnSr HnRT Hreg Hw1 Hw2 Hsup Hops
  · iunfold backendRestM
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
