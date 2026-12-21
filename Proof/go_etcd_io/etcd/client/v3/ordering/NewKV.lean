/-
Proof of `Spec/go_etcd_io/etcd/client/v3/ordering/NewKV.lean` (#101 item 8, 2026-12-21). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.ordering.NewKV
public import Spec.go_etcd_io.etcd.client.v3.ordering.kvOrdering__Get
public import Spec.go_etcd_io.etcd.client.v3.ordering.kvOrdering__Txn
public import Proof.go_etcd_io.etcd.client.v3.ordering.Promoted

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace ordering

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.ordering.Assumptions]

theorem NewKV.wp_proof
    (wp_Get : kvOrdering.Get.spec (GF := GF) (hG := hG))
    (wp_Txn : kvOrdering.Txn.spec (GF := GF) (hG := hG)) :
    NewKV.spec (GF := GF) (hG := hG) := by
  intro hT v p γ wl dup vf R V
  wp_start as ⟨#Hv, #Hvf, #HR0⟩
  ihave #Hord : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.ordering $$ []
  · iPkgInit
  ihave #Hcl : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  iapply wp_fupd
  wp_auto
  wp_alloc l as Hl
  wp_auto
  iStructNamed Hl
  ipersist KV
  ipersist orderViolationFunc
  imod (sync.init_RWMutex_threadPoolL (ordRevP l R) (E := ⊤) ordRevPoolN 0
      (structFieldRef go_etcd_io.etcd.client.v3.ordering.kvOrdering go!"revMu" l)
      (ThreadBoundLe.le (2 ^ 30))) $$ [prevRev] revMu with ⟨%γp, #Hguard, #Hpool⟩
  · inext
    iunfold ordRevP
    iexists W64 0
    iframe
    rw [show sint.Z (W64 0) = 0 from rfl]
    iframe #
  imodintro
  iapply HΦ
  ihave #Hobj : ordObj (GF := GF) l v p γ wl dup R V $$ []
  · iunfold ordObj
    isplitr; · iexact KV
    isplitr; · iexact Hv
    isplitr
    · iexists vf; iframe #
    iunfold ordRevLk
    iframe #
  iunfold kvViewAt at Hv
  icases Hv with ⟨-, #HP, #HD, #HDo, -⟩
  iunfold kvOrdAt
  isplitr
  · iapply kvOrdering_Put; iframe #
  isplitr
  · iapply kvOrdering_Delete; iframe #
  isplitr
  · iapply kvOrdering_Do; iframe #
  isplitr
  · iapply (wp_Get l v p γ wl dup R V); iframe #
  · iapply (wp_Txn l v p γ wl dup R V); iframe #

end proof

end ordering
end EtcdGrove
end Perennial
