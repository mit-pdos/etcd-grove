/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/RegisterSafeRangeBucket.lean`: the `Store` of
`key` keeps the registry invariant (`srRegOk`: only `key`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.RegisterSafeRangeBucket
public import Spec.sync.Map__Store

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

theorem backend.RegisterSafeRangeBucket.wp_proof
    (hStore : EtcdGrove.sync.Map.Store.spec (GF := GF) (hG := hG)) :
    backend.RegisterSafeRangeBucket.spec (GF := GF) (hG := hG) := by
  intro name n dq hn
  wp_start as Hn
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave Hi : (backendInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hreg⟩
  wp_auto
  wp_apply wp_bytes_to_string $$ [$Hn] as Hn
  try wp_auto
  wp_bind
  iapply (hStore _ n _ _) $$ Hsync
  iauintro
  unfold atomic_acc
  iunfold srRegOk at Hreg
  iinv Hreg with Hi Hclose
  icases Hi with ⟨%M, >Hm, >%HM⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists M
  iframe Hm
  isplit
  · iintro Hm
    imod Hmask with -
    imod Hclose $$ [Hm] with -
    · inext; iexists M; iframe Hm; ipureintro; exact HM
    imodintro
    iframe
  iintro Hm
  imod Hmask with -
  imod Hclose $$ [Hm] with -
  · inext
    iexists _
    iframe Hm
    ipureintro
    intro k v h
    by_cases hk : k = n
    · rw [hk, hn]
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm hk)] at h
      exact HM k v h
  imodintro
  wp_auto
  iapply HΦ
  iexact Hn

end proof

end EtcdGrove
end Perennial
