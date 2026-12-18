/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/isRegisteredSafeRangeBucket.lean`: the
registry's `Load` finds only `key` (`srRegOk`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.isRegisteredSafeRangeBucket
public import Spec.sync.Map__Load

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

theorem backend.isRegisteredSafeRangeBucket.wp_proof
    (hLoad : EtcdGrove.sync.Map.Load.spec (GF := GF) (hG := hG)) :
    backend.isRegisteredSafeRangeBucket.spec (GF := GF) (hG := hG) := by
  intro name n dq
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
  iapply (hLoad _ n _) $$ Hsync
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
  · inext; iexists M; iframe Hm; ipureintro; exact HM
  imodintro
  wp_auto
  iapply HΦ
  iframe Hn
  ipureintro
  intro h
  cases hl : M.lookup n with
  | none => simp [hl] at h
  | some v => exact HM n v hl

end proof

end EtcdGrove
end Perennial
