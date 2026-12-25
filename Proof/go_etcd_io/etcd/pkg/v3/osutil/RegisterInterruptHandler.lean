/-
The proof of `osutil.RegisterInterruptHandler` (`Spec/go_etcd_io/etcd/pkg/v3/osutil/RegisterInterruptHandler.lean`).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.osutil.RegisterInterruptHandler
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.Perennial.go_etcd_io.etcd.pkg.v3.osutil (registerInv handlers_register osutilInit osutilInit_of_pkgInit)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.pkg.v3.osutil.Assumptions]

theorem osutil.RegisterInterruptHandler.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG)) (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    osutil.RegisterInterruptHandler.spec (GF := GF) (hG := hG) := by
  intro h
  wp_start as Hh
  ihave #Hf := osutilInit_of_pkgInit $$ Hpkg
  iunfold osutilInit at Hf
  icases Hf with ⟨%γr, %γe, %γl, %γt, #Hmu, -, #Hinv⟩
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold registerInv at HR
  icases HR with ⟨%sl, %hs, Hv, Hs, Hcap, Ha⟩
  try wp_auto
  wp_apply wp_slice_literal (V := GoFunc) [h]
  isplitr
  · ipureintro; rfl
  iintro %sl1 ⟨Hs1, -⟩
  try wp_auto
  wp_apply wp_slice_append $$ [$Hs $Hcap $Hs1] as %sl2 ⟨Hs, Hcap, -⟩
  try wp_auto
  iapply fupd_wp
  imod handlers_register γl γt hs h $$ Hinv Ha Hh with Ha
  imodintro
  wp_apply wp_Unlock $$ [$Hmu $Hlk Hv Hs Hcap Ha]
  · inext
    iunfold registerInv
    iexists sl2, hs ++ [h]
    iframe
  try wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
