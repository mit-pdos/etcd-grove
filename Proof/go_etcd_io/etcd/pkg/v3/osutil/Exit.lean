/-
The proof of `osutil.Exit` (`Spec/go_etcd_io/etcd/pkg/v3/osutil/Exit.lean`).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.osutil.Exit
public import Spec.os.Exit
public import Perennial.Spec.sync.Mutex__Lock

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open _root_.Perennial.go_etcd_io.etcd.pkg.v3.osutil (osutilInit osutilInit_of_pkgInit)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.pkg.v3.osutil.Assumptions]

theorem osutil.Exit.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG)) (wp_os_Exit : os.Exit.spec (GF := GF) (hG := hG)) :
    osutil.Exit.spec (GF := GF) (hG := hG) := by
  intro code
  wp_start as -
  ihave #Hf := osutilInit_of_pkgInit $$ Hpkg
  iunfold osutilInit at Hf
  icases Hf with ⟨%γr, %γe, %γl, %γt, -, #Hmu, -⟩
  try wp_auto
  wp_apply wp_Lock $$ [$Hmu] as -
  try wp_auto
  wp_apply wp_os_Exit $$ [] as %hF
  exact hF.elim

end proof

end EtcdGrove
end Perennial
