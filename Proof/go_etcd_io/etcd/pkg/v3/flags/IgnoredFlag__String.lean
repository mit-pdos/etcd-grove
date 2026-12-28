/-
`(*IgnoredFlag).String` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.flags.IgnoredFlag__String

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.Assumptions]

theorem flags.IgnoredFlag.String.wp_proof :
    flags.IgnoredFlag.String.spec (GF := GF) (hG := hG) := by
  intro p
  wp_start as -
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
