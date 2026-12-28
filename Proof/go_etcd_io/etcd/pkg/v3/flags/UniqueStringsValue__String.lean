/-
`(*UniqueStringsValue).String` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue__String
public import Perennial.Spec.strings.Join
public import Spec.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue__stringSlice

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

theorem flags.UniqueStringsValue.String.wp_proof
    (wp_stringSlice : flags.UniqueStringsValue.stringSlice.spec (GF := GF) (hG := hG))
    (wp_Join : _root_.Perennial.strings.Join.spec (GF := GF) (hG := hG)) :
    flags.UniqueStringsValue.String.spec (GF := GF) (hG := hG) := by
  intro p l hb hj
  wp_start as H
  wp_auto
  wp_apply wp_stringSlice p l hb $$ [H] as %s ⟨Hs, H⟩
  · iframe H
  wp_apply wp_Join s l (DFrac.own 1) go!"," $$ [Hs] as Hs
  · iframe Hs
    ipureintro; exact hj
  unfold flags.joinComma
  iapply HΦ
  iexact H

end proof

end EtcdGrove
end Perennial
