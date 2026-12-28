/-
`(*StringsValue).String` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.flags.StringsValue__String
public import Perennial.Spec.strings.Join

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

theorem flags.StringsValue.String.wp_proof
    (wp_Join : _root_.Perennial.strings.Join.spec (GF := GF) (hG := hG)) :
    flags.StringsValue.String.spec (GF := GF) (hG := hG) := by
  intro p ss hb
  wp_start as H
  unfold flags.ownStrings
  icases H with ⟨%s, Hp, Hs⟩
  wp_auto
  wp_apply wp_Join s ss (DFrac.own 1) go!"," $$ [Hs] as Hs
  · iframe Hs
    ipureintro; exact hb
  unfold flags.joinComma
  iapply HΦ
  iexists s
  iframe

end proof

end EtcdGrove
end Perennial
