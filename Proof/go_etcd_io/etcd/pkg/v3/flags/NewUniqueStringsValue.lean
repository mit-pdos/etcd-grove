/-
`NewUniqueStringsValue` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.flags.NewUniqueStringsValue
public import Spec.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue__Set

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

theorem flags.NewUniqueStringsValue.wp_proof
    (wp_Set : flags.UniqueStringsValue.Set.spec (GF := GF) (hG := hG)) :
    flags.NewUniqueStringsValue.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start as -
  wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := Unit) go.string (go.StructType [])) as %r Hr
  have hnil : flags.sortedSet [] [] := ⟨.nil, fun _ => Iff.rfl⟩
  ihave H : flags.ownUniqueStrings «$r0_ptr» [] $$ [«$r0» Hr]
  · unfold flags.ownUniqueStrings flags.ownKeys
    iexists r
    iframe
    ipureintro
    exact ⟨fun k => by rw [GMap.lookup_empty]; simp, .nil⟩
  wp_if_destruct
  · let l0 : List GoString := []
    iapply HΦ $$ %_ %l0
    iframe H
    ipureintro
    exact hnil
  · wp_apply wp_Set _ [] s $$ [H] as %l ⟨%hl, H⟩
    · iframe H
    iapply HΦ $$ %_ %l
    iframe H
    ipureintro
    rw [ite_eq_right (by assumption)]; exact hl

end proof

end EtcdGrove
end Perennial
