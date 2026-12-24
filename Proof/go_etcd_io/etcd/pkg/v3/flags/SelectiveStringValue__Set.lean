/-
`(*SelectiveStringValue).Set` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.flags.SelectiveStringValue__Set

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

theorem flags.SelectiveStringValue.Set.wp_proof :
    flags.SelectiveStringValue.Set.spec (GF := GF) (hG := hG) := by
  intro p valids v s hs
  wp_start as H
  unfold flags.ownSelective flags.ownKeys
  icases H with ⟨%r, Hp, %m, Hr, %hm⟩
  wp_auto
  wp_apply (wp_map_lookup2 (K := GoString) (V := Unit) go.string (go.StructType []) r m s) $$ Hr as Hr
  have h := (hm s).1 hs
  rw [h]
  wp_auto
  iapply HΦ
  iexists r
  iframe Hp
  iexists m
  iframe Hr
  ipureintro; exact hm

end proof

end EtcdGrove
end Perennial
