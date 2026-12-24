/-
`UniqueStringsFromFlag` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsFromFlag
public import Proof.flag.LookupReg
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

theorem flags.UniqueStringsFromFlag.wp_proof
    (wp_Lookup : flag.FlagSet.Lookup.spec (GF := GF) (hG := hG))
    (wp_stringSlice : flags.UniqueStringsValue.stringSlice.spec (GF := GF) (hG := hG)) :
    flags.UniqueStringsFromFlag.spec (GF := GF) (hG := hG) := by
  intro f st fl p l' hfl hv hb
  wp_start as ⟨Hf, Hp⟩
  wp_auto
  wp_apply flag.lookup_registered wp_Lookup f st fl hfl $$ [Hf] as %l ⟨Hf, #Hl⟩
  · iframe Hf
  iunfold flag.isFlagPtr at Hl
  iStructNamed Hl
  rw [hv]
  wp_auto
  wp_apply wp_stringSlice p l' hb $$ [Hp] as %s ⟨Hs, Hp⟩
  · iframe Hp
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
