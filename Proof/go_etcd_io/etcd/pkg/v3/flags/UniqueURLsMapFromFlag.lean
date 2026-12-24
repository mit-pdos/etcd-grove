/-
`UniqueURLsMapFromFlag` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.flags.UniqueURLsMapFromFlag
public import Proof.flag.LookupReg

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

theorem flags.UniqueURLsMapFromFlag.wp_proof
    (wp_Lookup : flag.FlagSet.Lookup.spec (GF := GF) (hG := hG)) :
    flags.UniqueURLsMapFromFlag.spec (GF := GF) (hG := hG) := by
  intro f st fl p ss hfl hv
  wp_start as ⟨Hf, Hp⟩
  unfold flags.ownUniqueURLs
  icases Hp with ⟨%s, %us, %a, Hp, Hs, Hus, Ha, %hl⟩
  wp_auto
  wp_apply flag.lookup_registered wp_Lookup f st fl hfl $$ [Hf] as %l ⟨Hf, #Hl⟩
  · iframe Hf
  iunfold flag.isFlagPtr at Hl
  iStructNamed Hl
  rw [hv]
  wp_auto
  iapply HΦ
  iframe Hf Hs
  iintro Hs
  iexists s, us, a
  iframe
  ipureintro; exact hl

end proof

end EtcdGrove
end Perennial
