/-
The proof of `Spec/os/nextRandom.lean`: `runtime_rand`'s `uint64` truncated to `uint32` and widened
back (below `2^32`), then Perennial's `FormatUint` in base 10. Lean-first.
-/
module

public import Spec.os.nextRandom
public import Spec.os.runtime_rand
public import Proof.os.PkgInit
public import Perennial.Proof.internal.strconv.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

theorem os.nextRandom.wp_proof
    (wp_runtime_rand : os.runtime_rand.spec (GF := GF) (hG := hG)) :
    os.nextRandom.spec (GF := GF) (hG := hG) := by
  wp_start as #Hos
  ihave #Hsc : isPkgInit (PROP := IProp GF) pkg_id.internal.strconv $$ []
  · iPkgInit
  try wp_auto
  wp_apply wp_runtime_rand as %x -
  try wp_auto
  wp_apply internal.strconv.wp_FormatUint _ _ (by decide) (by decide) $$ [$Hsc]
  try wp_auto
  iapply HΦ
  ipureintro
  word

end proof

end EtcdGrove
end Perennial
