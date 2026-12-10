/-
`os.modelMode(ty)` (the Go model's mode of a file of type `ty`: `ty | FileMode(ChooseUint64()) &
modelOtherBits`): some mode. A defs module; the `Stat` proofs use it.
-/
module

public import Proof.os.Base
public import Perennial.Proof.internal.gomodel.Link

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
variable [package_sem' : os.Assumptions]

/-- `modelMode(ty)` returns some `FileMode`. -/
theorem os.wp_modelMode (ty : w32) (Φ : val → IProp GF) :
    (∀ m : w32, Φ #m) ⊢ WP (App (Val (@! os.modelMode)) (Val #ty)) {{ Φ }} := by
  iintro HΦ
  wp_func_call; wp_call
  try wp_auto
  wp_apply internal.gomodel.wp_ChooseUint64 as %x -
  try wp_auto
  iapply HΦ

/-- `modelMode(ModeDir)` returns a mode with `ModeDir` set (`modelOtherBits`, `0xD001FF`, has no
type bit): `IsDir` of it is true. -/
theorem os.wp_modelModeDir (Φ : val → IProp GF) :
    (∀ m : w32, ⌜m &&& W32 2147483648 ≠ W32 0⌝ -∗ Φ #m) ⊢
      WP (App (Val (@! os.modelMode)) (Val #(W32 2147483648))) {{ Φ }} := by
  iintro HΦ
  wp_func_call; wp_call
  try wp_auto
  wp_apply internal.gomodel.wp_ChooseUint64 as %x -
  try wp_auto
  iapply HΦ
  ipureintro
  -- no `bv_decide`: its native certificate would add an axiom to every result reaching this
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
    show (W32 13631999 &&& W32 2147483648) = 0#32 by rfl, BitVec.and_zero, BitVec.or_zero]
  decide

include sem package_sem' in
/-- `os.ownFileStat` of a directory: its mode has `ModeDir` set (what `os.Stat` of a directory
returns, `os.Stat.wp_dirSWD`), so `IsDir` of it is true. -/
def os.ownFileStatDir (fs : Loc) (sz : w64) : IProp GF :=
  iprop(structFieldRef os.fileStat go!"size" fs ↦□ sz ∗
    (∃ mode : w32, structFieldRef os.fileStat go!"mode" fs ↦□ mode ∗ ⌜mode &&& W32 2147483648 ≠ W32 0⌝) ∗
    ∃ name : GoString, structFieldRef os.fileStat go!"name" fs ↦□ name)

theorem os.ownFileStatDir_ownFileStat (fs : Loc) (sz : w64) :
    os.ownFileStatDir (GF := GF) fs sz ⊢ os.ownFileStat fs sz := by
  unfold os.ownFileStatDir os.ownFileStat
  iintro ⟨Hsz, ⟨%mode, Hm, -⟩, Hn⟩
  iframe

end proof

end EtcdGrove
end Perennial
