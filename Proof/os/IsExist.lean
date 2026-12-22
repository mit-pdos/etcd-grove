/-
The proof of `Spec/os/IsExist.lean`: `os.ErrExist` holds internal/oserror's `ErrExist` (`os`'s package
fact, `os.errExist_oserror_of_pkgInit`); `underlyingError` unwraps a `*PathError` to its `Errno` (and
leaves `nil` as it is), which is not `ErrExist` (another dynamic type), and `Errno.Is(ErrExist)` answers
`e == EEXIST || e == ENOTEMPTY` (`Errno.Is.wp_proofExist`). Lean-first.
-/
module

public import Spec.os.IsExist
public import Proof.syscall.ErrnoIs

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
variable [syscall.Assumptions] [os.Assumptions] [_root_.Perennial.errors.Assumptions]

theorem os.IsExist.wp_proof : os.IsExist.spec (GF := GF) (hG := hG) := by
  intro err b
  wp_start as Hpre
  ihave #Hos : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  ihave #Hsys : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave ⟨%xPe, %xEx, %xNE, %xUn, #Hv⟩ := errnoIsVars_of_init $$ Hsys
  ihave ⟨%x, #Hx, #Hxo, #Hok⟩ := os.errExist_oserror_of_pkgInit $$ Hos
  ihave %hx : ⌜x = xEx⌝ $$ []
  · iunfold errnoIsVars at Hv
    icases Hv with ⟨-, #OEx, -, -⟩
    icombine Hxo OEx gives %h
    ipureintro
    unfold esErr interface.mkOk at h
    injection h with h
    injection h with _ h
    exact go.intoVal_inj h
  subst hx
  try wp_auto
  wp_func_call; wp_call
  try wp_auto
  wp_func_call; wp_call
  try wp_auto
  icases Hpre with (⟨%hnil, %hb⟩ | ⟨%e, ⟨%he, %hb⟩, Hp⟩)
  · subst hnil hb
    repeat' (first | wp_if_destruct | wp_auto)
    all_goals (iapply HΦ; try itrivial)
  · subst hb
    iunfold os.errnoPathErr at Hp
    icases Hp with ⟨%pe, %op, %path, %hpe, #Op, #Path, #Err⟩
    subst hpe
    have hen : errnoErr e = interface.mkOk syscall.Errno.ty #e := by
      unfold errnoErr; simp only [he, ↓reduceIte]
    isimp only [hen] at Err
    repeat' (first | wp_if_destruct | wp_auto)
    (try wp_method_call); (try wp_call); (try wp_auto)
    wp_apply Errno.Is.wp_proofExist e xPe x xNE xUn $$ Hv as %b' %hb'
    try wp_auto
    subst hb'
    rw [show os.errnoIsExist e = decide (e = W64 17 ∨ e = W64 39) from rfl]
    iapply HΦ
    try itrivial

end proof

end EtcdGrove
end Perennial
