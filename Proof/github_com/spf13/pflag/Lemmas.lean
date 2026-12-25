/-
The read of a flag set's map, which may be `nil`.
Lean-first (real start-up, 2026-12-25; no Rocq counterpart).
-/
module

public import Proof.github_com.spf13.pflag.Defs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

variable [package_sem : _root_.Perennial.github_com.spf13.pflag.Assumptions]

/-- `m[k]` with its `ok`. -/
theorem pflag.wp_formal_lookup2 (r : Loc) (m : GMap GoString Loc) (k : GoString) :
    {{ flag.ownMapN (GF := GF) r m }}
      (App (App (Val (map.lookup2 _root_.Perennial.github_com.spf13.pflag.NormalizedName.ty
        (go.GoType.PointerType _root_.Perennial.github_com.spf13.pflag.Flag.ty))) (Val #r)) (Val #k))
    {{ RET (PairV #((m !! k).getD (zero_val Loc)) #(decide ((m !! k).isSome))); flag.ownMapN r m }} := by
  iintro %Φ H HΦ
  unfold flag.ownMapN
  icases H with (⟨%hr, %hm⟩ | H)
  · subst hr hm
    simp only [GMap.lookup_empty, Option.getD_none, Option.isSome_none, Bool.false_eq_true, _root_.decide_false]
    wp_pures
    iapply HΦ $$ []
    ileft
    ipureintro; simp
  · iapply wp_map_lookup2 $$ H
    inext
    iintro H
    iapply HΦ
    iright
    iexact H

end defs

end EtcdGrove
end Perennial
