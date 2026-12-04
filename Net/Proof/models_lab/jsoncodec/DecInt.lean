/-
A signed integer's decimal digits (`jsoncodec.AppendInt`'s, `strconv.AppendInt(b, x, 10)`): a `-` and
the magnitude's digits for a negative `x` (the magnitude `-x` as a word, also `2^63` for the
smallest), else `decU64 x`. Pure (#85, 2026-12-04).
-/
module

public import Net.Proof.models_lab.jsoncodec.Quote

@[expose] public section

noncomputable section

namespace Perennial
namespace models_lab.jsoncodec

/-- See the file header. -/
def decI64 (x : w64) : List w8 :=
  if sint.Z x < 0 then [W8 45] ++ decU64 (-x) else decU64 x

end models_lab.jsoncodec
end Perennial
