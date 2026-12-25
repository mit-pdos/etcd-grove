/-
`os.IsNotExist(err)` (`os/error.go:90`: `underlyingErrorIs(err, ErrNotExist)`), of the errors `os`'s models return, as `os.IsExist.spec`:
`false` of `nil`, and of a `*PathError` of a nonzero errno `e` whether `e` is `ENOENT` (`Errno.Is(ErrNotExist)` answers `e == ENOENT`).
`Perennial.os` has the function's name only (`Code/os.toml`), so the spec has no proof here yet: `identifyDataDirOrDie`'s proof takes it as a
hypothesis. (p2-su-main, 2026-12-24) Lean-first.
-/
module

public import Proof.os.ErrnoPathErr
public import Proof.os.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev os.IsNotExist.spec : Prop :=
  ∀ (err : GoInterface) (b : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗
      (⌜err = interface.nil ∧ b = false⌝ ∨
        ∃ e : w64, ⌜e ≠ 0 ∧ b = decide (e = Fs.ENOENT)⌝ ∗ os.errnoPathErr (GF := GF) err e) }}
    (App (Val (@! os.IsNotExist)) (Val #err))
  {{ RET #b; True }}

end spec

end EtcdGrove
end Perennial
