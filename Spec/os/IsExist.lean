/-
`os.IsExist(err)` (`os/error.go:80`: `underlyingErrorIs(err, ErrExist)`), of the errors `os`'s models
return: `false` of `nil`, and of a `*PathError` of a nonzero errno `e` (`os.errnoPathErr err e`, what a
failed system call returns) whether `e` is `EEXIST` (17) or `ENOTEMPTY` (39): `underlyingError` unwraps
the `*PathError` to its `Errno`, which is not `ErrExist` itself, and `Errno.Is(ErrExist)` answers
`e == EEXIST || e == ENOTEMPTY` (`syscall_unix.go`). Proved in `Proof/os/IsExist.lean`, over `os`'s
package fact that `os.ErrExist` is internal/oserror's `ErrExist` and `syscall.Errno.Is`. Lean-first.
-/
module

public import Proof.os.ErrnoPathErr
public import Proof.os.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- `EEXIST`'s errno (17, linux/amd64) or `ENOTEMPTY`'s (39): what `Errno.Is(ErrExist)` answers. -/
def os.errnoIsExist (e : w64) : Bool := decide (e = W64 17 ∨ e = Fs.ENOTEMPTY)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- See the file header. -/
abbrev os.IsExist.spec : Prop :=
  ∀ (err : GoInterface) (b : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗
      (⌜err = interface.nil ∧ b = false⌝ ∨
        ∃ e : w64, ⌜e ≠ 0 ∧ b = os.errnoIsExist e⌝ ∗ os.errnoPathErr (GF := GF) err e) }}
    (App (Val (@! os.IsExist)) (Val #err))
  {{ RET #b; True }}

end spec

end EtcdGrove
end Perennial
