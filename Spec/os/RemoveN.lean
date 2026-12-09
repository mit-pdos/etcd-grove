/-
`os.Remove(name)` of a file whose name is in a claim on any set of names `N` (`N.Mem b`), not only
`.only [b]` (`Spec/os/Remove.lean`'s `specFileSnc`, generalized): the caller holds a fraction of the
claim `(j, N, h)`, the atomic update the rest. What a remover needs when the name is in a directory's
claim on all its names but a few: a WAL purger removing a segment under the WAL directory's claim
(`(j, .except X, hj)`, half the handle's, half the WAL invariant's; unit `locks`, session 6,
`notes/wal-units/locks.md`). The outcome: the unlink logged at `x` by a call begun at `s`, the claim's
names after it being `N`'s restriction of the directory with `b` gone (`rmFileOutN`).

Proved in `Proof/os/RemoveN.lean` (the proof of `specFileSnc` with the claim generalized, over
`Proof/os/UnlinkN.lean`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.os.Remove
public import Proof.os.ErrnoPathErr

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- The claim `(j, N, h)` after an unlink's outcome of the file `i` at `b`, with fraction `dq`. -/
def rmFileOutN (j : Ino) (N : NameSet) (b : GoString) (i : Ino) (h : NamesH) (dq : DFrac)
    (o : Option (Nat × Nat)) : IProp GF :=
  iprop(logOut h.next (rmFileEnt j b i) o ∗
    claimOut j N dq h (rmFileEnt j b i) (restrictN N (GMap.delete b h.cur)) o)

/-- See the file header. -/
abbrev os.Remove.specFileSncN : Prop :=
  ∀ (d b : GoString) (j i : Ino) (N : NameSet) (R : Roots) (dq : DFrac) (h : NamesH) (q r qc : Qp)
    (Q : Option (Nat × Nat) → IProp GF),
  NameOk b → N.Mem b → h.cur !! b = some (.file i) → q + r = 1 →
  {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      osNames j N (DFrac.own q) h ∗
      osAUnc (osNames j N (DFrac.own r) h) (rmFileOutN j N b i h (DFrac.own r)) Q }}
    (App (Val (@! os.Remove)) (Val #(child d b)))
  {{ (err : GoInterface), RET #err; osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      ∃ o, ⌜(err = interface.nil → o.isSome) ∧ (FsNoErrAt (child d b) → err = interface.nil)⌝ ∗ Q o ∗
        rmFileOutN j N b i h (DFrac.own q) o }}

/-- `specFileSncN` with `os`'s package fact and, in the post, the error one `fmt` formats
(`fmtErrorOkOrNil`, as `Spec/os/Remove.lean`'s `specFileSnc`): what a caller returning `Remove`'s error
needs (`fileutil.IsDirWriteable`'s probe of a WAL directory, 2026-12-04; `IsDirWriteable.spec` since hNS H7 N2-os item 5 rev. 9). A
non-nil error is a `*PathError` of a nonzero errno (`os.errnoPathErr`: `unlink`'s when `rmdir` fails with
`ENOTDIR`, `rmdir`'s otherwise), any errno a failed unlink of a present file may report, `ENOENT` included:
what `errors.Is(err, os.ErrNotExist)` needs (`removeBackendDurably`, hNS H7, N3 rev. 3). -/
abbrev os.Remove.specFileSncNFmt : Prop :=
  ∀ (d b : GoString) (j i : Ino) (N : NameSet) (R : Roots) (dq : DFrac) (h : NamesH) (q r qc : Qp)
    (Q : Option (Nat × Nat) → IProp GF),
  NameOk b → N.Mem b → h.cur !! b = some (.file i) → q + r = 1 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗
      osCallPerm (callKey R d) qc ∗ osNames j N (DFrac.own q) h ∗
      osAUnc (osNames j N (DFrac.own r) h) (rmFileOutN j N b i h (DFrac.own r)) Q }}
    (App (Val (@! os.Remove)) (Val #(child d b)))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      (∃ o, ⌜(err = interface.nil → o.isSome) ∧ (FsNoErrAt (child d b) → err = interface.nil)⌝ ∗ Q o ∗
        rmFileOutN j N b i h (DFrac.own q) o) ∗
      (⌜err = interface.nil⌝ ∨ ∃ e : w64, ⌜e ≠ 0⌝ ∗ os.errnoPathErr err e) }}

end spec

end EtcdGrove
end Perennial
