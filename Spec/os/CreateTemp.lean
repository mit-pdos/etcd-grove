/-
`os.CreateTemp(dir, pattern)` (`os/tempfile.go:35`, Go's own code, translated since 2026-12-18 over the
model of `OpenFile`; etcd's `backend.createDefragTmpDB`, `CreateTemp(filepath.Dir(path), "db.tmp.*")`, and
snap's `SaveDBFrom`, `CreateTemp(s.dir, "tmp")`), in the tree's shared mode
(`GooseLang/Ext/Fs/TreeShared.lean`), of a directory `dir` (not empty, not ending with `/`: `TempDir` and
`dir + name` are not covered) and a pattern without `/` (whose error `errPatternHasSeparator` is not
covered) or NUL. It tries `dir/tmpName pattern k` (`os.tmpName`: the pattern's prefix and suffix around
the decimal digits of `nextRandom`'s `k < 2^32`) with `OpenFile(name, O_RDWR|O_CREATE|O_EXCL, 0600)`
(`os.OpenFile.specCreateExclS`, one attempt at a time: `os.wp_openExclIn`) until an attempt fails with
something else than `EEXIST`/`ENOTEMPTY` (`IsExist`), or 10000 retries.

The caller holds the whole claim on names `N` of `dir`'s directory `j`, `N` holding every name the call
may try; it gets it back at a state `h'` whose names other than those are as in `h`, and no attempt makes one of them a directory in any crash (`os.namesNoDir`: each attempt's create is of a
regular file; row 6c, 2026-12-19). On success, a fresh
`*os.File` on a fresh fd, at offset 0, read-write (`openFd` of `O_RDWR|O_CREATE|O_EXCL|O_CLOEXEC`), on a
new empty file `i` (`osMeta i … newMeta`) at one of the names (`tmpName pattern k`), whose create is
logged (`osLogged x (crEnt …)`). On failure, a storage error with its cause (the last attempt's `*PathError`, or
`&PathError{"createtemp", prefix+"*"+suffix, ErrExist}` after 10000 retries). **A failure does not mean that
nothing was created**: as `specCreateExclS`'s, an attempt may have created its file and failed (an `EINTR`
and a failing retry), and earlier attempts may have; `h'` records what they did. Proved in
`Proof/os/CreateTemp.lean`. Lean-first.
-/
module
public import Proof.errors.StorageError

public import Spec.os.OpenFileExclS
public import Spec.os.prefixAndSuffix

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

section pure
variable [GooseExts]

/-- **No name of `N` of the directory `j` is a directory after a crash** keeping (at least) the entries below `n`, as
the claim's history `h` has it (row 6c, 2026-12-19: what `os.CreateTemp` keeps of its claim, for the defragmentation's
temporary names, `snap.defragTmpOwn`). -/
def os.namesNoDir (j : Ino) (N : NameSet) (h : NamesH) (n : Nat) : Prop :=
  ∀ b, N.Mem b → ∀ K : Nat → Prop, (∀ x, x < n → K x) → ∀ i : Ino, h.valAfter j K b ≠ some (.dir i)

end pure

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- See the file header. -/
abbrev os.CreateTemp.spec : Prop :=
  ∀ (dir pattern : GoString) (R : Roots) (j : Ino) (dq : DFrac) (qc : Qp) (N : NameSet) (h : NamesH),
  dir ≠ [] → dir.getLast? ≠ some slashB → slashB ∉ pattern → nulB ∉ pattern →
  (∀ k : w64, k.toNat < 2 ^ 32 → N.Mem (os.tmpName pattern k)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R dir dq j ∗
      osCallPerm (callKey R dir) qc ∗ osNames j N (DFrac.own 1) h }}
    (App (App (Val (@! os.CreateTemp)) (Val #dir)) (Val #pattern))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗
      ∃ h', osNames j N (DFrac.own 1) h' ∗
        ⌜∀ b, (∀ k : w64, k.toNat < 2 ^ 32 → b ≠ os.tmpName pattern k) → h'.cur !! b = h.cur !! b⌝ ∗
        ⌜∀ n, os.namesNoDir j N h n → os.namesNoDir j N h' n⌝ ∗
        ((∃ (k fd : w64) (x s : Nat) (i : Ino), ⌜err = interface.nil ∧ k.toNat < 2 ^ 32 ∧ 0 ≤ fd.toInt ∧
              h'.cur !! os.tmpName pattern k = some (.file i) ∧ PathFits (child dir (os.tmpName pattern k))⌝ ∗
            osLogged x (crEnt j (os.tmpName pattern k) i s) ∗ osMeta i (DFrac.own 1) newMeta ∗
            os.ownFile f fd (child dir (os.tmpName pattern k)) (DFrac.own 1) ∗ os.ownOff f (W64 0) ∗
            osFd fd (DFrac.own 1) (openFd i (W64 2 ||| W64 64 ||| W64 128 ||| W64 0x80000))) ∨
         ⌜err ≠ interface.nil ∧ f = null⌝ ∗ storageErr err) }}

/-- One iteration either transfers the chosen name to the caller, or
restores the resource for another iteration, even on a collision. -/
abbrev os.CreateTemp.attempt (dir pattern : GoString) (R : Roots) (j : Ino)
    (dq : DFrac) (qc : Qp) (U : IProp GF) (A : GoString → Ino → IProp GF) : Prop :=
  ∀ k : w64, k.toNat < 2 ^ 32 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv ∗ osSharedInv R ∗ osPathS R dir dq j ∗
      osCallPerm (callKey R dir) qc ∗ U }}
    (App (App (App (Val (@! os.OpenFile)) (Val #(child dir (os.tmpName pattern k))))
      (Val #(W64 2 ||| W64 64 ||| W64 128))) (Val #(W32 384)))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗
      ((∃ (fd : w64) (x s : Nat) (i : Ino), ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧
              PathFits (child dir (os.tmpName pattern k))⌝ ∗
          A (os.tmpName pattern k) i ∗
          osLogged x (crEnt j (os.tmpName pattern k) i s) ∗ osMeta i (.own 1) newMeta ∗
          os.ownFile f fd (child dir (os.tmpName pattern k)) (.own 1) ∗ os.ownOff f (W64 0) ∗
          osFd fd (.own 1) (openFd i (W64 2 ||| W64 64 ||| W64 128 ||| W64 0x80000))) ∨
       U ∗ ⌜err ≠ interface.nil ∧ f = null⌝ ∗ ∃ e : w64, ⌜e ≠ 0⌝ ∗ os.errnoPathErr err e) }}

/-- A caller can keep the unused names in a crash invariant. Only the
attempt needs to know how an individual name is acquired. -/
abbrev os.CreateTemp.specWith : Prop :=
  ∀ (dir pattern : GoString) (R : Roots) (j : Ino) (dq : DFrac) (qc : Qp)
    (U : IProp GF) (A : GoString → Ino → IProp GF),
  dir ≠ [] → dir.getLast? ≠ some slashB → slashB ∉ pattern → nulB ∉ pattern →
  os.CreateTemp.attempt dir pattern R j dq qc U A →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv ∗ osSharedInv R ∗ osPathS R dir dq j ∗
      osCallPerm (callKey R dir) qc ∗ U }}
    (App (App (Val (@! os.CreateTemp)) (Val #dir)) (Val #pattern))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗
      ((∃ (k fd : w64) (x s : Nat) (i : Ino), ⌜err = interface.nil ∧ k.toNat < 2 ^ 32 ∧ 0 ≤ fd.toInt ∧
              PathFits (child dir (os.tmpName pattern k))⌝ ∗
          A (os.tmpName pattern k) i ∗
          osLogged x (crEnt j (os.tmpName pattern k) i s) ∗ osMeta i (.own 1) newMeta ∗
          os.ownFile f fd (child dir (os.tmpName pattern k)) (.own 1) ∗ os.ownOff f (W64 0) ∗
          osFd fd (.own 1) (openFd i (W64 2 ||| W64 64 ||| W64 128 ||| W64 0x80000))) ∨
       U ∗ ⌜err ≠ interface.nil ∧ f = null⌝ ∗ storageErr err) }}

end spec

end EtcdGrove
end Perennial
