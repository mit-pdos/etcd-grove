/-
`f.ReadAt(b, off)` on an open `*os.File` (this repository's `os`, project `bboltfs`), reading
bytes inside the file that the client holds (any fractions), with a fraction of the file's
`OsMeta` (so that the size is known): a non-negative offset, `b` of at most `maxRW` (1 GiB)
bytes, and `off + len(b)` at most the size. The model (`TrustedCode/os.lean`) makes one `pread`
(the extension's `PRead`, `wp_osPRead`) per iteration, retried on `EINTR`. On success `b` holds the
bytes and the result is `(len(b), nil)`; on failure, `(0, err)` with a non-nil `err`, and `b` holds
anything. Proved in `Proof/os/File__ReadAt.lean`. Lean-first (no Rocq counterpart). `specRacy`, below, is the racing read.
-/
module

public import Proof.os.Base
public import Proof.os.HeldAcc
public import Spec.fmt.ErrorOk
public import Proof.errors.ErrKnown
public import GooseLang.Ext.Fs.FsNoErr

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- See the file header. -/
abbrev os.File.ReadAt.spec : Prop :=
  ∀ (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sl : GoSlice) (vs : List w8)
    (off : w64) (dq dqm dqb : DFrac) (d : OsFd) (m : OsMeta) (xs : List ByteG),
  d.readable = true → 0 ≤ off.toInt → vs.length ≤ 0x40000000 → off.toNat + vs.length < 2 ^ 63 →
  off.toNat + vs.length ≤ m.size → xs.length = vs.length →
  {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name dqf ∗ sl ↦* vs ∗
      osFd (GF := GF) fd dq d ∗ osMeta (GF := GF) d.ino dqm m ∗
      osBytes (GF := GF) d.ino off.toNat dqb xs }}
    (App (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"ReadAt")) (Val #sl))
      (Val #off))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      os.ownFile f fd name dqf ∗ osFd fd dq d ∗ osMeta d.ino dqm m ∗
      osBytes d.ino off.toNat dqb xs ∗
      ∃ vs' : List w8, sl ↦* vs' ∗
        ⌜vs'.length = vs.length ∧
          ((n = W64 vs.length ∧ err = interface.nil ∧ vs' = xs.map Prod.fst) ∨
           err ≠ interface.nil)⌝ ∗
        fmtErrorOkOrNil err }}

/-- **`spec` for a buffer of any length** (2026-11-22, for `durable`'s files past 1 GiB:
`notes/kvraft-part.md`, "`persist`" item 2): the model reads in `pread`s of at most `maxRW` bytes, each
followed by the next from where it stopped (`File.ReadAt.impl`), so the loop is the same. `spec` is its
instance. -/
abbrev os.File.ReadAt.specLong : Prop :=
  ∀ (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sl : GoSlice) (vs : List w8)
    (off : w64) (dq dqm dqb : DFrac) (d : OsFd) (m : OsMeta) (xs : List ByteG),
  d.readable = true → 0 ≤ off.toInt → off.toNat + vs.length < 2 ^ 63 →
  off.toNat + vs.length ≤ m.size → xs.length = vs.length →
  {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name dqf ∗ sl ↦* vs ∗
      osFd (GF := GF) fd dq d ∗ osMeta (GF := GF) d.ino dqm m ∗
      osBytes (GF := GF) d.ino off.toNat dqb xs }}
    (App (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"ReadAt")) (Val #sl))
      (Val #off))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      os.ownFile f fd name dqf ∗ osFd fd dq d ∗ osMeta d.ino dqm m ∗
      osBytes d.ino off.toNat dqb xs ∗
      ∃ vs' : List w8, sl ↦* vs' ∗
        ⌜vs'.length = vs.length ∧
          ((n = W64 vs.length ∧ err = interface.nil ∧ vs' = xs.map Prod.fst) ∨
           err ≠ interface.nil)⌝ ∗
        fmtErrorOkOrNil err }}

/-- A racing `f.ReadAt(b, off)` (minibolt's `Snapshot`, which reads while the writer may write
past what it knows, or a meta page it does not hold): no `OsMeta`, and bytes of the file held at
any fractions, in ranges `rs` (each `(off, dq, xs)`: `osBytes path off dq xs`). The model makes
one `pread` (`wp_osPRead_racy`) per iteration, retried on `EINTR`, until `b` is full, a `pread`
reads nothing (`io.EOF`, whose value `eof` the client knows) or one fails. The result's `n`
bytes of `b` are exact at every held byte; with `nil` they are all of `b`, and with `io.EOF`
they reach every held byte inside `[off, off + len(b))`. A failure is a `*PathError`, so never
`io.EOF`. Past `n`, `b` holds anything. The read must end below `2^63`: past it the model's
offset (an `int64`) would wrap, and `pread` take a negative one. -/
abbrev os.File.ReadAt.specRacy : Prop :=
  ∀ (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sl : GoSlice) (vs : List w8)
    (off : w64) (dq : DFrac) (d : OsFd) (rs : List (Nat × DFrac × List ByteG))
    (eof : GoInterface),
  d.readable = true → 0 ≤ off.toInt → vs.length ≤ 0x40000000 → off.toNat + vs.length < 2 ^ 63 →
  {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name dqf ∗ sl ↦* vs ∗
      osFd (GF := GF) fd dq d ∗
      ([∗list] r ∈ rs, osBytes (GF := GF) d.ino r.1 r.2.1 r.2.2) ∗
      globalAddr io.EOF ↦□ eof }}
    (App (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"ReadAt")) (Val #sl))
      (Val #off))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      os.ownFile f fd name dqf ∗ osFd fd dq d ∗
      ([∗list] r ∈ rs, osBytes d.ino r.1 r.2.1 r.2.2) ∗
      ∃ vs' : List w8, sl ↦* vs' ∗
        ⌜vs'.length = vs.length ∧ n.toNat ≤ vs.length ∧
          (∀ i b, os.heldByte rs i b → off.toNat ≤ i → i < off.toNat + n.toNat →
            vs'[i - off.toNat]? = some b) ∧
          ((err = interface.nil ∧ n.toNat = vs.length) ∨
           (err = eof ∧ ∀ i b, os.heldByte rs i b → off.toNat ≤ i →
              i < off.toNat + vs.length → i < off.toNat + n.toNat) ∨
           (∃ pe : Loc, err = interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe))⌝ }}

/-- **`specRacy`, sharpened**: `io.EOF` only with fewer bytes than asked (`n < len(b)`: the model
returns it only when a `pread` reads nothing with `len(b) > 0`), and a failure's `*PathError`
(wrapping the errno) is one `fmt` formats (`fmtErrorOk`), of a known tree (`osErrKnown`: a
`*PathError` of a nonzero errno; F2b-2 (d), 2026-12-05), and witnesses that **the file system
can fail** (`⌜¬ FsNoErr⌝`: under the premises `FsNoErr` names a `pread` returns errno 0; session S6
folded the former `specRacyLtNoErr`/`specRacyLtW` into it). The held bytes are behind an accessor
(S4, 2026-11-18): the client's `P` and `os.heldAcc d.ino rs P E` (`Proof/os/HeldAcc.lean`), which
opens around each `pread` to bytes saying at least what the ranges `rs` say (bbolt's reader keeps
its pages' bytes in an invariant, so it cannot hold them across the call); the guarantees are over
`rs`. Holding the bytes is the instance `P := [∗list] osBytes rs` at `E := ⊤` (`os.heldAcc_own`;
`os.File.ReadAt.wp_racyLtOwn`, `Proof/os/ReadAtOwn.lean`). `specRacy` is a corollary
(`Proof/os/File__ReadAt.lean`). -/
abbrev os.File.ReadAt.specRacyLt : Prop :=
  ∀ (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sl : GoSlice) (vs : List w8)
    (off : w64) (dq : DFrac) (d : OsFd) (rs : List (Nat × DFrac × List ByteG)) (P : IProp GF)
    (E : CoPset) (eof : GoInterface),
  d.readable = true → 0 ≤ off.toInt → vs.length ≤ 0x40000000 → off.toNat + vs.length < 2 ^ 63 →
  ↑osN ⊆ E →
  {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name dqf ∗ sl ↦* vs ∗
      osFd (GF := GF) fd dq d ∗ P ∗ os.heldAcc d.ino rs P E ∗
      globalAddr io.EOF ↦□ eof }}
    (App (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"ReadAt")) (Val #sl))
      (Val #off))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      os.ownFile f fd name dqf ∗ osFd fd dq d ∗ P ∗
      ∃ vs' : List w8, sl ↦* vs' ∗
        ⌜vs'.length = vs.length ∧ n.toNat ≤ vs.length ∧
          (∀ i b, os.heldByte rs i b → off.toNat ≤ i → i < off.toNat + n.toNat →
            vs'[i - off.toNat]? = some b)⌝ ∗
        (⌜(err = interface.nil ∧ n.toNat = vs.length) ∨
           (err = eof ∧ n.toNat < vs.length ∧ ∀ i b, os.heldByte rs i b → off.toNat ≤ i →
              i < off.toNat + vs.length → i < off.toNat + n.toNat)⌝ ∨
         (∃ pe : Loc, ⌜err = interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe⌝ ∗
           fmtErrorOk err ∗ osErrKnown err ∗ ⌜¬ FsNoErr⌝)) }}

end spec

end EtcdGrove
end Perennial
