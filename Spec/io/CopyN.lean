/-
`io.CopyN(w, sr, n)` of a fresh `*SectionReader` (names only in Perennial, with its callees `Copy`,
`copyBuffer`, `LimitReader`, `(*LimitedReader).Read` and `(*SectionReader).Read`; S4, 2026-11-18):
the trust boundary (an axiom in `Proof/io/CopyN.lean`), stated over the section reader
(`io.secReader`), the contract of its `io.ReaderAt` (`io.readerAtOk`), the writer's up to the `n` bytes copied
(`io.writerOkLe w (bs₀.length + n) Wr B`, `Proof/io/SectionReader.lean`; #88 W3e, 2026-12-06: a `*os.File`'s bounded
stream is one, and an unbounded `io.writerOk`, as `io.Pipe`'s writer has it, is one by `io.writerOk_le`) and
`io.writerPlain` (`Proof/io/SectionReader.lean`). bbolt's `Tx.WriteTo` (tx.go) copies its data pages
this way. Lean-first.

Go 1.27's `io.go`, which the spec describes: `CopyN` is `Copy(dst, LimitReader(src, n))`, then
`(n, nil)` if all `n` came, else what `Copy` returned with `io.EOF` for a `nil` error. `Copy` is
`copyBuffer(dst, src, nil)`: a `*LimitedReader` has no `WriteTo`, and `dst` no `ReadFrom`
(`writerPlain`), so it loops over a buffer of `min(32 KiB, max(n, 1))` bytes: `nr, er :=
src.Read(buf)` (the limited reader truncates to what is left of `n`, the section reader to what
is left of the section, and reads `ReadAt(p, off + read so far)`); if `nr > 0`, `nw, ew :=
dst.Write(buf[0:nr])`, `written += nw`, and stop on `ew != nil` or `nw != nr`; stop on `er != nil`.
The writer's contract gives `0 ≤ nw ≤ nr` (no `errInvalidWrite`), and the reader's `0 ≤ nr ≤
len(buf)` (no panic slicing `buf[0:nr]`); every read but the last is written whole, so the bytes
written are those of the section from `off` on, in order.
-/
module

public import Proof.io.SectionReader
public import Proof.errors.ErrStr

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

/-- `io.CopyN(w, sr, n)`, for a writer `w` without `ReadFrom` (`writerPlain`) whose contract
(`writerOkLe`, broken state `B`) is at `Wr c bs₀`, and a fresh section reader `sr` of `r` from `off`, `n`
bytes long, whose `ReadAt` contract (`readerAtOk r P Hd`) is at `P`: either writes some `bs`
(`Wr c' (bs₀ ++ bs)`, `c'` true if a `Write` returned, else `c`, with nothing written), at most `n`
bytes, each related by `Hd` to its offset in the reader (`off + j`), and returns `len(bs)` and an error
that is `nil` exactly when all `n` bytes were written; or (#88 W3e, coordinator-E 7458132819) a `Write`
failed, leaving the writer broken (`B out xs`), and returns an error. It may not return (a `ReadAt`
that keeps returning `0, nil`: partial correctness). Its error (F2b-2 (b), 2026-12-05) is `nil` or
`io.EOF` (`http.errStrOk`), or one a `Write` or a `ReadAt` returned, of the contracts' error predicate
`E`. -/
abbrev io.CopyN.spec : Prop :=
  ∀ (w : GoInterfaceOk) (Wr : Bool → List w8 → IProp GF) (B : List w8 → List w8 → IProp GF)
    (c : Bool) (bs₀ : List w8)
    (sr : Loc) (r : GoInterfaceOk) (off n : w64) (P : IProp GF) (Hd : Nat → w8 → Prop)
    (E : GoInterface → IProp GF),
  io.writerPlain w → 0 ≤ sint.Z n →
  {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ io.writerOkLe w (bs₀.length + n.toNat) Wr B E ∗ Wr c bs₀ ∗
      io.secReader sr r off n ∗ io.readerAtOk r P Hd E ∗ P }}
    (App (App (App (Val (@! _root_.Perennial.io.CopyN)) (Val #(GoInterface.ok w)))
      (Val #(interface.mkOk (go.GoType.PointerType _root_.Perennial.io.SectionReader.ty) #sr)))
      (Val #n))
  {{ (written : w64) (err : GoInterface), RET (PairV #written #err);
      P ∗ (http.errStrOk err ∨ E err) ∗
      ((∃ (c' : Bool) (bs : List w8), Wr c' (bs₀ ++ bs) ∗
        ⌜sint.Z written = bs.length ∧ bs.length ≤ n.toNat ∧
          (∀ j x, bs[j]? = some x → Hd (off.toNat + j) x) ∧
          (err = GoInterface.nil ↔ bs.length = n.toNat) ∧
          (c' = true ∨ (c' = c ∧ bs = []))⌝) ∨
       (⌜err ≠ GoInterface.nil⌝ ∗ ∃ out xs : List w8, B out xs)) }}

end spec

end EtcdGrove
end Perennial
