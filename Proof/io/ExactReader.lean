/-
**Readers of an exact number of bytes, and the right to read a stream** (2026-12-28).

* `io.exactStream ri S E` (persistent): `ri.Read(p)` as `io.readerStream` says it, for every buffer (no
  bound on the position), and a call that returns an error delivers no bytes: `io.Pipe`'s reader
  (`pipe.read` returns `0, p.readCloseError()`, `io/pipe.go`).
* `io.exactReader rc size image` (exclusive): the right to read `rc` from its start: at most `size`
  bytes come out, and once `size` have, they satisfy `image`. Nothing is said of what `io.EOF` means:
  a pipe closed with `io.EOF` itself ends early. Its errors are `http.errStrOk`.
* `io.streams r Φ E` (exclusive; `backend.readerStreams`): the right to read `r` from its start, whose
  complete streams, those ended by `io.EOF`, satisfy `Φ`; every other error satisfies `E`. `r` is not
  itself a `*multiReader`, which `multiReader.Read` flattens (`io/multi.go`). `r` may use the whole
  buffer as scratch space (`scratchOut`).
Lean-first.
-/
module

public import Proof.io.ReaderStream
public import Proof.net.http.Boundary

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
def io.exactStream (ri : GoInterfaceOk) (S : List w8 → IProp GF)
    (E : GoInterface → IProp GF) : IProp GF :=
  iprop(□ ∀ (r : List w8) (p : GoSlice) (xs : List w8),
    {{ S r ∗ p ↦* xs }}
      (App (Val #(methods ri.ty go!"Read" ri.v)) (Val #p))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length ∧
            (err ≠ GoInterface.nil → ys = [])⌝ ∗
          io.errAt (fun _ => E) (r ++ ys) err ∗
          p ↦* (ys ++ xs.drop ys.length) ∗ S (r ++ ys) }})

instance io.exactStream_persistent (ri : GoInterfaceOk) (S : List w8 → IProp GF)
    (E : GoInterface → IProp GF) : Persistent (io.exactStream ri S E) := by
  unfold io.exactStream; infer_instance

/-- An exact stream is a stream (`io.ReadFull`'s premise). -/
theorem io.exactStream_readerStream (ri : GoInterfaceOk) (S : List w8 → IProp GF)
    (E : GoInterface → IProp GF) :
    io.exactStream ri S E ⊢ io.readerStream ri S (fun _ => E) := by
  iintro #H
  unfold io.readerStream
  iunfold io.exactStream at H
  iintro !> %r %p %xs %Φ !> ⟨-, HS, Hp⟩ HΦ
  iapply H $$ %r %p %xs [$HS $Hp]
  inext
  iintro %n %err ⟨%ys, %hy, He, Hp, HS⟩
  iapply HΦ
  iexists ys
  iframe He Hp HS
  ipureintro; exact ⟨hy.1, hy.2.1⟩

/-- See the file header. -/
def io.exactReader (rc : GoInterface) (size : Nat) (image : List w8 → Prop) : IProp GF :=
  iprop(∃ (ri : GoInterfaceOk) (S : List w8 → IProp GF), ⌜rc = GoInterface.ok ri⌝ ∗
    io.exactStream ri S http.errStrOk ∗
    □ (∀ r, S r -∗ ⌜r.length ≤ size ∧ (size ≤ r.length → image r)⌝) ∗ S [])

/-- See the file header. -/
def io.streams (r : GoInterface) (Φ : List w8 → Prop) (E : GoInterface → IProp GF) : IProp GF :=
  iprop(∃ (ri : GoInterfaceOk) (S : List w8 → IProp GF) (e : GoInterface),
    ⌜r = GoInterface.ok ri ∧ ri.ty ≠ go.GoType.PointerType _root_.Perennial.io.multiReader.ty⌝ ∗
    globalAddr _root_.Perennial.io.EOF ↦□ e ∗
    _root_.Perennial.io.readerOkOut _root_.Perennial.io.scratchOut ri S
      (fun bs err => iprop((⌜err = e⌝ ∗ ⌜Φ bs⌝) ∨ (⌜err ≠ e⌝ ∗ E err))) ∗ S [])

end defs

end EtcdGrove
end Perennial
