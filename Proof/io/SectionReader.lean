/-
**`io.SectionReader` and `io.CopyN`** (names only in Perennial; S4, 2026-11-18): the vocabulary of
their trust-boundary specs (`Spec/io/NewSectionReader.lean`, `Spec/io/CopyN.lean`), what bbolt's
`Tx.WriteTo` uses of them (tx.go: `io.CopyN(w, io.NewSectionReader(f, dataOffset, dataSize),
dataSize)`, `f` the database's `*os.File`). Lean-first (no Rocq counterpart).

* `io.secReader sr r off n` (exclusive): `sr` is a `*SectionReader` made by
  `NewSectionReader(r, off, n)` and not read yet: it reads `r`'s `ReadAt` from `off` up to
  `off + n` (Go's `SectionReader{r, off, off, off + n, n}`; the spec asks `off + n < 2^63`, so
  Go's overflow case, a limit of `MaxInt64`, does not arise). Only `CopyN`'s spec takes it, whole.
* `io.readerAtOk r P Hd` (persistent): the `io.ReaderAt` contract of `r`, by its client's resource
  `P` and a relation `Hd i x` (the byte at offset `i` may be `x`): `r.ReadAt(b, o)`, with `P`, at
  `0 ≤ o`, `len(b) ≤ 32 KiB` (`io.Copy`'s buffer) and `o + len(b) < 2^63`, returns `n` with
  `0 ≤ n ≤ len(b)` (as an unsigned `w64`, so `n` is not negative as an `int`) and the first `n`
  bytes of `b` related by `Hd` to the offsets `o, o + 1, ...`, keeping `P`; any well-typed error
  (`io.ptrTyped`: the copy compares it with `io.EOF`), which the copy does not inspect beyond `nil`
  and `io.EOF`. An `*os.File` has it from its racing read
  (`os.File.readerAtOk`, `Proof/os/ReaderAt.lean`).
* `io.writerPlain w` (pure; the spec plan's `writerPlain`, `SpecPlan/Spec/go_etcd_io/bbolt/Api.lean`):
  `w`'s dynamic type has no `ReadFrom` method. `io.Copy` calls `dst.ReadFrom(src)` when `dst`
  implements `io.ReaderFrom`; without it, it loops over `Read` and `Write`, which is what the spec
  of `CopyN` describes. `*io.PipeWriter` has it (`io.writerPlain_pipeWriter`).
-/
module

public import Perennial.Proof.io
public import Perennial.Code.io
public import Spec.fmt.ErrorOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section plain
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- See the file header. -/
def io.writerPlain (w : GoInterfaceOk) : Prop := methodSet w.ty !! go!"ReadFrom" = none

end plain

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`*io.PipeWriter` has no `ReadFrom`** (its method set: `Close`, `CloseWithError`, `Write`). -/
theorem io.writerPlain_pipeWriter [_root_.Perennial.io.PipeWriter.TypeAssumptions] (pw : val) :
    io.writerPlain ⟨go.GoType.PointerType _root_.Perennial.io.PipeWriter.ty, pw⟩ := by
  have h := go.method_set_is (t := go.GoType.PointerType _root_.Perennial.io.PipeWriter.ty)
    go!"ReadFrom"
  simp only [go.methodSetLookup] at h
  exact h

/-- **The `*SectionReader` `sr` of `r` from `off`, `n` bytes long** (exclusive; see the file
header): Go's `SectionReader{r, off, off, off + n, n}`, owned, at `0 ≤ off`, `0 ≤ n` and
`off + n < 2^63` (`NewSectionReader`'s premises). -/
def io.secReader (sr : Loc) (r : GoInterfaceOk) (off n : w64) : IProp GF :=
  iprop(⌜0 ≤ sint.Z off ∧ 0 ≤ sint.Z n ∧ off.toNat + n.toNat < 2 ^ 63⌝ ∗
    sr ↦ ({ r' := GoInterface.ok r, base' := off, off' := off, limit' := off + n, n' := n } :
      _root_.Perennial.io.SectionReader))

/-- **The `io.ReaderAt` `r`'s contract, by `P` and the byte relation `Hd`** (persistent; see the
file header); its error is `nil` or an `E`-error (F2b-2 (b), 2026-12-05: what `io.CopyN` passes on;
`E` defaults to `True`). -/
def io.readerAtOk (r : GoInterfaceOk) (P : IProp GF) (Hd : Nat → w8 → Prop)
    (E : GoInterface → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(□ ∀ (b : GoSlice) (vs : List w8) (o : w64),
    {{ ⌜0 ≤ sint.Z o ∧ vs.length ≤ 32768 ∧ o.toNat + vs.length < 2 ^ 63⌝ ∗ P ∗ b ↦* vs }}
      (App (App (Val #(methods r.ty go!"ReadAt" r.v)) (Val #b)) (Val #o))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        P ∗ ∃ vs' : List w8, b ↦* vs' ∗
          ⌜vs'.length = vs.length ∧ n.toNat ≤ vs.length ∧
            (∀ i x, vs'[i]? = some x → i < n.toNat → Hd (o.toNat + i) x) ∧
            _root_.Perennial.io.ptrTyped err⌝ ∗ (⌜err = GoInterface.nil⌝ ∨ E err) }})

instance io.readerAtOk_persistent (r : GoInterfaceOk) (P : IProp GF) (Hd : Nat → w8 → Prop)
    (E : GoInterface → IProp GF) : Persistent (io.readerAtOk r P Hd E) := by
  unfold io.readerAtOk; infer_instance

/-- **The `io.Writer` `w`'s contract** (persistent; moved here from the backend's `InvSnapshot`,
whose `backend.writerOk` is this, session S4, so that bbolt's `Tx.WriteTo` and `io.CopyN` state it
without the backend), by `Wr c bs`, the bytes `bs` written so far (`c`: whether a `Write` has
returned): `Write(p)` of a slice holding `chunk` (read at `dq`, given back) appends the first `k`
bytes of `chunk` and returns `k`, all of them unless the error is non-nil; (session S4) its error is
one `fmt` formats (`fmtErrorOkOrNil`: bbolt's `Tx.WriteTo` wraps it with `fmt.Errorf`; a pipe's
writer returns `io.ErrClosedPipe`, its reader end being only closed, `io.rcCloseOk`); and (F2b-2 (b),
2026-12-05) it is `nil` or an `E`-error (what `io.CopyN` passes on; `E` defaults to `True`). -/
def io.writerOk (w : GoInterfaceOk) (Wr : Bool → List w8 → IProp GF)
    (E : GoInterface → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(□ ∀ (p : GoSlice) (dq : DFrac) (chunk bs : List w8) (c : Bool),
    {{ p ↦*{dq} chunk ∗ Wr c bs }}
      (App (Val #(methods w.ty go!"Write" w.v)) (Val #p))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        ∃ k : Nat, p ↦*{dq} chunk ∗ Wr true (bs ++ chunk.take k) ∗
          ⌜sint.Z n = k ∧ k ≤ chunk.length ∧ (err = GoInterface.nil → k = chunk.length)⌝ ∗
          fmtErrorOkOrNil err ∗ (⌜err = GoInterface.nil⌝ ∨ E err) }})

instance io.writerOk_persistent (w : GoInterfaceOk) (Wr : Bool → List w8 → IProp GF)
    (E : GoInterface → IProp GF) : Persistent (io.writerOk w Wr E) := by
  unfold io.writerOk; infer_instance

/-- **The `io.Writer` `w`'s contract up to `L` bytes** (persistent; #88 W3e, coordinator-E 7457573510,
7458132819, 7458562239), shaped as `io.writerStream` (`Proof/io/WriterStream.lean`): `Write(p)` of a
slice holding `chunk` (read at `dq`, given back), promised only when the bytes written so far and the
chunk fit in `L` (`bs.length + chunk.length ≤ L`: what a file's writer gives, `io.writerStream`'s `lim`,
the file model's bound), from `Wr c bs` (`c`: whether a `Write` has returned) either returns `nil` having
written all of `chunk` (`n = len(chunk)`, `Wr true (bs ++ chunk)`), or returns an error `fmt` formats
(`fmtErrorOkOrNil`) of the error predicate `E`, and then either leaves the writer broken, `B bs chunk`
(the client's predicate of a failed write of `chunk` after `bs`), with `n < len(chunk)`, or has written
all of `chunk` (`n = len(chunk)`, `Wr true (bs ++ chunk)`): `io.CopyN` takes a full count as success
(`nonissues/go-io-copyn-success-after-full-write-error.md`). Every `io.writerOk` is one, its broken
state a prefix written (`io.writerOk_le`). Kept here until a general Perennial proposal lands
(`notes/perennial-changes.md`, "`io.writerOkLe`"). -/
def io.writerOkLe (w : GoInterfaceOk) (L : Nat) (Wr : Bool → List w8 → IProp GF)
    (B : List w8 → List w8 → IProp GF) (E : GoInterface → IProp GF := fun _ => iprop(True)) :
    IProp GF :=
  iprop(□ ∀ (p : GoSlice) (dq : DFrac) (chunk bs : List w8) (c : Bool),
    ⌜bs.length + chunk.length ≤ L⌝ →
    {{ p ↦*{dq} chunk ∗ Wr c bs }}
      (App (Val #(methods w.ty go!"Write" w.v)) (Val #p))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); p ↦*{dq} chunk ∗
        ((⌜err = GoInterface.nil ∧ sint.Z n = chunk.length⌝ ∗ Wr true (bs ++ chunk)) ∨
         (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOkOrNil err ∗ E err ∗
          ((⌜sint.Z n < chunk.length⌝ ∗ B bs chunk) ∨
           (⌜sint.Z n = chunk.length⌝ ∗ Wr true (bs ++ chunk))))) }})

instance io.writerOkLe_persistent (w : GoInterfaceOk) (L : Nat) (Wr : Bool → List w8 → IProp GF)
    (B : List w8 → List w8 → IProp GF) (E : GoInterface → IProp GF) :
    Persistent (io.writerOkLe w L Wr B E) := by
  unfold io.writerOkLe; infer_instance

/-- **An unbounded writer is bounded at any `L`**, its broken state a prefix written. -/
theorem io.writerOk_le (w : GoInterfaceOk) (L : Nat) (Wr : Bool → List w8 → IProp GF)
    (E : GoInterface → IProp GF) :
    io.writerOk w Wr E ⊢
      io.writerOkLe w L Wr (fun bs chunk => iprop(∃ k, ⌜k ≤ chunk.length⌝ ∗ Wr true (bs ++ chunk.take k)))
        E := by
  iintro #Hw
  iunfold io.writerOk at Hw
  iunfold io.writerOkLe
  imodintro
  iintro %p %dq %chunk %bs %c %_ %Φ !> Hpre HΦ
  iapply Hw $$ %p %dq %chunk %bs %c Hpre
  inext
  iintro %n %err ⟨%k, Hp, HWr, %h, #Hf, HE⟩
  obtain ⟨hn, hk, hnil⟩ := h
  iapply HΦ
  iframe Hp
  rcases err with ei | _
  · iright
    isplitr
    · ipureintro; intro h; cases h
    iframe Hf
    icases HE with (%h0 | HE)
    · cases h0
    iframe HE
    by_cases hkl : k = chunk.length
    · iright
      subst hkl
      rw [List.take_length]
      iframe HWr
      ipureintro; exact hn
    · ileft
      isplitr
      · ipureintro; omega
      iexists k
      iframe HWr
      ipureintro; exact hk
  · ileft
    have hkl : k = chunk.length := hnil rfl
    subst hkl
    rw [List.take_length]
    iframe HWr
    ipureintro; exact ⟨rfl, hn⟩

/-- **A writer's contract keeps a prefix** (#88 W3e): the bytes written start with `bs₀` once they do
(the backend's `snapshot.WriteTo`: what `io.writerOk_le`'s broken state then says is a write after `bs₀`). -/
theorem io.writerOk_pre (w : GoInterfaceOk) (Wr : Bool → List w8 → IProp GF)
    (E : GoInterface → IProp GF) (bs₀ : List w8) :
    io.writerOk w Wr E ⊢ io.writerOk w (fun c bs => iprop(Wr c bs ∗ ⌜bs₀ <+: bs⌝)) E := by
  iintro #Hw
  iunfold io.writerOk at Hw
  iunfold io.writerOk
  imodintro
  iintro %p %dq %chunk %bs %c %Φ !> ⟨Hp, HWr, %hpre⟩ HΦ
  iapply Hw $$ %p %dq %chunk %bs %c [Hp HWr]
  · iframe
  inext
  iintro %n %err ⟨%k, Hp, HWr, %h, #Hf, HE⟩
  iapply HΦ
  iexists k
  try dsimp only
  iframe Hp
  isplitl [HWr]
  · iframe HWr
    ipureintro; exact List.IsPrefix.trans hpre (List.prefix_append _ _)
  iframe Hf HE
  ipureintro; exact h

/-- **A writer bounded at `L` is bounded at any `L' ≤ L`.** -/
theorem io.writerOkLe_mono (w : GoInterfaceOk) (L L' : Nat) (Wr : Bool → List w8 → IProp GF)
    (B : List w8 → List w8 → IProp GF) (E : GoInterface → IProp GF) (h : L' ≤ L) :
    io.writerOkLe w L Wr B E ⊢ io.writerOkLe w L' Wr B E := by
  iintro #Hw
  iunfold io.writerOkLe at Hw
  iunfold io.writerOkLe
  imodintro
  iintro %p %dq %chunk %bs %c %hle %Φ !> Hpre HΦ
  have hle' : bs.length + chunk.length ≤ L := Nat.le_trans hle h
  iapply Hw $$ %p %dq %chunk %bs %c %hle' Hpre
  iexact HΦ

/-- **The writer's contract at a weaker error predicate** (F2b-2 (c), 2026-12-05). -/
theorem io.writerOk_weaken (w : GoInterfaceOk) (Wr : Bool → List w8 → IProp GF)
    (E E' : GoInterface → IProp GF) :
    (□ ∀ e, E e -∗ E' e) ⊢ io.writerOk w Wr E -∗ io.writerOk w Wr E' := by
  iintro #HEE #Hw
  iunfold io.writerOk at Hw
  iunfold io.writerOk
  imodintro
  iintro %p %dq %chunk %bs %c %Φ !> Hpre HΦ
  iapply Hw $$ %p %dq %chunk %bs %c Hpre
  inext
  iintro %n %err ⟨%k, Hp, HWr, %h, #Hf, HE⟩
  iapply HΦ
  iexists k
  iframe
  isplitr
  · ipureintro; exact h
  isplitl []
  · iexact Hf
  icases HE with (%h0 | HE)
  · ileft; ipureintro; exact h0
  · iright; iapply HEE $$ HE

/-- The writer's contract at `True`, its default. -/
theorem io.writerOk_true (w : GoInterfaceOk) (Wr : Bool → List w8 → IProp GF)
    (E : GoInterface → IProp GF) : io.writerOk w Wr E ⊢ io.writerOk w Wr := by
  iintro #Hw
  iapply io.writerOk_weaken w Wr E (fun _ => iprop(True)) $$ [] Hw
  iintro !> %e _
  itrivial

end defs

end EtcdGrove
end Perennial
