/-
One fetch from a streaming reader. A Read may overwrite every byte of
the scratch space, fail after returning data, or return zero bytes with
no error. Once it returns zero bytes with EOF or unexpected EOF it
cannot supply more bytes. This is the state readValue needs for a
second fetch when a number ends at EOF. No bound on the stream length.
-/
module

public import Proof.encoding.json.DecoderModel
public import Perennial.Proof.io.Reader

@[expose] public section
noncomputable section
namespace Perennial.encoding.json
open Iris Iris.BI

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

abbrev Decoder.fetch_reader.readSpec (rd : GoInterfaceOk)
    (S : Bool → IProp GF) (E : GoInterface → IProp GF) : Prop :=
  ∀ (dead : Bool) (p : GoSlice) (xs : List w8) (eof ue : GoInterface),
    ⊢ {{ S dead ∗ p ↦* xs ∗ globalAddr io.EOF ↦□ eof ∗ globalAddr io.ErrUnexpectedEOF ↦□ ue }}
      (App (Val #(methods rd.ty go!"Read" rd.v)) (Val #p))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      ∃ ys c : List w8, ⌜sint.Z n = ys.length ∧ io.scratchOut xs ys c ∧
        (dead = true → ys = []) ∧ io.ptrTyped err⌝ ∗
        p ↦* c ∗ E err ∗
        S (dead || (decide (ys = []) && (decide (err = eof) || decide (err = ue)))) }}

/-- A successful fetch extends the retained buffer. An error leaves
its bytes intact, even when Read used all the free space as scratch.
Only unexpected EOF needs to certify the terminal state. -/
abbrev Decoder.fetch_reader.spec (rd : GoInterfaceOk)
    (S : Bool → IProp GF) (E : GoInterface → IProp GF) : Prop :=
  ∀ (dec : Loc) (d : Decoder) (bs : List w8) (dead : Bool) (xe : Loc) (ue : GoInterface),
    d.r' = .ok rd → ue ≠ .nil → decBufOk d bs → bs.length - sint.nat d.prevStart' < 2 ^ 60 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗
       globalAddr io.ErrUnexpectedEOF ↦□ ue ∗
       globalAddr io.EOF ↦□ interface.mkOk (go.GoType.PointerType errors.errorString.ty) #xe ∗
       dec ↦ d ∗ d.buf' ↦* bs ∗ ownSliceCap w8 d.buf' (DFrac.own 1) ∗
       S dead }}
      (App (Val (dec @!! go.GoType.PointerType Decoder.ty @!! go!"fetch")) (Val #()))
    {{ (err : GoInterface), RET #err; ∃ (d' : Decoder) (ys : List w8) (next : Bool),
       dec ↦ d' ∗ d'.buf' ↦* (bs.drop (sint.nat d.prevStart') ++ ys) ∗
       ownSliceCap w8 d'.buf' (DFrac.own 1) ∗ S next ∗
       ⌜d'.r' = d.r' ∧ d'.err' = d.err' ∧ d'.prevStart' = 0 ∧
         d'.prevEnd' = d.prevEnd' - d.prevStart' ∧ d'.baseOffset' = d.baseOffset' + d.prevStart' ∧
         3 * sint.Z d'.buf'.cap < 2 ^ 63⌝ ∗
       (⌜err = .nil ∧ ys ≠ [] ∧ dead = false ∧ next = false⌝ ∨
        (⌜ys = [] ∧ err ≠ .nil ∧ (err = ue → next = true)⌝ ∗
          (⌜err = ue⌝ ∨ (⌜io.ptrTyped err⌝ ∗ E err)))) }}

end Perennial.encoding.json
