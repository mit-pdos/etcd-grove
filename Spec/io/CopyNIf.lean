/-
A synchronous reader can consume the last byte of a snapshot before the writer returns.
The writer in this version of CopyN may require evidence about every offered chunk on entry
to Write, including the chunk that completes the copy.
-/
module

public import Spec.io.CopyN

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A bounded writer that accepts an offered prefix satisfying `ok`. The return contract is
the same as for `writerOkLe`, including the possibility of a short write. -/
def io.writerOkLeIf (w : GoInterfaceOk) (L : Nat) (Wr : Bool → List w8 → IProp GF)
    (B : List w8 → List w8 → IProp GF) (E : GoInterface → IProp GF) (ok : List w8 → Prop) :
    IProp GF :=
  iprop(□ ∀ (p : GoSlice) (dq : DFrac) (chunk bs : List w8) (c : Bool),
    ⌜bs.length + chunk.length ≤ L ∧ ok (bs ++ chunk)⌝ →
    {{ p ↦*{dq} chunk ∗ Wr c bs }}
      (App (Val #(methods w.ty go!"Write" w.v)) (Val #p))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); p ↦*{dq} chunk ∗
        ((⌜err = GoInterface.nil ∧ sint.Z n = chunk.length⌝ ∗ Wr true (bs ++ chunk)) ∨
         (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOkOrNil err ∗ E err ∗
          ((⌜sint.Z n < chunk.length⌝ ∗ B bs chunk) ∨
           (⌜sint.Z n = chunk.length⌝ ∗ Wr true (bs ++ chunk))))) }})

instance io.writerOkLeIf_persistent (w : GoInterfaceOk) (L : Nat) (Wr : Bool → List w8 → IProp GF)
    (B : List w8 → List w8 → IProp GF) (E : GoInterface → IProp GF) (ok : List w8 → Prop) :
    Persistent (io.writerOkLeIf w L Wr B E ok) := by
  unfold io.writerOkLeIf; infer_instance

/-- A writer that accepts every bounded offer can ignore the additional evidence. -/
theorem io.writerOkLe.writerOkLeIf (w : GoInterfaceOk) (L : Nat) (Wr : Bool → List w8 → IProp GF)
    (B : List w8 → List w8 → IProp GF) (E : GoInterface → IProp GF) (ok : List w8 → Prop) :
    io.writerOkLe w L Wr B E ⊢ io.writerOkLeIf w L Wr B E ok := by
  iintro #Hw
  iunfold io.writerOkLe at Hw
  iunfold io.writerOkLeIf
  imodintro
  iintro %p %dq %chunk %bs %c %h %Φ !> Hpre HΦ
  iapply Hw $$ %p %dq %chunk %bs %c %h.1 Hpre
  iexact HΦ

/-- Each offered prefix after `bs₀` consists of consecutive section bytes starting at `off`.
`writerOkLeIf` bounds the whole offer by the initial length plus the requested count. -/
abbrev io.CopyN.specIf : Prop :=
  ∀ (w : GoInterfaceOk) (Wr : Bool → List w8 → IProp GF) (B : List w8 → List w8 → IProp GF)
    (c : Bool) (bs₀ : List w8)
    (sr : Loc) (r : GoInterfaceOk) (off n : w64) (P : IProp GF) (Hd : Nat → w8 → Prop)
    (E : GoInterface → IProp GF),
  io.writerPlain w → 0 ≤ sint.Z n →
  {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗
      io.writerOkLeIf w (bs₀.length + n.toNat) Wr B E
        (fun bs => ∃ ys, bs = bs₀ ++ ys ∧ ∀ j x, ys[j]? = some x → Hd (off.toNat + j) x) ∗
      Wr c bs₀ ∗ io.secReader sr r off n ∗ io.readerAtOk r P Hd E ∗ P }}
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
