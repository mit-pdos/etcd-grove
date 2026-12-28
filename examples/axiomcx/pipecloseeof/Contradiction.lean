/-
**The pipe axioms refute Go's `CloseWithError(io.EOF)`** (found 2026-12-28; kept for the record and not built: the
three axioms it uses are gone). Over the texts of `lean` at 248d9f4c3ec: open a pipe promised to `Φ := False`, close its
writer with `io.EOF`'s value, and read `io.MultiReader` of an empty buffer and the pipe. The axioms prove that the read
never returns `io.EOF`; in Go it returns `0, io.EOF` at once (`pipecloseeof_test.go`). `closeWrite` stores `io.EOF` for a
nil error (`io/pipe.go`), so a close with `io.EOF` is a clean close, and `CloseWithError`'s premise asked for `Φ` at a nil
error only. Checked with `lake env lean` in a tree that has the axioms.
-/
module

public import Proof.io.Pipe
public import Proof.io.PipeWriter__CloseWithError
public import Proof.io.MultiReader

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [_root_.Perennial.io.Assumptions]

/-- The four calls one after another, each `WP` in the postcondition of the one before. -/
theorem pipe_closed_with_EOF_never_EOF (eof : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.io ∗ http.ioEOF eof ⊢
      WP (App (Val (@! _root_.Perennial.io.Pipe)) (Val #())) {{ fun v => iprop(∃ pr pw : Loc, ⌜v = PairV #pr #pw⌝ ∗
        WP (App (Val (pw @!! go.GoType.PointerType _root_.Perennial.io.PipeWriter.ty @!! go!"CloseWithError"))
            (Val #eof)) {{ fun _ =>
          iprop(∀ (sl p : GoSlice) (b : Loc) (xs : List w8),
            sl ↦* [interface.mkOk (go.GoType.PointerType _root_.Perennial.bytes.Buffer.ty) #b,
              interface.mkOk (go.GoType.PointerType _root_.Perennial.io.PipeReader.ty) #pr] -∗
            bufferM.ownBuffer b [] -∗ p ↦* xs -∗
            WP (App (Val (@! _root_.Perennial.io.MultiReader)) (Val #sl)) {{ fun m => iprop(∃ ri : GoInterfaceOk,
              ⌜m = #(GoInterface.ok ri)⌝ ∗
              WP (App (Val #(methods ri.ty go!"Read" ri.v)) (Val #p)) {{ fun w =>
                iprop(∃ (n : w64) (err : GoInterface), ⌜w = PairV #n #err ∧ err ≠ eof⌝) }}) }}) }}) }} := by
  iintro ⟨#Hio, #Heof⟩
  have hne : (isPkgInit (PROP := IProp GF) pkg_id.io ∗ http.ioEOF eof) ⊢ ⌜eof ≠ GoInterface.nil⌝ := by
    iintro ⟨#Hio, #Heof⟩
    ihave HE := _root_.Perennial.io.eof_of_init $$ Hio
    iunfold _root_.Perennial.errors.newVar at HE
    icases HE with ⟨%x, #HE, -⟩
    iunfold http.ioEOF at Heof
    ihave %h := typedPointsto_agree_wand _ _ _ _ _ $$ Heof HE
    subst h
    ipureintro; simp [interface.mkOk]
  ihave %hnil := hne $$ [$Hio $Heof]
  ihave ⟨#HEOF, #HECP⟩ := io.pipeOwnErrs_errStrOk $$ Hio
  wp_apply io.Pipe.wp_proof (fun _ => False) iprop(True) (fun _ => False) http.errStrOk $$ []
    as %pr %pw ⟨-, Hpw, Hrs⟩
  · iframe #
  iexists pr, pw
  isplitr
  · ipureintro; rfl
  wp_apply io.PipeWriter.CloseWithError.wp_proof pw _ _ _ false [] eof $$ [Hpw] as -
  · iframe Hpw
    isplitr
    · ipureintro; exact fun h => hnil h
    iright; imodintro; iunfold http.ioEOF at Heof; iapply HEOF $$ Heof
  iintro %sl %p %b %xs Hsl Hb Hp
  ihave ⟨Hr, -⟩ := Hrs $$ []
  · itrivial
  wp_apply io.MultiReader.wp_proof sl _ b [] _ (fun _ => False) http.errStrOk $$ [$Hio $Hsl $Hb $Hr] as %l Hm
  iunfold http.streamReads at Hm
  icases Hm with ⟨%Src, %e, #He, #Hok, HS, -⟩
  iunfold http.ioEOF at Heof He
  ihave %h := typedPointsto_agree_wand _ _ _ _ _ $$ Heof He
  subst h
  iunfold http.streamReaderOk at Hok
  icases Hok with ⟨%ri, %hri, #Hread⟩
  iexists ri
  isplitr
  · ipureintro; rw [← hri]
  wp_apply Hread $$ [HS Hp] as %n %err ⟨%ys, %zs, %hpost, -⟩
  · unfold http.ioEOF; iframe HS Hp Heof
  iexists n, err
  ipureintro
  refine ⟨rfl, fun h => ?_⟩
  exact (hpost.2.2.2 h).elim fun _ ht => ht

end EtcdGrove
end Perennial
