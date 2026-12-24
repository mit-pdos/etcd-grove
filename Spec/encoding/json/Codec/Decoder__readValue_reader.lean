module

public import Spec.encoding.json.Codec.Decoder__fetch_reader
public import Proof.encoding.json.ScanFirst

@[expose] public section
noncomputable section
namespace Perennial.encoding.json.Decoder
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

set_option linter.iris.style.nameCheck false
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

abbrev ioErr (x : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType errors.errorString.ty) #x

/-- One call of readValue on a fresh decoder. Only its scanner is needed.
On success the returned slice is valid JSON. On failure the caller can
distinguish a sentinel error, a reader error and an allocated syntax error.
The decoder is still available for the sticky error store. -/
abbrev firstReadValue.spec (rd : GoInterfaceOk)
    (S : Bool → IProp GF) (E : GoInterface → IProp GF) : Prop :=
    ∀ (dec c : Loc) (fs : GoFunc) (xe xu : Loc),
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗
       globalAddr io.ErrUnexpectedEOF ↦□ ioErr xu ∗ globalAddr io.EOF ↦□ ioErr xe ∗
       structFieldRef Codec go!"Scan" c ↦□ fs ∗ models_lab.jsoncodec.scanOk JsonScan.scanF fs ∗
       dec ↦ Decoder.mk (.ok rd) slice.nil 0 0 0 .nil false ∗ S false }}
      (App (Val (dec @!! go.GoType.PointerType Decoder.ty @!! go!"readValue")) (Val #c))
    {{ (b : GoSlice) (err : GoInterface), RET (PairV #b #err);
      ∃ d : Decoder, dec ↦ d ∗ ⌜d.r' = .ok rd ∧ d.err' = .nil⌝ ∗
        ((⌜err = .nil⌝ ∗ ∃ bs : List w8, b ↦* bs ∗ ⌜models_lab.jsoncodec.jsonValid JsonScan.scanF bs⌝) ∨
         (⌜err ≠ .nil⌝ ∗ (⌜err = ioErr xe ∨ err = ioErr xu⌝ ∨ E err ∨
            ∃ (x : Loc) (e : SyntaxError), x ↦ e ∗
              ⌜err = interface.mkOk (go.GoType.PointerType SyntaxError.ty) #x⌝))) }}

end Perennial.encoding.json.Decoder
