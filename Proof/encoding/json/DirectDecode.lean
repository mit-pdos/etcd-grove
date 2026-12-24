/-
First streaming decode for a program with no registered codec.
The scanner must work at the typed nil receiver captured by decoderCodec.
-/
module

public import Proof.encoding.json.Codec.Decoder__readValue_reader
public import Proof.encoding.json.Codec.Decoder__badStart_reader
public import Proof.encoding.json.Codec.Decoder__fetch_conn
public import Proof.encoding.json.Codec.endsInNumber
public import Proof.encoding.json.Results
public import Perennial.Proof.reflect.Link
public import Perennial.Proof.reflect.Results
public import Proof.encoding.json.Init
public import Proof.encoding.json.Registry

@[expose] public section

noncomputable section
namespace Perennial.encoding.json
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
set_option linter.iris.style.nameCheck false
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

variable [encoding.json.Assumptions] [reflect.Assumptions] [HasExt reflectExt]

/-- The lock protects the lookup. The captured receiver is the typed nil
constructed by reflect.Zero. The scanner must work on this receiver, so
a promoted method requiring a dereference cannot satisfy the premise. -/
theorem directDecoderCodec (T : go.GoType) (p : Loc)
    (ht : go.typeSetContains (go.PointerType T) modelElem.ty = true)
    (F : List w8 → Bool → w64 × w64) :
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ codecDirect ∗
       models_lab.jsoncodec.scanOk F (methods (go.PointerType T) go!"JSONModelScan" #(null : Loc)) }}
      (App (Val (@! decoderCodec)) (Val #(interface.mkOk (go.PointerType T) #p)))
    {{ (out : Loc), RET #out; ∃ fs : GoFunc,
       structFieldRef Codec go!"Scan" out ↦□ fs ∗ models_lab.jsoncodec.scanOk F fs }} := by
  wp_start as ⟨#Hdirect, #Hscan⟩
  iunfold codecDirect at Hdirect
  icases Hdirect with ⟨#Hsync, ⟨%γ, #Hmu⟩, #Hnil⟩
  wp_auto
  wp_apply sync.Mutex.wp_Lock γ (globalAddr codecMu) codecInv $$ [Hsync Hmu] as ⟨Hown, Hinv⟩
  · iframe Hmu
  unfold codecInv
  icases Hinv with ⟨%c, Hhalf⟩
  icombine Hhalf Hnil gives %Heq
  subst c
  wp_apply sync.Mutex.wp_Unlock γ (globalAddr codecMu)
      iprop(∃ c : Loc, typedPointsto (globalAddr encoding.json.codec) c (DFrac.own (1 : Qp).half))
      $$ [Hsync Hmu Hown Hhalf]
  · iframe Hmu Hown
    iexists null; iexact Hhalf
  simp only [ht]
  wp_auto
  wp_apply reflect.wp_ValueOf.1 (t := go.PointerType T) (u := go.PointerType T) 22 1 #p
    (kindOf_pointer T) (directIfaceN_pointer T)
  wp_apply reflect.Value.wp_Kind
  wp_apply reflect.Value.wp_Type _ (by show W64 22 ≠ W64 0; decide)
    (by show W64 22 &&& W64 512 = W64 0; decide)
  wp_apply reflect.wp_Zero.2 (V := Loc) (T := go.PointerType T) (u := go.PointerType T) 22 1
    (kindOf_pointer T) (directIfaceN_pointer T) (by simp [go.isInterfaceType])
    (by simp [go.isUntypedNil])
  wp_apply reflect.Value.wp_Interface.1 _ T (zero_val Loc) rfl rfl
    (by show W64 22 &&& W64 31 = W64 22; decide) (by show W64 22 &&& W64 736 = W64 0; decide)
  simp only [ht, ↓reduceIte]
  wp_auto
  -- Name the translated closure without copying its body.
  have foldScan (e : Expr) : RecV BAnon "b" e = (#(func.mk BAnon "b" e) : val) := by
    rw [go.intoVal_unfold GoFunc]
  rw [foldScan]
  iapply wp_fupd
  wp_auto
  iStructNamed «$r0»
  ipersist Scan
  ipersist m
  imodintro
  iapply HΦ
  iexists _
  iframe Scan
  iunfold models_lab.jsoncodec.scanOk at Hscan
  icases Hscan with ⟨%hb, #Hscan⟩
  iunfold models_lab.jsoncodec.scanOk
  isplitr
  · ipureintro; exact hb
  iintro !> %s %dq %bs %eof %Ψ Hs HΨ
  rw [← foldScan]
  wp_call
  wp_auto
  -- The method triple proves a normal return. The deferred recover
  -- sees nil and cannot enter the unsupported promotion case.
  wp_apply wp_with_defer_recover as %defer %pnc Hdefer Hpnc
  rw [show zero_val Loc = null from rfl]
  wp_apply Hscan $$ Hs
  iintro Hs
  wp_auto
  wp_apply wp_recoverPanic $$ Hpnc as Hpnc
  iapply HΨ $$ Hs


/-- The destination owns P until a complete, valid JSON value is read.
An early error leaves P intact and gets stored on the decoder. Only a
successful read hands P to the destination method, which must return Q
even if decoding the value fails. E describes errors the caller can use. -/
theorem directDecode (T : go.GoType) (p dec : Loc)
    (ht : go.typeSetContains (go.PointerType T) modelElem.ty = true)
    (hu : go.typeSetContains (go.PointerType T) modelUnmarshaler.ty = true)
    (rd : GoInterfaceOk) (S : Bool → IProp GF) (E : GoInterface → IProp GF)
    (hread : Decoder.fetch_reader.readSpec rd S E)
    (P Q : IProp GF) (hkeep : P ⊢ Q)
    (hsyntax : ∀ (x : Loc) (e : SyntaxError), x ↦ e ⊢ |==>
       E (interface.mkOk (go.GoType.PointerType SyntaxError.ty) #x))
    (hdecode : ∀ (b : GoSlice) (bs : List w8), models_lab.jsoncodec.jsonValid JsonScan.scanF bs →
      ⊢ {{ P ∗ b ↦* bs }}
        (App (App (Val (p @!! go.GoType.PointerType T @!! go!"JSONModelUnmarshal"))
          (Val #b)) (Val #(interface.mkOk (go.PointerType T) #p)))
      {{ (err : GoInterface), RET #err; E err ∗ Q }})
    (xe xu : Loc) :
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ codecDirect ∗
        models_lab.jsoncodec.scanOk JsonScan.scanF (methods (go.PointerType T) go!"JSONModelScan" #(null : Loc)) ∗
        globalAddr io.ErrUnexpectedEOF ↦□ Decoder.ioErr xu ∗ globalAddr io.EOF ↦□ Decoder.ioErr xe ∗
        E (Decoder.ioErr xu) ∗ E (Decoder.ioErr xe) ∗
        dec ↦ Decoder.mk (.ok rd) slice.nil 0 0 0 .nil false ∗ S false ∗ P }}
      (App (Val (dec @!! go.GoType.PointerType Decoder.ty @!! go!"Decode"))
        (Val #(interface.mkOk (go.PointerType T) #p)))
    {{ (err : GoInterface), RET #err; E err ∗ Q }} := by
  wp_start as ⟨#Hdirect, #Hscan, #Hu, #He, Hpu, Hpe, Hd, Hread, HP⟩
  wp_auto
  wp_apply directDecoderCodec T p ht JsonScan.scanF $$ [$Hdirect $Hscan] as %c ⟨%fs, #Hfs, #Hok⟩
  have hskip := skipSpace.wp_proof (hG := hG) isSpace.wp_proof
  have hfetch := Decoder.fetch_reader.wp_proof rd S E hread
  have hbad := Decoder.firstBadStart rd S E hfetch hskip
  have hrv := Decoder.firstReadValue rd S E hfetch hskip endsInNumber.wp_proof hbad
  wp_apply hrv dec c fs xe xu $$ [Hd Hread] as %b %err ⟨%d, Hd, %Hd0, Hr⟩
  · iframe Hd Hread Hfs He Hu Hok
  icases Hr with (⟨%Herr, %bs, Hb, %Hvalid⟩ | ⟨%Hne, HE⟩)
  · subst err
    wp_auto
    simp only [hu, ↓reduceIte]
    wp_auto
    wp_apply hdecode b bs Hvalid $$ [$HP $Hb] as %err Hret
    iapply HΦ $$ Hret
  cases err with
  | nil => exact absurd rfl Hne
  | ok ei =>
    ihave Hprint : (|==> E (.ok ei)) $$ [HE Hpu Hpe]
    · icases HE with (%Hio | HE | ⟨%x, %e, Hx, %Heq⟩)
      · imodintro
        rcases Hio with h | h
        · rw [h]; iexact Hpe
        · rw [h]; iexact Hpu
      · imodintro; iexact HE
      · rw [Heq]; iapply hsyntax x e $$ Hx
    imod Hprint
    wp_auto
    iapply HΦ
    iframe Hprint
    iapply hkeep $$ HP

end Perennial.encoding.json
