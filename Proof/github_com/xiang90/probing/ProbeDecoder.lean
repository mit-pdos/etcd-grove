/-
A probe uses its decoder exactly once. The reader resource travels with the
new decoder until that call, with no codec registration needed to create it.
-/
module

public import Spec.github_com.xiang90.probing.Worker
public import Spec.encoding.json.Codec.getCodec
public import Spec.encoding.json.Codec.unmarshalElems
public import Spec.encoding.json.Codec.Decoder__readValue_reader

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.xiang90.probing.Assumptions]

open github_com.xiang90.probing

def probing.probeDecoder (fresh : GoInterface → IProp GF) (d : Loc) : IProp GF :=
  iprop(∃ rd : GoInterfaceOk, d ↦ encoding.json.Decoder.mk (.ok rd) slice.nil 0 0 0 .nil false ∗
    fresh (.ok rd))

theorem probing.NewDecoder.wp_proof (fresh : GoInterface → IProp GF) :
    probing.newProbeDecoder.spec (hG := hG) fresh (probing.probeDecoder fresh) := by
  intro rd
  wp_start as Hrd
  wp_auto
  iapply HΦ
  iunfold probing.probeDecoder
  iexists rd
  iframe

omit package_sem in
/-- A program that retained the unregistered registry half cannot obtain
the precondition of getCodec. -/
theorem probing.unset_excludes_set (fm fu : GoFunc) :
    encoding.json.codecUnset (GF := GF) ∗ encoding.json.codecSetWith fm fu ⊢ False := by
  unfold encoding.json.codecUnset encoding.json.codecSetWith
  iintro ⟨Hu, -, -, %c, %Hne, #Hc, -⟩
  icombine Hu Hc gives %Heq
  exact absurd Heq.symm Hne

/-- The generated method sets of *Health have neither a direct JSON
unmarshaler nor an element dispatch. -/
theorem probing.healthCodecRoute (p : Loc) :
    go.typeSetContains (go.PointerType Health.ty) encoding.json.modelUnmarshaler.ty = false ∧
    encoding.json.elemsNone (GF := GF) (interface.mkOk (go.PointerType Health.ty) #p) := by
  constructor
  · go_type_set
  · haveI : go.NotLayoutModelled Health.ty := ⟨by unfold Health.ty; decide⟩
    exact encoding.json.elemsNone_other Health.ty Health.underlying 25 rfl (by decide) (by decide) _

/-- Syntax errors returned by the decoder carry their own Error method
and are leaves of the error tree. -/
theorem probing.SyntaxError.Error.wp_proof (x : Loc) (e : encoding.json.SyntaxError) :
    x ↦ e ⊢ |==> (http.errStrOk (GF := GF)
      (interface.mkOk (go.GoType.PointerType encoding.json.SyntaxError.ty) #x)) := by
  have h := fun m => go.method_set_is (t := go.GoType.PointerType encoding.json.SyntaxError.ty) m
  have hAs := h go!"As"; have hU := h go!"Unwrap"; have hIs := h go!"Is"
  have hF := h go!"Format"; have hE := h go!"Error"
  simp only [go.methodSetLookup_cons, go.methodSetLookup_nil, gooseReduceIteDecide] at hAs hU hIs hF hE
  iintro He
  iStructNamed He
  ipersist msg
  imodintro
  iunfold http.errStrOk
  iright
  iexists ⟨go.GoType.PointerType encoding.json.SyntaxError.ty, #x⟩
  isplitr
  · ipureintro; rfl
  isplitr
  · iintro !> %Φ HΦ
    wp_method_call
    wp_call
    wp_auto
    iapply HΦ
  isplitl
  rotate_left
  · ipureintro; exact ⟨hF, hE⟩
  iunfold http.errTreeOk
  iintro !> %target %Ht
  iexists (· = interface.mkOk (go.GoType.PointerType encoding.json.SyntaxError.ty) #x),
    (fun _ => False)
  isplitr
  · ipureintro
    exact ⟨rfl, _root_.Perennial.errors.treeTyped_pointer _ _ ⟨_, _, rfl, rfl⟩⟩
  iapply _root_.Perennial.errors.errorIsTree_leaf
    ⟨go.GoType.PointerType encoding.json.SyntaxError.ty, #x⟩ _ _
    (by simp [_root_.Perennial.errors.isLeafError, hAs, hU]) (by simp [hIs])

/-- The registry is an additional resource, independent of what bytes a
response reader can produce. -/
def probing.withCodec (reader : GoInterface → IProp GF) (fm fu : GoFunc)
    (rd : GoInterface) : IProp GF :=
  iprop(reader rd ∗ encoding.json.codecSetWith fm fu)

/-- The *first* read of a JSON value. The bytes are passed to the
registered function. Read errors are kept, syntax errors are built
locally, and the decoder is needed only to store the sticky error. -/
abbrev probing.readValue.spec (reader : GoInterface → IProp GF) (fm fu : GoFunc)
    (valid : List w8 → Prop) : Prop :=
  ∀ (d c : Loc) (rd : GoInterfaceOk),
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗
        encoding.json.codecFnsWith fm fu c ∗ reader (.ok rd) ∗
        d ↦ encoding.json.Decoder.mk (.ok rd) slice.nil 0 0 0 .nil false }}
      (App (Val (d @!! go.GoType.PointerType encoding.json.Decoder.ty @!! go!"readValue")) (Val #c))
    {{ (b : GoSlice) (err : GoInterface), RET (PairV #b #err);
        (⌜err = .nil⌝ ∗ ∃ bs : List w8, b ↦* bs ∗ ⌜valid bs⌝) ∨
        (⌜err ≠ .nil⌝ ∗ (∃ dec : encoding.json.Decoder, d ↦ dec) ∗
          (http.errStrOk err ∨ ∃ (x : Loc) (e : encoding.json.SyntaxError),
            ⌜err = interface.mkOk (go.GoType.PointerType encoding.json.SyntaxError.ty) #x⌝ ∗ x ↦ e)) }}

/-- A codec for Health needs to preserve ownership even on failure.
The generic jsoncodec.unmarshalOk only relates the error to success.
A worker also needs the error's printable message. -/
abbrev probing.unmarshalHealth.spec (fu : GoFunc) (valid : List w8 → Prop) : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (hh : Loc), valid bs →
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing ∗ b ↦* bs ∗
        hh ↦ zero_val Health }}
      (App (App (Val #fu) (Val #b)) (Val #(interface.mkOk (go.PointerType Health.ty) #hh)))
    {{ (err : GoInterface), RET #err; http.errStrOk err ∗ ∃ h : Health, hh ↦ h }}

/-- Decode dispatch with a registered codec. The etcd deployment does
not currently register one. The streaming decoder looks it up before
reading even the first byte of the response. -/
theorem probing.Decoder.Decode.wp_proofProbe (reader : GoInterface → IProp GF)
    (fm fu : GoFunc) (valid : List w8 → Prop)
    (hget : encoding.json.getCodec.spec (GF := GF) (hG := hG))
    (helem : encoding.json.unmarshalElems.spec (GF := GF) (hG := hG))
    (hread : probing.readValue.spec (hG := hG) reader fm fu valid)
    (hunmarshal : probing.unmarshalHealth.spec (GF := GF) (hG := hG) fu valid) :
    probing.decodeProbe.spec (hG := hG)
      (probing.probeDecoder (probing.withCodec reader fm fu)) := by
  intro d hh
  wp_start as ⟨Hdec, Hh⟩
  iunfold probing.probeDecoder at Hdec
  icases Hdec with ⟨%rd, Hd, Hrd⟩
  iunfold probing.withCodec at Hrd
  icases Hrd with ⟨Hrd, #Hset⟩
  wp_auto
  wp_apply hget fm fu $$ Hset as %c #Hfns
  wp_apply hread d c rd $$ [$Hfns $Hrd $Hd] as %b %err Hr
  icases Hr with (⟨%Herr, %bs, Hb, %Hvalid⟩ | ⟨%Herr, ⟨%dec, Hd⟩, He⟩)
  · subst Herr
    obtain ⟨hno, hnone⟩ := probing.healthCodecRoute (GF := GF) hh
    wp_auto
    try simp only [hno, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply helem.1 b _ hnone
    iunfold encoding.json.codecFnsWith at Hfns
    icases Hfns with ⟨-, #Hu, -⟩
    wp_auto
    wp_apply hunmarshal b bs hh Hvalid $$ [$Hb $Hh] as %err Hret
    iapply HΦ
    iexact Hret
  · cases err with
    | nil => exact absurd rfl Herr
    | ok ei =>
      ihave Hmsg : (|==> http.errStrOk (GoInterface.ok ei) : IProp GF) $$ [He]
      · icases He with (He | ⟨%x, %e, %Hxe, He⟩)
        · imodintro; iexact He
        rw [Hxe]
        iapply probing.SyntaxError.Error.wp_proof $$ He
      imod Hmsg with Hmsg
      wp_auto
      iapply HΦ
      iframe Hmsg
      iexists zero_val Health; iexact Hh

/-- The two sentinel errors returned by readValue are printable, even
when the reader supplies no bytes at all. -/
theorem probing.ioErrors :
    isPkgInit (PROP := IProp GF) pkg_id.encoding.json ⊢
      ∃ x y : Loc,
        globalAddr _root_.Perennial.io.EOF ↦□ encoding.json.Decoder.ioErr x ∗
        globalAddr _root_.Perennial.io.ErrUnexpectedEOF ↦□ encoding.json.Decoder.ioErr y ∗
        http.errStrOk (encoding.json.Decoder.ioErr x) ∗ http.errStrOk (encoding.json.Decoder.ioErr y) := by
  iintro #Hjson
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave Hi := _root_.Perennial.io.isInit_access $$ Hio
  icases Hi with ⟨-, -, -, -, #He, #Hu, -⟩
  iunfold _root_.Perennial.errors.newVar at He Hu
  icases He with ⟨%x, #Hxe, -, #Hmx⟩
  icases Hu with ⟨%y, #Hyu, -, #Hmy⟩
  ihave #Hx := http.errorString_errStrOk x _ $$ Hmx
  ihave #Hy := http.errorString_errStrOk y _ $$ Hmy
  iexists x, y
  iframe Hxe Hyu Hx Hy

/-- Erase the protocol parameters of a still-exclusive HTTP reader. The
probe does not rely on any particular response prefix. -/
def probing.reader (H : http.HttpNet GF) (rd : GoInterface) : IProp GF :=
  iprop(∃ R γ st r, http.respReader H rd R γ st r)

omit package_sem in
/-- respRead_spec supplies the count, new bytes, pointer typing (the
comparison with io.EOF), and the error methods. No terminal-read law is
claimed here. -/
theorem probing.wp_read (H : http.HttpNet GF)
    (hread : http.respRead_spec (GF := GF) (hG := hG) H)
    (rd : GoInterfaceOk) (p : GoSlice) (xs : List w8) (eof : GoInterface) :
    {{ probing.reader H (.ok rd) ∗ p ↦* xs ∗ globalAddr _root_.Perennial.io.EOF ↦□ eof }}
      (App (Val #(methods rd.ty go!"Read" rd.v)) (Val #p))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length⌝ ∗
          p ↦* (ys ++ xs.drop ys.length) ∗ probing.reader H (.ok rd) ∗
          http.errStrOk err ∗ ⌜_root_.Perennial.io.ptrTyped err⌝ }} := by
  iintro %Φ ⟨Hr, Hp, #Heof⟩ HΦ
  iunfold probing.reader at Hr
  icases Hr with ⟨%R, %γ, %st, %r, Hr⟩
  wp_apply (hread _ rd R γ st r p xs eof rfl) $$ [$Hr $Hp $Heof]
    as %n %err ⟨%ys, %Hys, -, Hp, Hr, #He, -, %Het, -⟩
  iapply HΦ
  iexists ys
  iframe Hp He
  isplitr
  · ipureintro; exact Hys
  isplitl [Hr]
  · iunfold probing.reader; iexists R, γ, st, r ++ ys; iexact Hr
  ipureintro; exact Het

end proof
end Perennial.EtcdGrove
