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
