/-
Three remaining Go helper contracts for review. The two conclusions are
the probe's method calls. No witness or helper implementation is installed.
-/
module

public import TimeMethods
public import Net.Proof.models_lab.jsoncodec.Scan.Lits
public import Proof.errors.ErrStr

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.ProbeTime
open Iris Iris.BI Iris.ProofMode

/-- Digits and the six punctuation or letter bytes used by the formatter.
The strict helper can still reject a year or a zone. -/
def formatByte (c : w8) : Prop :=
  (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ c.toNat ∈ [43, 45, 46, 58, 84, 90]

theorem formatByte_plain {c : w8} (h : formatByte c) : JsonScan.plainEnc c := by
  simp [formatByte] at h
  unfold JsonScan.plainEnc
  omega

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [time.Assumptions]

/-- Only the call made by MarshalJSON, with its opening quote and nanos enabled. -/
abbrev formatSpec : Prop :=
  ∀ (t : time.Time) (l : Loc) (b : GoSlice), t.loc' = l →
    {{ (globalAddr time.Local ↦□ l ∗ b ↦* [W8 34] ∗ ownSliceCap w8 b (DFrac.own 1) : IProp GF) }}
      (App (App (Val (t @!! time.Time.ty @!! go!"appendFormatRFC3339")) (Val #b)) (Val #true))
    {{ (x : GoSlice), RET #x;
        ∃ s : List w8, x ↦* (W8 34 :: s) ∗ ownSliceCap w8 x (DFrac.own 1) ∗
          ⌜20 ≤ s.length ∧ ∀ c ∈ s, formatByte c⌝ }}

/-- The byte-slice fast path must preserve the input for the fallback. -/
abbrev fastSpec : Prop :=
  ∀ (s : GoSlice) (bs : List w8) (l : Loc),
    {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ s ↦* bs ∗ globalAddr time.Local ↦□ l }}
      (App (App (Val #(functions time.parseRFC3339 [go.GoType.SliceType go.byte])) (Val #s)) (Val #l))
    {{ (t : time.Time) (ok : Bool), RET (PairV #t #ok); s ↦* bs }}

/-- Go's parse returns nil or a *ParseError. On failure its Error method
can be called repeatedly. No relation between the input and time is needed. -/
def parseResult (err : GoInterface) : IProp GF :=
  iprop(⌜err = GoInterface.nil⌝ ∨ ∃ p : Loc,
    ⌜err = interface.mkOk (go.GoType.PointerType time.ParseError.ty) #p⌝ ∗
    □ (∀ Φ : val → IProp GF, ▷ (∀ s : GoString, Φ #s) -∗
      WP (App (Val #(methods (go.GoType.PointerType time.ParseError.ty) go!"Error" #p))
        (Val #())) {{ Φ }}))

/-- Only the RFC 3339 layout passed to Parse by the strict helper. -/
abbrev fallbackSpec : Prop :=
  ∀ (bs : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg_id.time }}
      (App (App (Val (@! time.Parse)) (Val #(go!"2006-01-02T15:04:05Z07:00"))) (Val #bs))
    {{ (t : time.Time) (e : GoInterface), RET (PairV #t #e); parseResult e }}

/-- The generated method set supplies the leaf, formatting and signature
facts. No extra premise about errors.Is or fmt is required. -/
theorem printable (e : GoInterface) :
    parseResult (GF := GF) e ⊢ http.errStrOk e := by
  unfold parseResult
  iintro H
  icases H with (%h | ⟨%p, %h, #HE⟩)
  · subst e; iapply http.errStrOk_nil
  subst e
  have hm := fun m => go.method_set_is (t := go.GoType.PointerType time.ParseError.ty) m
  have ha := hm go!"As"; have hu := hm go!"Unwrap"; have hi := hm go!"Is"
  have hf := hm go!"Format"; have he := hm go!"Error"
  simp only [go.methodSetLookup_cons, go.methodSetLookup_nil, gooseReduceIteDecide] at ha hu hi hf he
  unfold http.errStrOk
  iright
  iexists ⟨go.GoType.PointerType time.ParseError.ty, #p⟩
  isplitr
  · ipureintro; rfl
  isplitr
  · iexact HE
  isplitl
  rotate_left
  · ipureintro; exact ⟨hf, he⟩
  unfold http.errTreeOk
  iintro !> %target %Ht
  iexists (· = interface.mkOk (go.GoType.PointerType time.ParseError.ty) #p), (fun _ => False)
  isplitr
  · ipureintro
    exact ⟨rfl, _root_.Perennial.errors.treeTyped_pointer _ _ ⟨_, _, rfl, rfl⟩⟩
  iapply _root_.Perennial.errors.errorIsTree_leaf _ _ _
    (by simp [_root_.Perennial.errors.isLeafError, ha, hu]) (by simp [hi])

theorem marshal (hFormat : formatSpec (GF := GF) (hG := hG)) :
    ∀ (t : time.Time) (l : Loc), t.loc' = l →
    {{ (globalAddr time.Local ↦□ l : IProp GF) }}
      (App (Val (t @!! time.Time.ty @!! go!"MarshalJSON")) (Val #()))
    {{ (x : GoSlice) (err : GoInterface), RET (PairV #x #err);
        (⌜err = interface.nil⌝ ∗ ∃ s : List w8,
          x ↦* (W8 34 :: (s ++ [W8 34])) ∗ ⌜∀ c ∈ s, JsonScan.plainEnc c⌝) ∨
        ⌜err ≠ interface.nil⌝ }} := by
  apply time.Time.MarshalJSON.of_append
  apply time.Time.appendStrictRFC3339.of_format
  intro t l b ht
  iintro %Φ H HΦ
  iapply (hFormat t l b ht) $$ H
  iintro !> %x ⟨%s, Hs, Hc, %hs⟩
  iapply HΦ
  iexists s
  iframe Hs Hc
  ipureintro
  exact ⟨hs.1, fun c hc => formatByte_plain (hs.2 c hc)⟩

theorem unmarshal (hFast : fastSpec (GF := GF) (hG := hG))
    (hFallback : fallbackSpec (GF := GF) (hG := hG)) :
    ∀ (p : Loc) (s : GoSlice) (bs : List w8),
    {{ (isPkgInit (PROP := IProp GF) pkg_id.time ∗ p ↦ zero_val time.Time ∗ s ↦* bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType time.Time.ty @!! go!"UnmarshalText")) (Val #s))
    {{ (err : GoInterface) (t : time.Time), RET #err; p ↦ t ∗ http.errStrOk err }} := by
  apply time.Time.UnmarshalText.of_parse
  apply time.parseStrictRFC3339.of_parsers _ http.errStrOk_nil hFast
  intro bs
  iintro %Φ H HΦ
  iapply (hFallback bs) $$ H
  iintro !> %t %e He
  iapply HΦ
  iapply printable $$ He

#print axioms printable
#print axioms marshal
#print axioms unmarshal
end Perennial.EtcdGrove.ProbeTime
