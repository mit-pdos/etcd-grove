/-
The timestamp premises of the two peer probe reviews, checked together.
The witnesses are for consistency only. Neither witness is installed in a
method table. The last two theorems require a pin to the body being proved.
-/
module

public import Perennial.Proof.time
public import Net.Proof.models_lab.jsoncodec.Scan.Lits
public import Proof.errors.ErrStr

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The responder encodes time.Now(), with its location frozen by time initialization.
Go may reject the time before writing anything. See the adjacent probe_test.go. -/
abbrev time.Time.MarshalJSON.implSpecLocal (impl : val) : Prop :=
  ∀ (t : time.Time) (l : Loc), t.loc' = l →
  {{ (globalAddr time.Local ↦□ l : IProp GF) }}
    (App (App (Val impl) (Val #t)) (Val #()))
  {{ (x : GoSlice) (err : GoInterface), RET (PairV #x #err);
      (⌜err = interface.nil⌝ ∗ ∃ s : List w8,
        x ↦* (34#8 :: (s ++ [34#8])) ∗ ⌜∀ c ∈ s, JsonScan.plainEnc c⌝) ∨
      ⌜err ≠ interface.nil⌝ }}

/-- The worker decodes a copy of the unquoted bytes into a fresh temporary.
It needs ownership of the temporary and a printable error on return. -/
abbrev time.Time.UnmarshalText.implSpecZero (impl : val) : Prop :=
  ∀ (p : Loc) (s : GoSlice) (bs : List w8),
  {{ (isPkgInit (PROP := IProp GF) pkg_id.time ∗ p ↦ zero_val time.Time ∗ s ↦* bs : IProp GF) }}
    (App (App (Val impl) (Val #p)) (Val #s))
  {{ (err : GoInterface) (t : time.Time), RET #err; p ↦ t ∗ http.errStrOk err }}

/-- Always allocate the JSON representation of Go's zero time. -/
theorem time.Time.MarshalJSON.implOkLocal_witness :
    time.Time.MarshalJSON.implSpecLocal (GF := GF) (hG := hG)
      (LamV BAnon (Lam BAnon (Pair
        (App (Val (GoInstruction (Convert go.string (go.SliceType go.byte))))
          (Val #(go!"\"0001-01-01T00:00:00Z\""))) (Val #(interface.nil : GoInterface))))) := by
  intro t l _
  wp_start
  wp_apply wp_string_to_bytes (go!"\"0001-01-01T00:00:00Z\"") as %sl ⟨Hsl, -⟩
  iapply HΦ
  ileft
  isplitr
  · ipureintro; rfl
  iexists (go!"0001-01-01T00:00:00Z")
  isplitl [Hsl]
  · simp only [List.cons_append, List.nil_append]; iexact Hsl
  ipureintro
  decide

/-- Leave the temporary at zero and return nil. The spec makes no claim
about which strings parse successfully or which timestamp is returned. -/
theorem time.Time.UnmarshalText.implOkZero_witness :
    time.Time.UnmarshalText.implSpecZero (GF := GF) (hG := hG)
      (λ: "t", λ: "text", #(interface.nil : GoInterface) : val) := by
  intro p s bs
  wp_start as ⟨Hp, -⟩
  iapply HΦ
  isplitl [Hp]
  · iexact Hp
  iapply http.errStrOk_nil

/-- The method premise of probing.Health.JSONModelMarshal in 8d53e148409. -/
theorem probing.timeMarshal_of_impl (impl : val)
    [MethodUnfold time.Time.ty go!"MarshalJSON" impl]
    (h : time.Time.MarshalJSON.implSpecLocal (GF := GF) (hG := hG) impl) :
    ∀ (t : time.Time) (l : Loc), t.loc' = l →
    {{ (globalAddr time.Local ↦□ l : IProp GF) }}
      (App (Val #(methods time.Time.ty go!"MarshalJSON" #t)) (Val #()))
    {{ (x : GoSlice) (err : GoInterface), RET (PairV #x #err);
        (⌜err = interface.nil⌝ ∗ ∃ s : List w8,
          x ↦* (34#8 :: (s ++ [34#8])) ∗ ⌜∀ c ∈ s, JsonScan.plainEnc c⌝) ∨
        ⌜err ≠ interface.nil⌝ }} := by
  intro t l ht
  wp_start as #Hl
  wp_apply (h t l ht) $$ [$Hl] as %x %e Hret
  iapply HΦ; iexact Hret

/-- The method premise of probing.decodeNow in 3c72df12348. -/
theorem probing.timeUnmarshal_of_impl (impl : val)
    [MethodUnfold (go.GoType.PointerType time.Time.ty) go!"UnmarshalText" impl]
    (h : time.Time.UnmarshalText.implSpecZero (GF := GF) (hG := hG) impl) :
    ∀ (p : Loc) (s : GoSlice) (bs : List w8),
    {{ (isPkgInit (PROP := IProp GF) pkg_id.time ∗ p ↦ zero_val time.Time ∗ s ↦* bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType time.Time.ty @!! go!"UnmarshalText")) (Val #s))
    {{ (err : GoInterface) (t : time.Time), RET #err; p ↦ t ∗ http.errStrOk err }} := by
  intro p s bs
  wp_start as ⟨Hp, Hs⟩
  wp_apply (h p s bs) $$ [$Hpkg $Hp $Hs] as %e %t Hret
  iapply HΦ; iexact Hret

#print axioms time.Time.MarshalJSON.implOkLocal_witness
#print axioms time.Time.UnmarshalText.implOkZero_witness
#print axioms probing.timeMarshal_of_impl
#print axioms probing.timeUnmarshal_of_impl
end proof
end Perennial.EtcdGrove
