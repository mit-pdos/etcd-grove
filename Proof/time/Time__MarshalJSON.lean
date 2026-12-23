/- Proposed contract for the body of time.Time.MarshalJSON and a consistency
witness. Theorems only. The handler takes this contract as a premise until
Perennial pins the method and the time boundary has been reviewed. -/
module

public import Perennial.Proof.time
public import Net.Proof.models_lab.jsoncodec.Scan.Lits

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- MarshalJSON at time.Local may fail. On success its fresh bytes are a quoted
plain string, enough to validate and compact the output without examining a date.
The location condition is essential. As in Spec/time/Time__FormatBroken.lean,
time initialization freezes Local and retains no writable ownership of localLoc.
This contract would be unsound for an arbitrary writable Location. See
notes/axiom-review/probe-response/ for the Go evidence and error cases. -/
abbrev time.Time.MarshalJSON.implSpecLocal (impl : val) : Prop :=
  ∀ (t : time.Time) (l : Loc), t.loc' = l →
  {{ (globalAddr time.Local ↦□ l : IProp GF) }}
    (App (App (Val impl) (Val #t)) (Val #()))
  {{ (x : GoSlice) (err : GoInterface), RET (PairV #x #err);
      (⌜err = interface.nil⌝ ∗ ∃ s : List w8,
        x ↦* (34#8 :: (s ++ [34#8])) ∗ ⌜∀ c ∈ s, JsonScan.plainEnc c⌝) ∨
      ⌜err ≠ interface.nil⌝ }}

/-- A consistency witness only. This body allocates the two bytes of an
empty quoted string on each call. It is never used for program execution. -/
theorem time.Time.MarshalJSON.implOkLocal_witness :
    time.Time.MarshalJSON.implSpecLocal (GF := GF) (hG := hG)
      (LamV BAnon (Lam BAnon (Pair
        (App (Val (GoInstruction (Convert go.string (go.SliceType go.byte))))
          (Val #(go!"\"\""))) (Val #(interface.nil : GoInterface))))) := by
  intro t l he
  wp_start
  wp_apply wp_string_to_bytes (go!"\"\"") as %sl ⟨Hsl, -⟩
  iapply HΦ
  ileft
  isplitr
  · ipureintro; rfl
  iexists []
  isplitl [Hsl]
  · simp only [List.nil_append]; iexact Hsl
  ipureintro; simp

end proof
end Perennial.EtcdGrove
