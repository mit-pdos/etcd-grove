/-
`(*bufio.Writer).WriteString(s)` (Go 1.27.3 `bufio.go`) of a healthy writer, for a text that fits in the room left in the buffer: buffers
it, sends nothing, returns its length and `nil`. (A longer text goes to the underlying writer, by its `WriteString` if it has one: out of
scope.)
Lean-first (real start-up, 2026-12-25; no Rocq counterpart).
-/
module

public import Proof.bufio.Own

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.bufio.Assumptions]

/-- See the file header. -/
abbrev bufio.Writer.WriteString.spec : Prop :=
  ∀ (bw : Loc) (wi : GoInterfaceOk) (J Q : List w8 → IProp GF) (Ew : GoInterface → IProp GF)
    (sz : Nat) (sent pend : List w8) (s : GoString) (hs : pend.length + s.length ≤ sz),
  {{ bufio.ownBufWriter bw wi J Q Ew sz sent pend interface.nil ∗ □ Q (sent ++ pend ++ s) }}
    (App (Val (bw @!! go.GoType.PointerType _root_.Perennial.bufio.Writer.ty @!! go!"WriteString")) (Val #s))
  {{ RET (PairV #(W64 (s.length : Int)) #interface.nil); bufio.ownBufWriter bw wi J Q Ew sz sent (pend ++ s) interface.nil }}

end spec

end EtcdGrove
end Perennial
