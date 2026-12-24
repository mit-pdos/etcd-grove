/-
The snapshot restore path calls `reflect.DeepEqual` on two 32-byte slices.
Restore needs equal visible bytes to compare true. Perennial pins the function table entry
to the opaque `reflect.DeepEqual.impl` (`reflect.Assumptions.DeepEqual_unfold`).
The map and checker contracts on that body do not cover byte slices.
-/
module

public import Perennial.GeneratedProof.reflect

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProgramLogic

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The two interface arguments hold `[]byte` values. Only the 32 visible
bytes of each slice are held read-only. Their backing arrays may overlap. -/
abbrev reflect.DeepEqual.implSpec_bytes32 (impl : val) : Prop :=
  ∀ (a b : GoSlice) (xs ys : List w8), xs.length = 32 → ys.length = 32 →
    {{ (a ↦*□ xs : IProp GF) ∗ b ↦*□ ys }}
      (App (App (Val impl) (Val #(interface.mkOk (go.SliceType go.byte) #a)))
        (Val #(interface.mkOk (go.SliceType go.byte) #b)))
    {{ (v : Bool), RET #v; ⌜xs = ys → v = true⌝ }}

include sem in
/-- Trust-boundary assumption for `v3Manager.copyAndVerifyDB`. Go 1.27.3
`reflect/deepequal.go:229–238,98–110` dispatches these arguments to the
slice case. Both have length 32, hence neither slice is nil. It returns
true for identical starts and otherwise calls `bytealg.Equal` on the two
byte views. Neither path writes either view or needs the spare capacity.
The postcondition only constrains the result for equal byte lists. An independent byte loop
in `examples/axiomcx/deepequalbytes32` checks both argument orders and
overlapping arrays under -race with normal and purego builds (#102, 8023813352). -/
axiom reflect.DeepEqual.implOk_bytes32 [_root_.Perennial.reflect.Assumptions] :
  reflect.DeepEqual.implSpec_bytes32 (GF := GF) (hG := hG) _root_.Perennial.reflect.DeepEqual.impl

end Perennial.EtcdGrove
