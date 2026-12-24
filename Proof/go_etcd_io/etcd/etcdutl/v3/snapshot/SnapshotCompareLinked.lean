/- The final comparison of v3Manager.copyAndVerifyDB. -/
module

public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.Base

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]

abbrev byteArg (s : GoSlice) : GoInterface := interface.mkOk (go.SliceType go.byte) #s

/-- Restore compares the saved trailer with the digest of exactly the
bytes preceding it. Only the equal-input case needs a specified result. -/
abbrev compare32 (impl : val) : Prop :=
  ∀ (a b : GoSlice) (xs ys : List w8), xs.length = 32 → ys.length = 32 →
    {{ (a ↦*□ xs : IProp GF) ∗ b ↦*□ ys }}
      (App (App (Val impl) (Val #(byteArg a))) (Val #(byteArg b)))
    {{ (v : Bool), RET #v; ⌜xs = ys → v = true⌝ }}

/-- A full trailer read and the computed digest agree byte for byte. -/
theorem wp_compare [_root_.Perennial.reflect.Assumptions]
    (hcmp : compare32 (GF := GF) _root_.Perennial.reflect.DeepEqual.impl)
    (a b : GoSlice) (xs : List w8) (dq : DFrac) (hx : xs.length = 32) :
    {{ (a ↦* xs : IProp GF) ∗ b ↦*{dq} xs }}
      (App (App (Val (@! _root_.Perennial.reflect.DeepEqual))
        (Val #(byteArg a))) (Val #(byteArg b)))
    {{ RET #true; True }} := by
  iintro %Φ ⟨Ha, Hb⟩ HΦ
  ipersist Ha
  ipersist Hb
  rw [func_unfold]
  iapply (hcmp a b xs xs hx hx) $$ [$Ha $Hb]
  inext
  iintro %v %hv
  rw [hv rfl]
  iapply HΦ
  itrivial

end Perennial.EtcdGrove.restore
