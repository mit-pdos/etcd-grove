/-
`(*membershippb.Attributes).PbModelDecode(b, depth)` (#37 IRR step 1, 2026-12-04, `etcdserverpb.Member`'s files without `ID`, `ClientURLs` and `IsLearner`): `b` decoded into a `Attributes` being
decoded (`attrsDecSt`), merging (`attrsDecodeInto`); `false` at depth 0 or where it errs. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbAttributes

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev Attributes.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : AttrsC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  {{ attrsDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType membershippb.Attributes.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', attrsDecSt l c' ∗
      ⌜if depth = W64 0 then ok = false
        else match attrsDecodeInto c bs with
          | none => ok = false
          | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
