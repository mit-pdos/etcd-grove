/-
`(*MuxConn).Read(p)` (`cmux.go`): its `bufferedReader`'s.
-/
module

public import Proof.github_com.soheilhy.cmux.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]
variable [π : NetProtoGS]

/-- See the file header. -/
abbrev cmux.MuxConn.Read.spec : Prop :=
  ∀ (mc : Loc) (ii : GoInterfaceOk) (Rd : List w8 → IProp GF) (sn : Bool) (R : List w8) (p : GoSlice) (xs : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux ∗ cmux.isMuxConn mc ii ∗ connReadOk ii Rd ∗ ⌜0 < xs.length⌝ ∗
      cmux.sniffRd (mc.[cmux.MuxConn, go!"buf"]) Rd sn R ∗ p ↦* xs }}
    (App (Val (mc @!! go.GoType.PointerType cmux.MuxConn.ty @!! go!"Read")) (Val #p))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length⌝ ∗
        p ↦* (ys ++ xs.drop ys.length) ∗ cmux.sniffRd (mc.[cmux.MuxConn, go!"buf"]) Rd sn (R ++ ys) ∗
        (⌜err = interface.nil ∧ ys ≠ []⌝ ∨ ⌜ys = []⌝ ∗ connErrOk err) }}

end spec

end EtcdGrove
end Perennial
