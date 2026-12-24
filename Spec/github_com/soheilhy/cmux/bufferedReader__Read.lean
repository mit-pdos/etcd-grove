/-
`(*bufferedReader).Read(p)` (`buffer.go`): the kept bytes not yet returned since the last `reset`, if any (never more than
those, with no error), else the source's `Read`. What `connReadOk` asks of a connection's `Read`.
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
abbrev cmux.bufferedReader.Read.spec : Prop :=
  ∀ (b : Loc) (ii : GoInterfaceOk) (Rd : List w8 → IProp GF) (sn : Bool) (R : List w8) (p : GoSlice) (xs : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux ∗ cmux.isBufSrc b ii ∗ connReadOk ii Rd ∗ ⌜0 < xs.length⌝ ∗
      cmux.sniffRd b Rd sn R ∗ p ↦* xs }}
    (App (Val (b @!! go.GoType.PointerType cmux.bufferedReader.ty @!! go!"Read")) (Val #p))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length⌝ ∗
        p ↦* (ys ++ xs.drop ys.length) ∗ cmux.sniffRd b Rd sn (R ++ ys) ∗
        (⌜err = interface.nil ∧ ys ≠ []⌝ ∨ ⌜ys = []⌝ ∗ connErrOk err) }}

end spec

end EtcdGrove
end Perennial
