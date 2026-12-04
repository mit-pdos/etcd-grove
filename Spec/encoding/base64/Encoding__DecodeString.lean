/-
`(*Encoding).DecodeString(s)` (`encoding/base64`, go1.27.3 `base64.go`), for a padded encoding
(`padChar` `=`): a fresh slice of the decoded bytes and an error; for an encoding that decodes padded
base64 (`decOk`), the error is `nil` exactly when `s` without its newlines (`dropNL`) is padded base64
text over the encoding's alphabet (`b64Ok`).
Proved in `Proof/encoding/base64/Encoding__DecodeString.lean`. Lean-first (prove-authcrypto, 2026-11-21).
`spec_dec` (#81 group S, 2026-12-03): with or without padding, and the decoded bytes (`b64Dec`).
-/
module

public import Proof.encoding.base64.DecBytes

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
variable [package_sem : _root_.Perennial.encoding.base64.Assumptions]

/-- `e.DecodeString(s)` (`e` padded with `=`). -/
abbrev base64.Encoding.DecodeString.spec : Prop :=
  ∀ (e : Loc) (enc : _root_.Perennial.encoding.base64.Encoding) (dqe : DFrac) (s : GoString),
  enc.padChar' = W32 61 → enc.strict' = false → enc.decodeMap'.arr.length = 256 →
  {{ (e ↦{dqe} enc : IProp GF) }}
    (App (Val (e @!! go.GoType.PointerType _root_.Perennial.encoding.base64.Encoding.ty @!! go!"DecodeString")) (Val #s))
  {{ (b : GoSlice) (err : GoInterface), RET (PairV #b #err);
      ∃ bs : List w8, e ↦{dqe} enc ∗ b ↦* bs ∗
      ⌜base64.decOk enc →
        (err = GoInterface.nil ↔
          base64.b64Ok enc.encode'.arr (_root_.Perennial.encoding.base64.dropNL s))⌝ }}


/-- (#81 group S, 2026-12-03) `e.DecodeString(s)` for an encoding that decodes base64 with or without
padding (`decOkG`): a fresh slice and an error, the error `nil` exactly when `s` without its newlines
decodes (`b64Dec`), and then the slice holds the decoded bytes. -/
abbrev base64.Encoding.DecodeString.spec_dec : Prop :=
  ∀ (e : Loc) (enc : _root_.Perennial.encoding.base64.Encoding) (dqe : DFrac) (s : GoString),
  base64.decOkG enc →
  {{ (e ↦{dqe} enc : IProp GF) }}
    (App (Val (e @!! go.GoType.PointerType _root_.Perennial.encoding.base64.Encoding.ty @!! go!"DecodeString")) (Val #s))
  {{ (b : GoSlice) (err : GoInterface), RET (PairV #b #err);
      ∃ bs : List w8, e ↦{dqe} enc ∗ b ↦* bs ∗
      ⌜base64.corruptOrNil err ∧ (err = GoInterface.nil ↔
          (base64.b64Dec enc.encode'.arr (base64.padded enc)
            (_root_.Perennial.encoding.base64.dropNL s)).isSome) ∧
        ∀ out, base64.b64Dec enc.encode'.arr (base64.padded enc)
            (_root_.Perennial.encoding.base64.dropNL s) = some out → bs = out⌝ }}

end spec

end EtcdGrove
end Perennial
