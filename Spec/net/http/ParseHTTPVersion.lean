/-
`http.ParseHTTPVersion(vers)` (Go 1.27.3 `net/http/request.go`): the major and the minor version of `"HTTP/X.Y"`, `X` and
`Y` one digit each (RFC 9110, 2.5); `0, 0, false` of any other string (`"HTTP/2"` too).
-/
module

public import Proof.net.http.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.net.http.Assumptions]

/-- `vers` is `"HTTP/X.Y"`, for the digits of the numbers `x` and `y`. -/
def http.isVersion (vers : GoString) (x y : Nat) : Prop :=
  x ≤ 9 ∧ y ≤ 9 ∧ vers = go!"HTTP/" ++ [W8 (48 + x : Nat), W8 46, W8 (48 + y : Nat)]

/-- See the file header. -/
abbrev http.ParseHTTPVersion.spec : Prop :=
  ∀ (vers : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.http }}
    (App (Val (@! _root_.Perennial.net.http.ParseHTTPVersion)) (Val #vers))
  {{ (major minor : w64) (ok : Bool), RET (PairV (PairV #major #minor) #ok);
      ⌜(ok = true ∧ ∃ x y : Nat, http.isVersion vers x y ∧ major = W64 x ∧ minor = W64 y) ∨
       (ok = false ∧ major = W64 0 ∧ minor = W64 0 ∧ ¬ ∃ x y : Nat, http.isVersion vers x y)⌝ }}

end spec

end EtcdGrove
end Perennial
