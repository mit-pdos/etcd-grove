/-
`parseRequestLine(line)` (cmux v0.1.5 `matchers.go`, "grabbed from net/http"): the method, the URI and the protocol of
an HTTP/1 request line: the parts of `line` before, between and after its first two spaces, the last one with any
further spaces. `ok` is false, and the parts are empty, if `line` has fewer than two spaces.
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

/-- See the file header; `32` is the space. -/
abbrev cmux.parseRequestLine.spec : Prop :=
  ∀ (line : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux }}
    (App (Val (@! cmux.parseRequestLine)) (Val #line))
  {{ (method uri proto : GoString) (ok : Bool), RET (PairV (PairV (PairV #method #uri) #proto) #ok);
      ⌜(ok = true ∧ line = method ++ [W8 32] ++ uri ++ [W8 32] ++ proto ∧ W8 32 ∉ method ∧ W8 32 ∉ uri) ∨
       (ok = false ∧ method = [] ∧ uri = [] ∧ proto = [] ∧ line.count (W8 32) < 2)⌝ }}

end spec

end EtcdGrove
end Perennial
