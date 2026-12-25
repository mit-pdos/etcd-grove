/-
`hasHTTP2Preface(r)` (`matchers.go`): whether the connection starts with the HTTP/2 preface. It stops at the first byte that
differs, at the end of the preface, or at an error of `r`: `true` exactly if what it read is the preface, so a connection
that sent the whole of it is matched, unless a read fails before.
-/
module

public import Proof.github_com.soheilhy.cmux.PrefaceDefs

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
abbrev cmux.hasHTTP2Preface.spec : Prop :=
  ∀ (r : GoInterfaceOk) (N : Nat → IProp GF) (S : RdSt → List w8 → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux ∗ connReadOk r N S ∗ □ N 0 ∗ S .live [] }}
    (App (Val (@! cmux.hasHTTP2Preface)) (Val #(GoInterface.ok r)))
  {{ (b : Bool), RET #b; ∃ e R, S e R ∗ ⌜b = true ↔ R = cmux.preface⌝ }}

end spec

end EtcdGrove
end Perennial
