/-
`matchersToMatchWriters(matchers)` (`cmux.go`): each matcher as a `MatchWriter` that ignores its writer.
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
abbrev cmux.matchersToMatchWriters.spec : Prop :=
  ∀ (sl : GoSlice) (fs : List cmux.Matcher) (V M : List w8 → Prop),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux ∗ sl ↦* fs ∗ [∗list] f ∈ fs, cmux.matcherOk f V M }}
    (App (Val (@! cmux.matchersToMatchWriters)) (Val #sl))
  {{ (sl' : GoSlice) (gs : List cmux.MatchWriter), RET #sl';
      sl' ↦* gs ∗ [∗list] g ∈ gs, cmux.matchWriterOk g V M }}

end spec

end EtcdGrove
end Perennial
