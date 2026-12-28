/-
`(*cMux).Match(matchers...)` (`cmux.go`): a listener of the connections that one of the matchers takes and no earlier
listener's did. It can be served at once, before the mux is. The hypothesis on what clients send (`cmux.sentOk`) is
the matchers' (`V`); a matcher that needs none (`Any`) takes `cmux.sentOk_true`.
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
abbrev cmux.cMux.Match.spec : Prop :=
  ∀ (m : Loc) (l : GoInterface) (la : GoString) (P Q : GoString → Proto GF) (V M : List w8 → Prop) (sl : GoSlice)
    (fs : List cmux.Matcher),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux ∗ cmux.muxOpen m l la P Q ∗ sl ↦* fs ∗
      ([∗list] f ∈ fs, cmux.matcherOk f V M) ∗ cmux.sentOk la P V }}
    (App (Val (m @!! go.GoType.PointerType cmux.cMux.ty @!! go!"Match")) (Val #sl))
  {{ (l' : GoInterface), RET #l';
      cmux.muxOpen m l la P Q ∗ lisServe l' (cmux.muxAccepted la P Q M) ∗ lisClosable l' }}

end spec

end EtcdGrove
end Perennial
