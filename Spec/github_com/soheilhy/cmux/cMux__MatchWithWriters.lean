/-
`(*cMux).MatchWithWriters(matchers...)` (`cmux.go`), for matchers that write nothing: `Match`'s.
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
abbrev cmux.cMux.MatchWithWriters.spec : Prop :=
  ∀ (m : Loc) (l : GoInterface) (la : GoString) (P Q : GoString → Proto GF) (V M : List w8 → Prop) (sl : GoSlice)
    (fs : List cmux.MatchWriter),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux ∗ cmux.muxOpen m l la P Q ∗ sl ↦* fs ∗
      ([∗list] f ∈ fs, cmux.matchWriterOk f V M) ∗ cmux.sentOk la P V }}
    (App (Val (m @!! go.GoType.PointerType cmux.cMux.ty @!! go!"MatchWithWriters")) (Val #sl))
  {{ (l' : GoInterface), RET #l';
      cmux.muxOpen m l la P Q ∗ lisServe l' (cmux.muxAccepted la P Q M) ∗ lisClosable l' }}

end spec

end EtcdGrove
end Perennial
