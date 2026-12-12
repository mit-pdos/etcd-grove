/- Lean-first (no Rocq counterpart).

`InitLocalTransport`'s spec, for a non-nil remote (the TCP transport `t`): a new
`LocalTransport` over it, its fields owned, its map `local` empty.
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace github_com.armon.go_chord

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

local notation "pkg" => pkg_id.github_com.armon.go_chord

/-- See the file header. -/
abbrev InitLocalTransport.spec : Prop :=
  ∀ (t : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg }}
    (App (Val (@! github_com.armon.go_chord.InitLocalTransport)) (Val #(tcpTransportVal t)))
  {{ (lt lm : Loc), RET #(interface.mkOk (go.GoType.PointerType LocalTransport.ty) #lt);
      lt.[LocalTransport, go!"host"] ↦ ([] : GoString) ∗
      lt.[LocalTransport, go!"remote"] ↦ tcpTransportVal t ∗
      lt.[LocalTransport, go!"lock"] ↦ (_root_.Perennial.zero_val _root_.Perennial.sync.RWMutex) ∗
      lt.[LocalTransport, go!"local"] ↦ lm ∗ lm ↦$ (∅ : GMap GoString Loc) }}

end spec

end github_com.armon.go_chord

end Perennial
