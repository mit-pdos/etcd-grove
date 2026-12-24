/-
`(*cMux).Serve()` (`cmux.go`): accepts connections of the root listener and gives each, in a goroutine of its own, to one
of the mux's listeners, until `Accept` fails for good; then its listeners are closed, once every such goroutine has
returned, and the connections nobody accepted are. It runs also while others close the root listener, or the mux.

On a machine of at most `2 ^ 31` threads (an instance binder inside the body, as `grpc.Server.Serve.spec`'s): its
`sync.WaitGroup` counts goroutines, one per connection being matched.
-/
module

public import Proof.github_com.soheilhy.cmux.Defs
public import Perennial.ProgramLogic.Bounds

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
abbrev cmux.cMux.Serve.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 31)] (m : Loc) (la : GoString) (P Q : GoString → Proto GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux ∗ cmux.muxServe m la P Q ∗ threadTok }}
    (App (Val (m @!! go.GoType.PointerType cmux.cMux.ty @!! go!"Serve")) (Val #()))
  {{ (err : GoInterface), RET #err; netErrOk err ∗ threadTok }}

end spec

end EtcdGrove
end Perennial
