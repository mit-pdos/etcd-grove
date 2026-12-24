/-
`(*MuxConn).doneSniffing()` (`cmux.go`): the connection's reader is at the first byte, for the server.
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
abbrev cmux.MuxConn.doneSniffing.spec : Prop :=
  ∀ (mc : Loc) (Rd : Bool → List w8 → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux ∗ cmux.sniffReady (mc.[cmux.MuxConn, go!"buf"]) Rd }}
    (App (Val (mc @!! go.GoType.PointerType cmux.MuxConn.ty @!! go!"doneSniffing")) (Val #()))
  {{ RET #(); cmux.sniffRd (mc.[cmux.MuxConn, go!"buf"]) Rd false false [] }}

end spec

end EtcdGrove
end Perennial
