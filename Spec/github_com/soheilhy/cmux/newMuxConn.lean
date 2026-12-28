/-
`newMuxConn(c)` (`cmux.go`): a `*MuxConn` over the connection `c`, nothing read.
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
abbrev cmux.newMuxConn.spec : Prop :=
  ∀ (ii : GoInterfaceOk) (Rd : RdSt → List w8 → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux ∗ Rd .live [] }}
    (App (Val (@! cmux.newMuxConn)) (Val #(GoInterface.ok ii)))
  {{ (mc : Loc), RET #mc; cmux.isMuxConn mc ii ∗ cmux.sniffReady (mc.[cmux.MuxConn, go!"buf"]) Rd }}

end spec

end EtcdGrove
end Perennial
