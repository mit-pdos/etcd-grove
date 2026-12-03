/-
`binarylog.NewLoggerFromConfigString`'s linked result (env80, 2026-12-02), for binarylog's
initializer (`etc/gen-init.py`): its proof over Perennial's `strings.Split`.
-/
module

public import Proof.google_golang_org.grpc.internal.binarylog.NewLoggerFromConfigString
public import Perennial.Proof.strings.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.google_golang_org.grpc.internal.binarylog.Assumptions]

theorem binarylog.NewLoggerFromConfigString.wp_linked :
    binarylog.NewLoggerFromConfigString.spec (GF := GF) (hG := hG) :=
  binarylog.NewLoggerFromConfigString.wp_proof _root_.Perennial.strings.wp_Split

end linked

end EtcdGrove
end Perennial
