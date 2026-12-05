/-
`mem.DefaultBufferPool()` (#81 K-a1, 2026-12-04): the default pool, which grpc's `encoding/proto` codec
gets its buffers from.
-/
module

public import Proof.google_golang_org.grpc.mem.BufDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `DefaultBufferPool()`: a `BufferPool` (`defaultBufferPool`, which `mem`'s `init` set and nothing a
proof can run writes again: `memInit`). -/
abbrev grpc.mem.DefaultBufferPool.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.mem }}
    (App (Val (@! google_golang_org.grpc.mem.DefaultBufferPool)) (Val #()))
  {{ (p : GoInterfaceOk), RET #(GoInterface.ok p); grpc.mem.isBufferPool p }}

end spec

end EtcdGrove
end Perennial
