/-
`appendHeaderFieldsFromMD(headerFields, md)` (the grpc model's `model_http_util.go`) of a nil `md`:
`headerFields` itself (the range over a nil map runs no iteration). The server stream's `header` and
`trailer` are nil while no `SetHeader`/`SetTrailer`/`SendHeader` with metadata reaches them (the design
of the server transport, `S32-DESIGN.md` §1.3, `srvHdrLk`), so this is the case `writeHeaderLocked`
and `WriteStatus` need; a non-nil `md` (its pairs, `encodeMetadataHeader`) has no spec yet.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcSrvConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]

/-- See the file header. -/
abbrev grpc.appendHeaderFieldsFromMD.spec : Prop :=
  ∀ (hf : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (App (Val (@! google_golang_org.grpc.appendHeaderFieldsFromMD)) (Val #hf))
      (Val #map.nil))
  {{ RET #hf; True }}

end spec

end EtcdGrove
end Perennial
