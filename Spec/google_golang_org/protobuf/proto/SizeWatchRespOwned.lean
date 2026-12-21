/-
`proto.Size` of an owned `*etcdserverpb.WatchResponse` (2026-12-21, for `v3rpc.sendFragments`): a theorem over the
protobuf model (`Proof/.../proto/SizeWatchRespOwned.lean`), not an axiom. As `proto.SizePbOwned.spec` at
`WatchResponse`'s owned predicate, without its size bound (the response's events are shared frozen pointers: no bound
on its size is known) and so with nothing said of the result, and with the struct value named
(`EtcdPb.watchRespOwnV`): only its size cache changes, so the caller can still hand the struct, its
`unknownFields` unchanged, to the watch reply model's producer law. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchResponseOwnV
public import GeneratedProof.google_golang_org.protobuf.proto

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`proto.Size(m)` of an owned `*WatchResponse`** (`watchRespOwnV`: the struct `v`, its frozen header and
events): some `int` (nothing is said of it), the message back with only its size cache changed. Against
protobuf-go v1.36.12 through the model: `Size` is the message's `PbModelSize(false)` (`proto.SizePbOwned`'s
docstring), which writes the level's cache only (`WatchResponse.PbModelSize.specOwnedV`). -/
abbrev proto.SizeWatchRespOwned.spec : Prop :=
  ∀ (l : Loc) (v : etcdserverpb.WatchResponse) (c : EtcdPb.WatchRespC) (ps : List Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ EtcdPb.watchRespOwnV l v c ps }}
    (App (Val (@! google_golang_org.protobuf.proto.Size))
      (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.WatchResponse.ty) #l)))
  {{ (n : w64), RET #n; ∃ sc' : w32, EtcdPb.watchRespOwnV l { v with sizeCache' := sc' } c ps }}

end spec

end EtcdGrove
end Perennial
