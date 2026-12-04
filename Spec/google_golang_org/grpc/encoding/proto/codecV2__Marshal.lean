/-
grpc's `(*encoding/proto.codecV2).Marshal(v)` (#81 K-a1, 2026-12-04): the default codec's encoder, of a
`*T` of a type with proved codec contracts (`PbCodecOk`, `PbOwnedOk`), held owned or frozen (`pbHeld`).
-/
module

public import GeneratedProof.google_golang_org.grpc.encoding.proto
public import Proof.google_golang_org.protobuf.proto.PbHeld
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

/-- **`(*codecV2).Marshal(m)` of a `*T` of a type with proved codec contracts, held at `c`** (owned or
frozen, `pbHeld`), which marshals, with its size below `2^47`: a one-buffer `BufferSlice` holding `c`'s
encoding (a `SliceBuffer` of a fresh slice when the size is at most 1 KiB, else a pooled buffer from the
default pool, `memRefMax` credits either way), whose length is the size, and `nil`; the message comes back
as it was held. Against grpc-go v1.84.0 `encoding/proto/proto.go:43-80`: `proto.Size`, then a
`UseCachedSize` marshal (`Marshal`, or `MarshalAppend` into the pool's buffer `(*buf)[:0]`, whose
capacity is at least the size, so the encoding is written in place and `*buf` holds it); neither errs
on such a message, so the `fmt.Errorf` and `pool.Put` branches are not taken. Why `2^47`: the pooled
path's `MarshalAppend` (`proto.MarshalAppendCachedPb(Owned).spec`'s bound). -/
abbrev grpc.encoding.proto.codecV2__Marshal.spec : Prop :=
  ∀ (I : PbTypeC GF), PbCodecOk I → ∀ (O : PbOwned I), PbOwnedOk I O →
  ∀ (cv : Loc) (h : PbHold) (l : Loc) (c : I.data.C),
  I.data.marshals (I.data.modelOf c) → I.data.size c < 2 ^ 47 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.encoding.proto ∗ pbHeld I O h l c }}
    (App (Val (cv @!! go.GoType.PointerType google_golang_org.grpc.encoding.proto.codecV2.ty
        @!! go!"Marshal"))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l : GoInterface)))
  {{ (s : GoSlice), RET (PairV #s #(GoInterface.nil));
      pbHeld I O h l c ∗ grpc.mem.memSlice s grpc.mem.memRefMax [pbEncC I c] ∗
      ⌜(pbEncC I c).length = I.data.size c⌝ }}

end spec

end EtcdGrove
end Perennial
