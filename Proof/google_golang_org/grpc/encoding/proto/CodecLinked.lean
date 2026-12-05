/-
grpc's `encoding/proto` codec linked over its callees' proofs (#81 K-a1, 2026-12-04): `messageV2Of`,
`(*codecV2).Marshal` and `(*codecV2).Unmarshal` over protobuf's generic `proto` and `protoadapt` specs and
grpc's `mem` buffers (`mem.DefaultBufferPool` included). A linking module (`*Linked`). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.google_golang_org.grpc.encoding.proto.messageV2Of
public import Proof.google_golang_org.grpc.encoding.proto.codecV2__Marshal
public import Proof.google_golang_org.grpc.encoding.proto.codecV2__Unmarshal
public import Proof.google_golang_org.protobuf.protoadapt.MessageV2Of
public import Proof.google_golang_org.protobuf.proto.SizePbOwned
public import Proof.google_golang_org.protobuf.proto.SizePbFresh
public import Proof.google_golang_org.protobuf.proto.MarshalCachedPbOwned
public import Proof.google_golang_org.protobuf.proto.MarshalCachedPb
public import Proof.google_golang_org.protobuf.proto.MarshalAppendCachedPbOwned
public import Proof.google_golang_org.protobuf.proto.MarshalAppendCachedPb
public import Proof.google_golang_org.protobuf.proto.UnmarshalPbReuse
public import Proof.google_golang_org.grpc.mem.DefaultBufferPool
public import Proof.google_golang_org.grpc.mem.IsBelowBufferPoolingThreshold
public import Proof.google_golang_org.grpc.mem.NewBuffer
public import Proof.google_golang_org.grpc.mem.newBuffer
public import Proof.google_golang_org.grpc.mem.BufferSlice__MaterializeToBuffer
public import Proof.google_golang_org.grpc.mem.BufferSlice__Len
public import Proof.google_golang_org.grpc.mem.BufferSlice__CopyTo
public import Proof.google_golang_org.grpc.mem.Buffer__Len
public import Proof.google_golang_org.grpc.mem.Buffer__Ref
public import Proof.google_golang_org.grpc.mem.Buffer__ReadOnlyData
public import Proof.google_golang_org.grpc.mem.Buffer__Free
public import Proof.google_golang_org.grpc.mem.SliceBuffer__Len
public import Proof.google_golang_org.grpc.mem.SliceBuffer__Ref
public import Proof.google_golang_org.grpc.mem.SliceBuffer__ReadOnlyData
public import Proof.google_golang_org.grpc.mem.SliceBuffer__Free
public import Proof.google_golang_org.grpc.mem.emptyBuffer__Len
public import Proof.google_golang_org.grpc.mem.emptyBuffer__Ref
public import Proof.google_golang_org.grpc.mem.emptyBuffer__ReadOnlyData
public import Proof.google_golang_org.grpc.mem.emptyBuffer__Free
public import Proof.google_golang_org.grpc.mem.buffer__Len
public import Proof.google_golang_org.grpc.mem.buffer__Ref
public import Proof.google_golang_org.grpc.mem.buffer__ReadOnlyData
public import Proof.google_golang_org.grpc.mem.buffer__Free

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.encoding.proto.Assumptions]

/-- `Buffer.ReadOnlyData` linked (its three dynamic types). -/
theorem grpc.mem.Buffer.wp_ReadOnlyData : grpc.mem.Buffer__ReadOnlyData.spec (GF := GF) (hG := hG) :=
  grpc.mem.Buffer__ReadOnlyData.wp_proof grpc.mem.SliceBuffer__ReadOnlyData.wp_proof
    grpc.mem.emptyBuffer__ReadOnlyData.wp_proof grpc.mem.buffer__ReadOnlyData.wp_proof

/-- `Buffer.Free` linked (its three dynamic types). -/
theorem grpc.mem.Buffer.wp_Free : grpc.mem.Buffer__Free.spec (GF := GF) (hG := hG) :=
  grpc.mem.Buffer__Free.wp_proof grpc.mem.SliceBuffer__Free.wp_proof
    grpc.mem.emptyBuffer__Free.wp_proof grpc.mem.buffer__Free.wp_proof

/-- `mem.NewBuffer` linked. -/
theorem grpc.mem.wp_NewBuffer : grpc.mem.NewBuffer.spec (GF := GF) (hG := hG) :=
  grpc.mem.NewBuffer.wp_proof grpc.mem.IsBelowBufferPoolingThreshold.wp_proof grpc.mem.newBuffer.wp_proof

/-- `BufferSlice.MaterializeToBuffer` linked. -/
theorem grpc.mem.BufferSlice.wp_MaterializeToBuffer :
    grpc.mem.BufferSlice__MaterializeToBuffer.spec (GF := GF) (hG := hG) :=
  grpc.mem.BufferSlice__MaterializeToBuffer.wp_proof
    (grpc.mem.BufferSlice__Len.wp_proof
      (grpc.mem.Buffer__Len.wp_proof grpc.mem.SliceBuffer__Len.wp_proof grpc.mem.emptyBuffer__Len.wp_proof
        (grpc.mem.buffer__Len.wp_proof grpc.mem.buffer__ReadOnlyData.wp_proof)))
    (grpc.mem.BufferSlice__CopyTo.wp_proof grpc.mem.Buffer.wp_ReadOnlyData)
    (grpc.mem.Buffer__Ref.wp_proof grpc.mem.SliceBuffer__Ref.wp_proof grpc.mem.emptyBuffer__Ref.wp_proof
      grpc.mem.buffer__Ref.wp_proof)
    grpc.mem.wp_NewBuffer

/-- `messageV2Of` linked. -/
theorem grpc.encoding.proto.wp_messageV2Of :
    grpc.encoding.proto.messageV2Of.spec (GF := GF) (hG := hG) :=
  grpc.encoding.proto.messageV2Of.wp_proof protoadapt.MessageV2Of.wp_proof

/-- `(*codecV2).Marshal` linked. -/
theorem grpc.encoding.proto.codecV2.wp_Marshal :
    grpc.encoding.proto.codecV2__Marshal.spec (GF := GF) (hG := hG) :=
  grpc.encoding.proto.codecV2__Marshal.wp_proof grpc.encoding.proto.wp_messageV2Of
    proto.SizePbOwned.wp_proof proto.SizePbFresh.wp_proof grpc.mem.IsBelowBufferPoolingThreshold.wp_proof
    proto.MarshalCachedPbOwned.wp_proof proto.MarshalCachedPb.wp_proof grpc.mem.DefaultBufferPool.wp_proof
    proto.MarshalAppendCachedPbOwned.wp_proof proto.MarshalAppendCachedPb.wp_proof grpc.mem.wp_NewBuffer

/-- `(*codecV2).Unmarshal` linked. -/
theorem grpc.encoding.proto.codecV2.wp_Unmarshal :
    grpc.encoding.proto.codecV2__Unmarshal.spec (GF := GF) (hG := hG) :=
  grpc.encoding.proto.codecV2__Unmarshal.wp_proof grpc.encoding.proto.wp_messageV2Of
    grpc.mem.DefaultBufferPool.wp_proof grpc.mem.BufferSlice.wp_MaterializeToBuffer
    grpc.mem.Buffer.wp_ReadOnlyData proto.UnmarshalPbReuse.wp_proof grpc.mem.Buffer.wp_Free

end linked

end EtcdGrove
end Perennial
