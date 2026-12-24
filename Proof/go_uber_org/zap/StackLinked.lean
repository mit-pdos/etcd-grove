/-
`stacktrace.Take`, linked to its callees' proofs (p2-su-zapfatal, 2026-12-24): for the `Link`s of the callers of `zap.Stack`.
-/
module

public import Spec.go_uber_org.zap.internal.stacktrace.Take
public import Proof.go_uber_org.zap.CheckLinked
public import Proof.go_uber_org.zap.internal.stacktrace.Take

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_uber_org.zap.Assumptions]

theorem zap.stacktrace.wp_Take_linked : zap.stacktrace.Take.spec (GF := GF) (hG := hG) :=
  have aB := zap.buffer.Buffer.AppendByte.wp_proof (GF := GF) (hG := hG)
  have aS := zap.buffer.Buffer.AppendString.wp_proof (GF := GF) (hG := hG)
  have aI := zap.buffer.Buffer.AppendInt.wp_proof (GF := GF) (hG := hG) strconv.wp_AppendInt
  have nx := zap.stacktrace.Stack.Next.wp_proof (GF := GF) (hG := hG) runtime.Frames.wp_Next
  zap.stacktrace.Take.wp_proof
    (zap.stacktrace.Capture.wp_proof zap.internal.pool.Pool.Get.wp_proof runtime.wp_Callers runtime.wp_CallersFrames)
    (zap.stacktrace.Stack.Free.wp_proof zap.internal.pool.Pool.Put.wp_proof)
    (zap.stacktrace.Formatter.FormatStack.wp_proof nx (zap.stacktrace.Formatter.FormatFrame.wp_proof aB aS aI))
    zap.buffer.Buffer.String.wp_proof
    (zap.buffer.Buffer.Free.wp_proof (zap.buffer.Pool.put.wp_proof zap.internal.pool.Pool.Put.wp_proof))

end link

end EtcdGrove
end Perennial
