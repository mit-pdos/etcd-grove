/-
`zap.Logger.check` at every level, over the linked stack trace, buffer and pool functions (p2-su-zap, 2026-12-24): what is
left is its report that no caller was found (`zap.callerReport.law`), which `fmt`'s model cannot state yet
(notes/perennial-changes.md).
-/
module

public import Proof.go_uber_org.zap.Logger__checkAny
public import Proof.go_uber_org.zap.internal.pool.Pool__Get
public import Proof.go_uber_org.zap.internal.pool.Pool__Put
public import Proof.go_uber_org.zap.buffer.Pool__put
public import Proof.go_uber_org.zap.buffer.Buffer__AppendByte
public import Proof.go_uber_org.zap.buffer.Buffer__AppendString
public import Proof.go_uber_org.zap.buffer.Buffer__AppendInt
public import Proof.go_uber_org.zap.buffer.Buffer__String
public import Proof.go_uber_org.zap.buffer.Buffer__Free
public import Proof.go_uber_org.zap.internal.stacktrace.Capture
public import Proof.go_uber_org.zap.internal.stacktrace.Stack__Count
public import Proof.go_uber_org.zap.internal.stacktrace.Stack__Next
public import Proof.go_uber_org.zap.internal.stacktrace.Stack__Free
public import Proof.go_uber_org.zap.internal.stacktrace.Formatter__FormatFrame
public import Proof.go_uber_org.zap.internal.stacktrace.Formatter__FormatStack
public import Perennial.Proof.runtime.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.time.Link

@[expose] public section

set_option linter.unusedSectionVars false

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

/-- `check` at every level but `DPanicLevel`, given its missing-caller report. -/
theorem zap.Logger.wp_checkAny [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (report : zap.callerReport.law (GF := GF) (hG := hG)) : zap.Logger.check.specAny (GF := GF) (hG := hG) :=
  have aB := zap.buffer.Buffer.AppendByte.wp_proof (GF := GF) (hG := hG)
  have aS := zap.buffer.Buffer.AppendString.wp_proof (GF := GF) (hG := hG)
  have aI := zap.buffer.Buffer.AppendInt.wp_proof (GF := GF) (hG := hG) strconv.wp_AppendInt
  have nx := zap.stacktrace.Stack.Next.wp_proof (GF := GF) (hG := hG) runtime.Frames.wp_Next
  have ff := zap.stacktrace.Formatter.FormatFrame.wp_proof (GF := GF) (hG := hG) aB aS aI
  zap.Logger.check.wp_proofAny zap.internal.pool.Pool.Get.wp_proof
    (zap.stacktrace.Capture.wp_proof zap.internal.pool.Pool.Get.wp_proof runtime.wp_Callers runtime.wp_CallersFrames)
    zap.stacktrace.Stack.Count.wp_proof nx (zap.stacktrace.Stack.Free.wp_proof zap.internal.pool.Pool.Put.wp_proof)
    ff (zap.stacktrace.Formatter.FormatStack.wp_proof nx ff) zap.buffer.Buffer.String.wp_proof
    (zap.buffer.Buffer.Free.wp_proof (zap.buffer.Pool.put.wp_proof zap.internal.pool.Pool.Put.wp_proof))
    report time.Time.wp_UTC

end link

end EtcdGrove
end Perennial
