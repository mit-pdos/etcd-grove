/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/Config__SetupGlobalLoggers.lean`: `GetLogger` with the owner's reader slot, `zap.ReplaceGlobals`, and
`grpclog.SetLoggerV2` of `grpclog.NewLoggerV2`'s logger, whose dynamic type is `*loggerT`. (p2-su-main, p2-su-cfg, 2026-12-24) Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.Config__SetupGlobalLoggers
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__GetLogger
public import Spec.go_uber_org.zap.ReplaceGlobals
public import Spec.google_golang_org.grpc.grpclog.NewLoggerV2
public import Spec.google_golang_org.grpc.grpclog.SetLoggerV2
public import Proof.os.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

-- The proof only reads the configuration, at any fraction: without the store instances the load ones are found.
attribute [-instance] go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_loggerMu
  go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_logger
  go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_LogLevel

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- `NewLoggerV2`'s logger is one `SetLoggerV2` takes. -/
theorem grpclog.loggerT_ne_componentData (v w : val) :
    interface.mkOk (go.GoType.PointerType google_golang_org.grpc.grpclog.internal.loggerT.ty) v ≠
      interface.mkOk (go.GoType.PointerType google_golang_org.grpc.grpclog.componentData.ty) w := by
  intro h
  injection h with h
  injection h with h
  unfold google_golang_org.grpc.grpclog.internal.loggerT.ty google_golang_org.grpc.grpclog.componentData.ty at h
  injection h with h
  injection h with h
  exact absurd h (by decide)

/-- `io.Discard` is not a `*multiWriter`. -/
theorem io.discard_ne_multiWriter : _root_.Perennial.io.discard.ty ≠ go.GoType.PointerType _root_.Perennial.io.multiWriter.ty := by
  intro h
  unfold _root_.Perennial.io.discard.ty at h
  cases h

/-- Nor is an `*os.File`. -/
theorem io.file_ne_multiWriter :
    go.GoType.PointerType _root_.Perennial.os.File.ty ≠ go.GoType.PointerType _root_.Perennial.io.multiWriter.ty := by
  intro h
  unfold _root_.Perennial.os.File.ty _root_.Perennial.io.multiWriter.ty at h
  injection h with h
  injection h with h
  exact absurd h (by decide)

theorem embed.Config.SetupGlobalLoggers.wp_proof
    (wp_GetLogger : embed.Config.GetLogger.spec (GF := GF) (hG := hG))
    (wp_ReplaceGlobals : zap.ReplaceGlobals.spec (GF := GF) (hG := hG))
    (wp_NewLoggerV2 : grpclog.NewLoggerV2.spec (GF := GF) (hG := hG))
    (wp_SetLoggerV2 : grpclog.SetLoggerV2.spec (GF := GF) (hG := hG)) :
    embed.Config.SetupGlobalLoggers.spec (GF := GF) (hG := hG) := by
  intro p dq c g σ0 hlvl
  wp_start as ⟨Hc, Hmu, #Hlg, Hown⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #Hos : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hgl : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.grpclog $$ []
  · iPkgInit
  ihave %hnn := zapLoggerOk_ne_null $$ Hlg
  try wp_auto
  icases embed.ownLoggerMu_slot $$ Hmu with ⟨Hs, Hback⟩
  wp_apply wp_GetLogger p dq c (fun _ => iprop(emp)) $$ [Hc Hs] as ⟨Hc, Hs⟩
  · unfold embed.loggerSlot
    iframe Hc Hs
  ihave Hmu := Hback $$ [Hs]
  · unfold embed.loggerSlot; iexact Hs
  try wp_auto
  rw [decide_eq_false hnn]
  try wp_auto
  rw [decide_eq_false hlvl]
  have hE : isPkgInit (PROP := IProp GF) pkg_id.os ⊢ ∃ f : Loc, typedPointsto (globalAddr os.Stderr) f DFrac.discard := by
    with_unfolding_all exact (isPkgInit_access (PROP := IProp GF) pkg_id.os).trans sep_elim_left
  ihave #HD := _root_.Perennial.io.isInit_access $$ Hio
  iNamed HD
  ihave ⟨%f, #HE⟩ := hE $$ Hos
  try wp_auto
  ihave #HaD := io.writerArgOk_of_ty _root_.Perennial.io.discard.ty #(_root_.Perennial.io.discard.mk) io.discard_ne_multiWriter
  ihave #HaE := io.writerArgOk_of_ty (go.GoType.PointerType _root_.Perennial.os.File.ty) #f io.file_ne_multiWriter
  wp_apply wp_NewLoggerV2 $$ [] as %l -
  · iframe #
  try wp_auto
  wp_apply wp_SetLoggerV2 _ g σ0 (grpclog.loggerT_ne_componentData _) $$ [Hown] as Hown
  · iframe Hown
  try wp_auto
  wp_apply wp_ReplaceGlobals c.logger' $$ [] as %restore -
  · iframe #
  try wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
