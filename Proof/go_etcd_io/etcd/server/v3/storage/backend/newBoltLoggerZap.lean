/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/newBoltLoggerZap.lean` over etcd's code
(`backend.go:1135-1138`: `lg := bcfg.Logger.Named("bbolt"); return
&zapBoltLogger{lg.WithOptions(zap.AddCallerSkip(1)).Sugar()}`), over zap's `Named`, `AddCallerSkip`,
`WithOptions` and `Sugar` specs (pinS boot, 2026-12-16, etcd-grove#94; until then the trust-boundary axiom
`backend.newBoltLoggerZap.wp_proof` over the names-only table entry). The `*zapBoltLogger`'s `Debugf`,
`Errorf`, `Infof` are the embedded `*zap.SugaredLogger`'s (promoted) and its `Warningf`
(`backend.go:1148-1150`) calls `Warnf`: each returns at once (zap's specs: the core is a `nopCore`),
touching neither the arguments nor the resources bbolt lends (`bbolt.boltLogger`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.newBoltLoggerZap
public import Spec.go_uber_org.zap.Logger__Named
public import Spec.go_uber_org.zap.AddCallerSkip
public import Spec.go_uber_org.zap.Logger__WithOptions
public import Spec.go_uber_org.zap.Logger__Sugar
public import Spec.go_uber_org.zap.SugaredLogger__Debugf
public import Spec.go_uber_org.zap.SugaredLogger__Infof
public import Spec.go_uber_org.zap.SugaredLogger__Warnf
public import Spec.go_uber_org.zap.SugaredLogger__Errorf

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

theorem backend.newBoltLoggerZap.wp_proof
    (wp_Named : zap.Logger.Named.spec (GF := GF) (hG := hG))
    (wp_AddCallerSkip : zap.AddCallerSkip.spec (GF := GF) (hG := hG))
    (wp_WithOptions : zap.Logger.WithOptions.spec (GF := GF) (hG := hG))
    (wp_Sugar : zap.Logger.Sugar.spec (GF := GF) (hG := hG))
    (wp_Debugf : zap.SugaredLogger.Debugf.spec (GF := GF) (hG := hG))
    (wp_Infof : zap.SugaredLogger.Infof.spec (GF := GF) (hG := hG))
    (wp_Warnf : zap.SugaredLogger.Warnf.spec (GF := GF) (hG := hG))
    (wp_Errorf : zap.SugaredLogger.Errorf.spec (GF := GF) (hG := hG)) :
    backend.newBoltLoggerZap.spec (GF := GF) (hG := hG) := by
  intro cfg
  wp_start as #Hlg
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_Named cfg.Logger' go!"bbolt") $$ [] as %lg #Hn
  · iframe #
    ipureintro; decide
  wp_apply (wp_AddCallerSkip (W64 1)) as %o #Ho
  wp_apply (wp_slice_literal [o])
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply (wp_WithOptions lg (slice.mk sl _ _) [o] (DFrac.own 1)) $$ [Hsl] as %l' ⟨#Hl', -⟩
  · iframe #
    iframe
  wp_apply (wp_Sugar l') $$ [] as %s #Hs
  · iexact Hl'
  wp_alloc zl as Hzl
  iStructNamedSuffix Hzl "Z"
  ipersist SugaredLoggerZ
  wp_auto
  iapply HΦ
  isplitr
  rotate_left
  · ipureintro; exact ⟨_, rfl⟩
  unfold backend.boltLogger
  split
  rotate_left
  · itrivial
  try simp only [interface.mkOk]
  iapply bbolt.boltLogger_intro
  iintro !> %m %hm
  unfold bbolt.boltLogCallOk
  iintro !> %fmtS %vs %args %xs %dq %R - %Ψ !> ⟨Hargs, -, HR⟩ HΨ
  simp only [bbolt.boltLogMethods, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · rw [method_unfold]
    wp_auto
    wp_apply (wp_Debugf s fmtS args) $$ []
    · iexact Hs
    iapply HΨ; iframe
  · rw [method_unfold]
    wp_auto
    wp_apply (wp_Errorf s fmtS args) $$ []
    · iexact Hs
    iapply HΨ; iframe
  · rw [method_unfold]
    wp_auto
    wp_apply (wp_Infof s fmtS args) $$ []
    · iexact Hs
    iapply HΨ; iframe
  · rw [method_unfold]
    wp_auto
    wp_apply (wp_Warnf s fmtS args) $$ []
    · iexact Hs
    iapply HΨ; iframe

end proof

end EtcdGrove
end Perennial
