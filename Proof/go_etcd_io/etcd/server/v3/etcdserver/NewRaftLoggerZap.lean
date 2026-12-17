/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/NewRaftLoggerZap.lean` over etcd's code (`zap_raft.go:39-42`:
`skipCallerLg := lg.WithOptions(zap.AddCallerSkip(1)); return &zapRaftLogger{lg: skipCallerLg, sugar:
skipCallerLg.Sugar()}`), over zap's `AddCallerSkip`, `WithOptions` and `Sugar` specs (pinS boot, 2026-12-16,
etcd-grove#94; until then the trust-boundary axiom `NewRaftLoggerZap.implOk` over an `opaque` body, and before
etcd-grove#94 N3 the axiom `NewRaftLoggerZap.wp_proof` over the table entry). The returned
`*zapRaftLogger`'s `Debugf`/`Infof`/`Warningf`/`Errorf` (`zap_raft.go:61-87`) forward to the sugared
logger's `Debugf`/`Infof`/`Warnf`/`Errorf`, each of which returns at once (zap's specs: the core is a
`nopCore`): `isLogger`, raft's logger contract.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewRaftLoggerZap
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

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem NewRaftLoggerZap.wp_proof
    (wp_AddCallerSkip : zap.AddCallerSkip.spec (GF := GF) (hG := hG))
    (wp_WithOptions : zap.Logger.WithOptions.spec (GF := GF) (hG := hG))
    (wp_Sugar : zap.Logger.Sugar.spec (GF := GF) (hG := hG))
    (wp_Debugf : zap.SugaredLogger.Debugf.spec (GF := GF) (hG := hG))
    (wp_Infof : zap.SugaredLogger.Infof.spec (GF := GF) (hG := hG))
    (wp_Warnf : zap.SugaredLogger.Warnf.spec (GF := GF) (hG := hG))
    (wp_Errorf : zap.SugaredLogger.Errorf.spec (GF := GF) (hG := hG)) :
    NewRaftLoggerZap.spec (GF := GF) (hG := hG) := by
  intro lg
  wp_start as #Hlg
  wp_auto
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
  ipersist sugarZ
  wp_auto
  iapply HΦ
  iexists _
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; rfl
  iapply isLogger_of_all
  unfold isLoggerAll
  iintro %meth %Hmeth %format %args !> %Ψ - HΨ
  simp only [logMethods, List.mem_cons, List.mem_nil_iff, or_false] at Hmeth
  rcases Hmeth with rfl | rfl | rfl | rfl
  · rw [method_unfold]
    wp_auto
    wp_apply (wp_Infof s format args) $$ []
    · iexact Hs
    iapply HΨ; itrivial
  · rw [method_unfold]
    wp_auto
    wp_apply (wp_Debugf s format args) $$ []
    · iexact Hs
    iapply HΨ; itrivial
  · rw [method_unfold]
    wp_auto
    wp_apply (wp_Warnf s format args) $$ []
    · iexact Hs
    iapply HΨ; itrivial
  · rw [method_unfold]
    wp_auto
    wp_apply (wp_Errorf s format args) $$ []
    · iexact Hs
    iapply HΨ; itrivial

end proof

end EtcdGrove
end Perennial
