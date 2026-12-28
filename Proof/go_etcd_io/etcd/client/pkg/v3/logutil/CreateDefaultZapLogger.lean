/-
Proof of `Spec/go_etcd_io/etcd/client/pkg/v3/logutil/CreateDefaultZapLogger.lean`: the default configuration at the level, built
(`zap.Config.Build`'s model). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.logutil.CreateDefaultZapLogger
public import Spec.go_uber_org.zap.Config__Build
public import Perennial.Spec.sync.atomic.Int32__Store

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.Assumptions]
theorem logutil.CreateDefaultZapLogger.wp_proof (wp_Build : zap.Config.Build.spec (GF := GF) (hG := hG))
    (wp_Store : _root_.Perennial.sync.atomic.Int32.Store.spec (GF := GF) (hG := hG)) :
    logutil.CreateDefaultZapLogger.spec (GF := GF) (hG := hG) := by
  intro level
  wp_start
  ihave #Hv := go_etcd_io.etcd.client.pkg.v3.logutil.logutilInit_of_isPkgInit $$ Hpkg
  iunfold go_etcd_io.etcd.client.pkg.v3.logutil.logutilInit at Hv
  icases Hv with ⟨⟨%c0, #Hc0⟩, -⟩
  wp_auto
  wp_apply (logutil_wp_NewAtomicLevelAt wp_Store level) $$ [] as %al -
  wp_apply wp_Build _ slice.nil as %l Hl
  iapply HΦ
  iexact Hl

theorem logutil.CreateDefaultZapLogger.wp_proofE (wp_Build : zap.Config.Build.specE (GF := GF) (hG := hG))
    (wp_Store : _root_.Perennial.sync.atomic.Int32.Store.spec (GF := GF) (hG := hG)) :
    logutil.CreateDefaultZapLogger.specE (GF := GF) (hG := hG) := by
  intro level
  wp_start
  ihave #Hv := go_etcd_io.etcd.client.pkg.v3.logutil.logutilInit_of_isPkgInit $$ Hpkg
  iunfold go_etcd_io.etcd.client.pkg.v3.logutil.logutilInit at Hv
  icases Hv with ⟨⟨%c0, #Hc0⟩, -⟩
  wp_auto
  wp_apply (logutil_wp_NewAtomicLevelAt wp_Store level) $$ [] as %al -
  wp_apply wp_Build _ slice.nil as %l Hl
  iapply HΦ
  iexact Hl

end proof

end EtcdGrove
end Perennial
