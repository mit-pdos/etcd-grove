/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__rangeOpen.lean`. Lean-first (no Rocq
counterpart); readclose, 2026-12-09.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__rangeOpen
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__readBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__KV
public import Proof.errors.NewVar

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.storage.mvcc
open mvcc.api (MvccState MvccName)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `ErrStopped`'s value is not `nil` (the package's `errors.New` variable). -/
private theorem errStopped_ne_nil (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors -∗
      globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped ↦□ err -∗
      ⌜err ≠ GoInterface.nil⌝ := by
  iintro #Perr #Hs
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Perr
  icases Hei with ⟨-, #HNV, -⟩
  ihave #Hv := errorsNewVars_mem (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped)
    (m := go!"etcdserver: server stopped")
    (by simp [go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs]) $$ HNV
  iunfold errorsNewVar at Hv
  icases Hv with ⟨%x, #Hx, -⟩
  icombine Hx Hs gives %Heq
  ipureintro
  rw [← Heq]
  simp [interface.mkOk]

theorem EtcdServer.rangeOpen.wp_proof
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hKV : EtcdServer.KV.spec (GF := GF) (hG := hG))
    (hRange : txn.Range.spec (GF := GF) (hG := hG))
    (hRB : EtcdServer.readBackend.spec (GF := GF) (hG := hG)) :
    EtcdServer.rangeOpen.spec (GF := GF) (hG := hG) := by
  intro s lg kv ctx cd nd γ r o wt ot te Q
  wp_start as ⟨#Hlga, #Hlgn, Hlr, #Hkva, Hbr, #Hkv, Hmr, #Hr, #Hctx, #Hct, Hown, #Hnd, %Hvst, HAU⟩
  ihave #HlgnO := zapLoggerOk_orNil _ $$ Hlgn
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave #Ptxn : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn $$ []
  · iPkgInit
  wp_auto
  ipersist s
  ipersist ctx
  ipersist r
  ipersist withTotalCount
  wp_apply (hRB s _
      iprop(resp_ptr ↦ (null : Loc) ∗ err_ptr ↦ GoInterface.nil ∗ mvcc.api.mvccReaders γ 1 ∗
        srvLgReader s ∗ traceutil.ownTraceOpt ot te ∗ txn.readAU γ Q)
      iprop(∃ (respv : Loc) (errv : GoInterface), resp_ptr ↦ respv ∗ err_ptr ↦ errv ∗
        mvcc.api.mvccReaders γ 1 ∗ srvLgReader s ∗
        ∃ trace : Loc, ⌜trace ≠ null⌝ ∗ (∃ te' : Bool, traceutil.ownTrace trace te') ∗
          ⌜∀ t0, ot = some t0 → te = false → trace = t0⌝ ∗
          ∃ σ : MvccState, Q σ ∗ ⌜txn.Reach σ⌝ ∗
            txn.rangeResult respv errv σ.log (W64 (σ.rev : Int)) σ.crev o wt ∗
            txn.rangeHdr respv errv ∗ txn.rangeRtIf respv errv ∗
            ⌜nd = true → errv = GoInterface.nil ∨ sint.Z (W64 (σ.rev : Int)) < sint.Z o.base.rev ∨
              sint.Z (mvcc.rangeRev (W64 (σ.rev : Int)) o.base.rev) < σ.crev⌝))
      $$ [Hbr resp err Hmr Hlr Hown HAU] as %serr ⟨Hbr, Hres⟩
  · iframe Hbr
    isplitl [resp err Hmr Hlr Hown HAU]
    · iframe resp err Hmr Hlr Hown HAU
    iintro !> %Φ' ⟨resp, err, Hmr, Hlr, Hown, HAU⟩ HΦ'
    wp_auto
    wp_apply hLg s lg $$ [Hlr] as ⟨-, Hlr⟩
    · iframe #; iframe Hlr
    (try wp_auto)
    wp_apply hKV s kv $$ []
    · iframe #
    (try wp_auto)
    wp_apply (hRange ctx cd nd lg kv γ r o wt ot te Q) $$ [Hmr Hown HAU]
      as %respv %trv %errv ⟨Hmr, %Htrv, Hown, %Hteq, Hq⟩
    · iframe # Hmr Hown HAU
      ipureintro; exact Hvst
    (try wp_auto)
    iapply HΦ'
    iexists respv, errv
    iframe resp err Hmr Hlr
    iexists trv
    iframe Hown Hq
    ipureintro; exact ⟨Htrv, Hteq⟩
  icases Hres with (⟨%Hs, %respv, %errv, resp, err, Hmr, Hlr, Hpost⟩ |
    ⟨#Hstop, resp, err, Hmr, Hlr, Hown, HAU⟩)
  · subst Hs
    (try wp_auto)
    iapply HΦ
    iframe Hmr Hlr Hbr
    ileft
    iexact Hpost
  · ihave %Hne := errStopped_ne_nil serr $$ Perr Hstop
    rcases serr with ei | _
    · (try wp_auto)
      iapply HΦ
      iframe Hmr Hlr Hbr
      iright
      iframe Hstop Hown HAU
      ipureintro; rfl
    · exact absurd rfl Hne

end proof

end EtcdGrove
end Perennial
