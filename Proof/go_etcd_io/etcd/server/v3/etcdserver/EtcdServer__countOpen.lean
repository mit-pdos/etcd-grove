/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__countOpen.lean`. Lean-first (no Rocq
counterpart); readclose, 2026-12-09.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__countOpen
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

theorem EtcdServer.countOpen.wp_proof
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hKV : EtcdServer.KV.spec (GF := GF) (hG := hG))
    (hCount : txn.Count.spec (GF := GF) (hG := hG))
    (hRB : EtcdServer.readBackend.spec (GF := GF) (hG := hG)) :
    EtcdServer.countOpen.spec (GF := GF) (hG := hG) := by
  intro s lg kv ctx cd γ key rangeEnd k e rev ot te Q
  wp_start as ⟨#Hlga, #Hlgn, Hlr, #Hkva, Hbr, #Hkv, Hmr, #Hk, #He, #Hctx, #Hct, Hown, %Hkl, %Hre, HAU⟩
  ihave #HlgnO := zapLoggerOk_orNil _ $$ Hlgn
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave #Ptxn : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn $$ []
  · iPkgInit
  wp_auto
  ipersist s
  ipersist ctx
  ipersist key
  ipersist rangeEnd
  ipersist revision
  wp_apply (hRB s _
      iprop(n_ptr ↦ (zero_val w64) ∗ err_ptr ↦ GoInterface.nil ∗ mvcc.api.mvccReaders γ 1 ∗
        srvLgReader s ∗ traceutil.ownTraceOpt ot te ∗ txn.readAU γ Q)
      iprop(∃ (nv : w64) (errv : GoInterface), n_ptr ↦ nv ∗ err_ptr ↦ errv ∗
        mvcc.api.mvccReaders γ 1 ∗ srvLgReader s ∗ ∃ σ : MvccState, Q σ ∗ ⌜txn.Reach σ⌝ ∗
        ((⌜errv = GoInterface.nil ∧ sint.Z rev ≤ (σ.rev : Int) ∧
            nv = W64 ((rangeIn (mvcc.stateAt σ.log (sint.nat (mvcc.rangeRev (W64 (σ.rev : Int)) rev)))
              (txn.countOp k (txn.rangeEndOf rangeEnd e) rev)).length : Int)⌝) ∨
         (⌜(σ.rev : Int) < sint.Z rev ∧ nv = W64 0⌝ ∗ ∃ ef : GoInterfaceOk,
            globalAddr ErrFutureRev ↦□ GoInterface.ok ef ∗ ⌜errv = GoInterface.ok ef⌝) ∨
         (⌜sint.Z rev ≤ (σ.rev : Int) ∧
            sint.Z (mvcc.rangeRev (W64 (σ.rev : Int)) rev) < σ.crev ∧ nv = W64 0⌝ ∗
            ∃ ec : GoInterfaceOk,
            globalAddr ErrCompacted ↦□ GoInterface.ok ec ∗ ⌜errv = GoInterface.ok ec⌝))))
      $$ [Hbr n err Hmr Hlr Hown HAU] as %serr ⟨Hbr, Hres⟩
  · iframe Hbr
    isplitl [n err Hmr Hlr Hown HAU]
    · iframe n err Hmr Hlr Hown HAU
    iintro !> %Φ' ⟨n, err, Hmr, Hlr, Hown, HAU⟩ HΦ'
    wp_auto
    wp_apply hLg s lg $$ [Hlr] as ⟨-, Hlr⟩
    · iframe #; iframe Hlr
    (try wp_auto)
    wp_apply hKV s kv $$ []
    · iframe #
    (try wp_auto)
    wp_apply (hCount ctx cd lg kv γ key rangeEnd k e rev ot te Q) $$ [Hmr Hown HAU]
      as %nv %errv ⟨Hmr, Hq⟩
    · iframe # Hmr Hown HAU
      ipureintro; exact ⟨Hkl, Hre⟩
    (try wp_auto)
    iapply HΦ'
    iexists nv, errv
    iframe n err Hmr Hlr Hq
  icases Hres with (⟨%Hs, %nv, %errv, n, err, Hmr, Hlr, Hpost⟩ |
    ⟨#Hstop, n, err, Hmr, Hlr, Hown, HAU⟩)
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
