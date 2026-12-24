module
public import Proof.go_etcd_io.etcd.client.v3.SnapshotClientLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InvMaintenanceStub

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic EtcdPb io.PipeExact
open go_etcd_io.etcd.api.v3 etcd_dist
open go_etcd_io.etcd.cache.v3 (statusErrOk)
open _root_.Perennial.io (PipeReader)

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions]

theorem retryMaintenanceClient.Snapshot.wp_proofStream (conn : Loc) (ci : GoInterfaceOk)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8) (E : GoInterface → IProp GF)
    (R : IProp GF) (finish : Completion GF)
    (hstub : ∀ (r l : Loc) (sl : GoSlice) (vs : List GoInterface),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
        maintenanceStubAt r conn ∗ levelTok 0 ∗ R ∗
        l ↦ (zeroValDef : etcdserverpb.SnapshotRequest) ∗
        sl ↦*□ vs ∗ streamCallOptsOk vs }}
        (App (App (App (Val (r @!! go.GoType.PointerType etcdserverpb.maintenanceClient.ty
          @!! go!"Snapshot")) (Val #(GoInterface.ok ci))) (Val #l)) (Val #sl))
      {{ (st err : GoInterface), RET (PairV #st #err); levelTok 0 ∗
          ((⌜err = GoInterface.nil⌝ ∗ opened st accept digest E finish) ∨
           (⌜err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ statusErrOk err)) }}) :
    ∀ (r l : Loc) (sl : GoSlice) (vs : List GoInterface),
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
        retryMaintenanceAt r conn ∗ levelTok 0 ∗ R ∗
        l ↦ (zeroValDef : etcdserverpb.SnapshotRequest) ∗
        sl ↦*□ vs ∗ ownSliceCap (V := GoInterface) sl (DFrac.own 1) ∗ streamCallOptsOk vs }}
        (App (App (App (Val (r @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.retryMaintenanceClient.ty
          @!! go!"Snapshot")) (Val #(GoInterface.ok ci))) (Val #l)) (Val #sl))
      {{ (st err : GoInterface), RET (PairV #st #err); levelTok 0 ∗
          ((⌜err = GoInterface.nil⌝ ∗ opened st accept digest E finish) ∨
           (⌜err ≠ GoInterface.nil ∧ clientErr err⌝ ∗ statusErrOk err)) }} := by
  intro rmc inp opts vs
  wp_start as ⟨#Hrmc, Hlt, HR, Hin, #Hopts, Hocap, #Hok⟩
  iunfold retryMaintenanceAt at Hrmc
  icases Hrmc with ⟨%mc, #Hmc, #Hcc⟩
  ihave #Hstub : maintenanceStubAt mc conn $$ []
  · iunfold maintenanceStubAt; iexact Hcc
  wp_auto
  wp_apply client.v3.wp_withRepeatablePolicy as %ro #Hro
  wp_apply wp_slice_literal (V := GoInterface)
    [interface.mkOk go_etcd_io.etcd.client.v3.retryOption.ty #ro]
  isplitr
  · ipureintro; rfl
  iintro %sl_ptr ⟨Hsl, -⟩
  wp_auto
  wp_apply wp_slice_append_persistent opts vs _ _ (DFrac.own 1) $$ [$Hopts $Hocap $Hsl]
    as %copts ⟨#Hco, -, -⟩
  ihave #Hro1 : callOptOk (GF := GF) (interface.mkOk go_etcd_io.etcd.client.v3.retryOption.ty #ro) $$ []
  · unfold callOptOk
    iright
    iexists ro
    iframe #
    ipureintro; rfl
  ihave #Hs1 := callOptsOk_singleton _ $$ Hro1
  ihave #Hs2 := streamCallOptsOk_of _ $$ Hs1
  ihave #Hok2 := streamCallOptsOk_app vs _ $$ [Hok Hs2]
  · iframe #
  wp_apply hstub mc inp copts _ $$ [Hlt HR Hin] as %st %err Hres
  · iframe #; iframe
  try wp_auto
  iapply HΦ
  iexact Hres

end Perennial.EtcdGrove.backend.SnapshotPipe
