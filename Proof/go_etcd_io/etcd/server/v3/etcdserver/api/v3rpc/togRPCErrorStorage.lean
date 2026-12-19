/- The maintenance error path tests the concrete context sentinels before
   lookup. The fallback uses the same Error method as the storage logger. -/
module
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.togRPCErrorStorage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.StorageErrTree
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
public import Spec.errors.Is
public import Spec.errors.IsDeadlineExceeded
public import Spec.google_golang_org.grpc.status.Error

@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1800000
noncomputable section
namespace Perennial
namespace EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem v3rpc.togRPCError.wp_proofStorage
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hDE : errors.IsDeadlineExceeded.spec (GF := GF) (hG := hG))
    (hErr : status.Error.spec (GF := GF) (hG := hG)) :
    v3rpc.togRPCError.specStorage (GF := GF) (hG := hG) := by
  intro err
  wp_start as #H
  iunfold storageErr at H
  icases H with ⟨#Hfmt, #Hcause⟩
  ihave %hex : ⌜∃ ei, err = GoInterface.ok ei⌝ $$ []
  · cases err with
    | nil => iunfold fmtErrorOk at Hfmt; iexfalso; iexact Hfmt
    | ok i => ipureintro; exact ⟨i, rfl⟩
  obtain ⟨ei, herr⟩ := hex
  have hnn : err ≠ GoInterface.nil := by rw [herr]; nofun
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pst : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.status $$ []
  · iPkgInit
  ihave #Psys : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hinit : (go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.v3rpcInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨#Hmap, -⟩
  iunfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrMap at Hmap
  icases Hmap with ⟨%mp, %Mg, %kf, %kc, %ka, #Hmp, #HM, -, -, #HMS, -, #HMv, -⟩
  ihave #Hctx : (_root_.Perennial.context.isInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pctx
  icases Hctx with ⟨-, -, -, -, -, ⟨%x, #Hc, #Hcs⟩, #Hde, -⟩
  ihave ⟨%xp, %xe, %xn, %xu, #Hv⟩ := errnoIsVars_of_init $$ Psys
  ihave %ht := v3rpc.storageTarget_cancel x xp xe xn xu $$ Hv Hcs
  ihave Ht := v3rpc.storageCause_test err (esErr x) xp xe xn xu ht x (Or.inl rfl) $$ [Hcause Hv Hcs]
  · iframe #
  iunfold v3rpc.storageTest at Ht
  icases Ht with ⟨%S, #Htree, %hs⟩
  have hsafe := v3rpc.storageTyped.key ei (hs.2.1 _ (herr ▸ hs.1))
  let ec : GoInterfaceOk := ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩
  have hp : _root_.Perennial.errors.IsPointerError ec := ⟨_, x, rfl, rfl⟩
  wp_auto
  wp_apply hIs S (fun _ => False) err (esErr x) (fun tii h => by cases h; exact hp)
    (v3rpc.storageTyped.treeTyped S hs.2.1 x) $$ [$Htree] as %b1 ⟨-, -, %Hw1⟩
  · iframe #; ipureintro; exact hs.1
  wp_if_destruct
  rotate_left
  · obtain ⟨ii, hi, hi'⟩ := Hw1 ec rfl hp hnn rfl
    have he := hs.2.2 (show S (esErr x) by rw [← hi'.resolve_right id]; exact hi)
    iapply HΦ
    isplitr
    · ipureintro; exact hnn
    ihave #Hctx : context.isCtxErr err $$ []
    · rw [he]
      iunfold context.isCtxErr
      ileft; iframe Hc; iexists x; iframe Hcs; ipureintro; rfl
    ihave #Ps : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
    · iPkgInit
    ihave #Ha := applyErrIs_of_isCtxErr $$ Ps %err Hctx
    iapply applyErrIs_srvErrOk_ctx err $$ Ha Hctx
  ihave Ht := v3rpc.storageCause_test err v3rpc.storageDE xp xe xn xu (v3rpc.storageTarget_de xp xe xn xu) x (Or.inr rfl)
    $$ [Hcause Hv Hcs]
  · iframe #
  iunfold v3rpc.storageTest at Ht
  icases Ht with ⟨%S', #Htree', %hs'⟩
  wp_apply hDE S' (fun _ => False) err v3rpc.storageDE $$ [$Htree'] as %b2 %Hw2
  · iframe #; ipureintro; exact ⟨hs'.1, fun i h => (hs'.2.1 i h).de i⟩
  wp_if_destruct
  rotate_left
  · exfalso
    obtain ⟨ii, hi, hi'⟩ := Hw2 rfl
    exact (hs'.2.1 ii hi).ne_de ii (hi'.resolve_right id)
  subst herr
  wp_apply v3rpc.wp_storageMap_lookup _ _ _ hsafe $$ HM
  cases hk : Mg !! GoInterface.ok ei with
  | some v =>
    simp only [Option.getD_some, Option.isSome_some, decide_true]
    wp_auto
    iapply HΦ
    ihave %HMne := go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.grpcErrMapOk_ne $$ HMv
    isplitr
    · ipureintro; exact HMne _ v hk
    iapply go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk
    iapply HMS; ipureintro; exact hk
  | none =>
    simp only [Option.getD_none, Option.isSome_none]
    wp_auto
    iunfold fmtErrorOk at Hfmt
    icases Hfmt with ⟨-, #Hmsg⟩
    iunfold fmt.stringMethodSpec at Hmsg
    wp_apply Hmsg as %msg
    wp_bind (App (App (Val #(functions google_golang_org.grpc.status.Error [])) (Val #(W32 2))) (Val #msg))
    iapply (hErr (W32 2) msg) $$ []
    · iframe #
      ipureintro
      simp only [google_golang_org.grpc.codes.OK]
      exact fun h => absurd (go.intoVal_inj h) (by decide)
    inext
    iintro %e ⟨%He, #Hse, -⟩
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact He
    iapply go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk _ $$ Hse

end EtcdGrove
end Perennial
end
