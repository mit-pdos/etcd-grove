/-
Proof of `Spec/go_etcd_io/etcd/client/v3/Client__Close.lean` over the body (`client/v3/client.go`; #102 item 12,
2026-12-22; until then from the trust-boundary axiom `Client.Close.implOk`). grpc's `Close` returns `nil` or, on a
connection closed before, `ErrClientConnClosing`, a `*status.Error` grpc's `status` accepts (`grpcInit`): what
`ContextError` needs of it. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.Client__Close
public import Spec.go_etcd_io.etcd.client.v3.ContextError
public import Spec.go_etcd_io.etcd.client.v3.watcher__Close
public import Spec.go_etcd_io.etcd.client.v3.lessor__Close
public import Spec.google_golang_org.grpc.ClientConn__Close
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- grpc's `ErrClientConnClosing` is a client error grpc's `status` accepts (from grpc's package fact). -/
theorem errClientConnClosing_ok (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      globalAddr google_golang_org.grpc.ErrClientConnClosing ↦□ err ⊢
      ⌜clientErr err⌝ ∗ statusErrOk err := by
  iintro ⟨#Hp, #He⟩
  ihave #Hi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcInit (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hp
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%e0, #Hcce, %Hty, #Hok⟩, -⟩
  icombine He Hcce gives %Heq
  subst Heq
  iframe Hok
  cases err with
  | nil => exact absurd rfl Hty.1
  | ok e =>
    iunfold statusErrOk at Hok
    icases Hok $$ %e %rfl with ⟨-, %Hleaf, -⟩
    ipureintro
    refine ⟨rpctypesEtcdError_asTarget, fun ii hii => ?_⟩
    cases hii
    have hT := (Hty.2.2 e rfl).1
    refine ⟨Hleaf, ?_, by simp [clientErrTys, hT]⟩
    unfold errors.AsTypeTyped
    have hu : underlying go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty =
        go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.underlying := go.is_underlying
    rw [hu]
    simp only [go.isInterfaceType]
    intro h
    rw [hT] at h
    unfold go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty at h
    cases h

theorem Client.Close.wp_proof
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG))
    (wp_watcherClose : watcher.Close.spec (GF := GF) (hG := hG))
    (wp_lessorClose : lessor.Close.spec (GF := GF) (hG := hG))
    (wp_connClose : grpc.ClientConn.Close.spec (GF := GF) (hG := hG)) :
    Client.Close.spec (GF := GF) (hG := hG) := by
  intro c
  wp_start as #Hc
  iunfold clientCloseAt at Hc
  icases Hc with ⟨%Hcnn, ⟨%cf, #Hcf, #Hcan⟩, ⟨%cx, %cd, #Hcx, #Hisc⟩, ⟨%w, %V, #Hwf, #Hw⟩,
    ⟨%l, #Hlf, #Hl⟩, ⟨%conn, %addrs, %ics, %dopts, %Ok, #Hconnf, #Hgc⟩⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Pgrpc : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  ihave #Hall := client.ctxErrClientAllW_of wp_ErrAny rpctypesEtcdError_asTarget $$ Pctx
  iunfold ctxErrClientAllW at Hall
  ihave #Hce := Hall $$ %cx %cd Hisc
  -- `context.Canceled`, which `watcher.Close` compares with
  ihave #HC : (∃ e : GoInterfaceOk, globalAddr _root_.Perennial.context.Canceled ↦□ GoInterface.ok e ∗
      ⌜_root_.Perennial.errors.IsPointerError e⌝ : IProp GF) $$ []
  · ihave #Hci : (_root_.Perennial.context.isInit : IProp GF) $$ []
    · iapply _root_.Perennial.context.isInit_access $$ Pctx
    iNamed Hci
    icases HCanceledCell with ⟨%xc, #Hxc, -⟩
    iexists _
    iframe Hxc
    ipureintro
    exact ⟨_, xc, rfl, rfl⟩
  iunfold cancelAny at Hcan
  icases Hcan with ⟨%γc, #Hcan⟩
  iunfold context.cancelSpec at Hcan
  wp_auto
  wp_bind (App (Val #cf) (Val #()))
  iapply Hcan
  · itrivial
  inext
  iintro -
  wp_auto
  wp_apply wp_watcherClose V w $$ [] as %e1 -
  · iframe #
  (try wp_auto)
  wp_apply wp_lessorClose l $$ []
  · iframe #
  (try wp_auto)
  wp_if_destruct
  · -- no connection: `c.ctx.Err()`
    iunfold ctxErrClient at Hce
    wp_bind (App (Val #(methods _ go!"Err" _)) _)
    iapply Hce $$ %.Unknown
    · itrivial
    inext
    iintro %e2 - - - -
    (try wp_auto)
    iapply HΦ; itrivial
  wp_apply wp_connClose conn addrs ics dopts Ok $$ [] as %e2 ⟨-, #He2⟩
  · iexact Hgc
  (try wp_auto)
  ihave ⟨%Hce2, #Hse2⟩ : iprop(⌜e2 ≠ GoInterface.nil → clientErr e2⌝ ∗ statusErrOk e2) $$ []
  · icases He2 with (%Hn | #He2)
    · subst Hn
      isplitl
      · ipureintro; intro h; exact absurd rfl h
      iapply statusErrOk_nil
    ihave ⟨%h1, #h2⟩ := errClientConnClosing_ok e2 $$ [$Pgrpc $He2]
    iframe h2
    ipureintro; intro _; exact h1
  ihave ⟨%m, #Hm⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse2
  wp_apply wp_ContextError cx cd e2 m $$ [] as %e3 -
  · iframe #
    ipureintro; exact Hce2
  (try wp_auto)
  iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
