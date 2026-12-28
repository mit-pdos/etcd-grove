/-
**The Lease service's quota wrapper's methods as service methods** (the client lease's stage (c);
`InvLease.lean`): `quotaLeaseServer`'s `LeaseGrant` (from its spec,
`quotaLease_grantHandlerOk_of`) and `LeaseRevoke` (the embedded service's, promoted: a method-set
wrapper, `quotaLease_revokeHandlerOk`) meet a spec the embedded service's meet
(`grpcHandlerOk`); as `QuotaLemmas.lean`'s of the KV service. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaLeaseServer__LeaseGrant
public import Proof.google_golang_org.grpc.InvGrpcStream

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`quotaLeaseServer.LeaseGrant` meets the embedded service's metadata-indexed spec**
(auth-lease S3c, Draft §7.5; as `quotaKV_putHandlerOkMd_of`), with the quota check's reader slots
(`quotaRd`, from its spec); the inner `LeaseGrant` is handed the check's `lgMu` reader with `S`. -/
theorem v3rpc.quotaLease_grantHandlerOkMd_of
    (wp_Grant : v3rpc.quotaLeaseServer.LeaseGrant.spec (GF := GF) (hG := hG))
    {Req Rep : ProtoMsg GF} (Spec : GrpcSpecMd Req Rep) (hNS : v3rpc.noSpaceOk Spec) (q s : Loc) (ls : GoInterfaceOk)
    (S : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.quotaLeaseServerAt q ls s ∗ v3rpc.quotaRaiseOk s S ∗
        grpcHandlerOwnOkMd #(methods ls.ty go!"LeaseGrant" ls.v) iprop(S ∗ srvLgReader s) Spec ⊢
      grpcHandlerOwnOkMd (q @!! go.GoType.PointerType v3rpc.quotaLeaseServer.ty @!! go!"LeaseGrant")
        iprop(S ∗ v3rpc.quotaRd s) Spec := by
  iintro ⟨#Hp1, #Hp2, #Hq, #Hraise, #Hh⟩
  unfold grpcHandlerOwnOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨⟨HS, Hqr⟩, #Hctx, #Hrc, #Hr, Hown, HSpec⟩ HΨ
  iapply (wp_Grant Req Rep Spec hNS q s ls S m Φ Ψe ci cd r) $$ [HS Hqr Hown HSpec]
  · iframe; iframe #
    unfold grpcHandlerOwnOkMd
    iexact Hh
  inext
  iintro %resp %err ⟨HS, Hqr, Hres⟩
  iapply HΨ
  iframe

/-- **`quotaLeaseServer.LeaseGrant` meets the embedded service's spec**, with the quota check's
reader slots (`quotaRd`, from its spec); the inner `LeaseGrant` is handed the check's `lgMu` reader
with `S` (per-type stage B3). (Auth-lease S3c: the metadata form's instance at `GrpcSpec.md`.) -/
theorem v3rpc.quotaLease_grantHandlerOk_of
    (wp_Grant : v3rpc.quotaLeaseServer.LeaseGrant.spec (GF := GF) (hG := hG))
    {Req Rep : ProtoMsg GF} (Spec : GrpcSpec Req Rep) (q s : Loc) (ls : GoInterfaceOk)
    (S : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.quotaLeaseServerAt q ls s ∗ v3rpc.quotaRaiseOk s S ∗
        grpcHandlerOwnOk #(methods ls.ty go!"LeaseGrant" ls.v) iprop(S ∗ srvLgReader s) Spec ⊢
      grpcHandlerOwnOk (q @!! go.GoType.PointerType v3rpc.quotaLeaseServer.ty @!! go!"LeaseGrant")
        iprop(S ∗ v3rpc.quotaRd s) Spec := by
  iintro ⟨#Hp1, #Hp2, #Hq, #Hraise, #Hh⟩
  iapply (grpcHandlerOwnOk_md _ _ Spec).2
  iapply (v3rpc.quotaLease_grantHandlerOkMd_of wp_Grant (GrpcSpec.md Spec) (v3rpc.noSpaceOk_md Spec) q s ls S)
  iframe #
  iapply (grpcHandlerOwnOk_md _ _ Spec).1
  iexact Hh

/-- **`quotaLeaseServer.LeaseRevoke`** (the embedded service's, promoted) meets the metadata-indexed
spec the embedded service's meets (auth-lease S3c, Draft §7.5). -/
theorem v3rpc.quotaLease_revokeHandlerOkMd {Req Rep : ProtoMsg GF} (Spec : GrpcSpecMd Req Rep)
    (q s : Loc) (ls : GoInterfaceOk) (S : IProp GF) :
    v3rpc.quotaLeaseServerAt (GF := GF) q ls s ∗
        grpcHandlerOkMd #(methods ls.ty go!"LeaseRevoke" ls.v) S Spec ⊢
      grpcHandlerOkMd (q @!! go.GoType.PointerType v3rpc.quotaLeaseServer.ty @!! go!"LeaseRevoke")
        S Spec := by
  iintro ⟨#Hq, #Hh⟩
  iunfold v3rpc.quotaLeaseServerAt at Hq
  icases Hq with ⟨%Hqn, #Hls, -⟩
  unfold grpcHandlerOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ Hpre HΨ
  rw [method_unfold (t := go.GoType.PointerType v3rpc.quotaLeaseServer.ty) (m := go!"LeaseRevoke")]
  wp_pures
  wp_auto
  iapply Hh $$ %m %Φ %Ψe %ci %cd %r Hpre
  inext
  iexact HΨ

/-- **`quotaLeaseServer.LeaseRevoke`** (the embedded service's, promoted) meets what the embedded
service's meets. -/
theorem v3rpc.quotaLease_revokeHandlerOk {Req Rep : ProtoMsg GF} (Spec : GrpcSpec Req Rep)
    (q s : Loc) (ls : GoInterfaceOk) (S : IProp GF) :
    v3rpc.quotaLeaseServerAt (GF := GF) q ls s ∗
        grpcHandlerOk #(methods ls.ty go!"LeaseRevoke" ls.v) S Spec ⊢
      grpcHandlerOk (q @!! go.GoType.PointerType v3rpc.quotaLeaseServer.ty @!! go!"LeaseRevoke")
        S Spec := by
  iintro ⟨#Hq, #Hh⟩
  iunfold v3rpc.quotaLeaseServerAt at Hq
  icases Hq with ⟨%Hqn, #Hls, -⟩
  unfold grpcHandlerOk
  iintro %m %Φ %ci %cd %r !> %Ψ Hpre HΨ
  rw [method_unfold (t := go.GoType.PointerType v3rpc.quotaLeaseServer.ty) (m := go!"LeaseRevoke")]
  wp_pures
  wp_auto
  iapply Hh $$ %m %Φ %ci %cd %r Hpre
  inext
  iexact HΨ

/-- **`quotaLeaseServer.LeaseTimeToLive`** (the embedded service's, promoted; the closed lease example) meets what the embedded
service's meets. -/
theorem v3rpc.quotaLease_ttlHandlerOk {Req Rep : ProtoMsg GF} (Spec : GrpcSpec Req Rep)
    (q s : Loc) (ls : GoInterfaceOk) (S : IProp GF) :
    v3rpc.quotaLeaseServerAt (GF := GF) q ls s ∗
        grpcHandlerOk #(methods ls.ty go!"LeaseTimeToLive" ls.v) S Spec ⊢
      grpcHandlerOk (q @!! go.GoType.PointerType v3rpc.quotaLeaseServer.ty @!! go!"LeaseTimeToLive")
        S Spec := by
  iintro ⟨#Hq, #Hh⟩
  iunfold v3rpc.quotaLeaseServerAt at Hq
  icases Hq with ⟨%Hqn, #Hls, -⟩
  unfold grpcHandlerOk
  iintro %m %Φ %ci %cd %r !> %Ψ Hpre HΨ
  rw [method_unfold (t := go.GoType.PointerType v3rpc.quotaLeaseServer.ty) (m := go!"LeaseTimeToLive")]
  wp_pures
  wp_auto
  iapply Hh $$ %m %Φ %ci %cd %r Hpre
  inext
  iexact HΨ

/-- **`quotaLeaseServer.LeaseLeases`** (the embedded service's, promoted; the closed lease example) meets what the embedded
service's meets. -/
theorem v3rpc.quotaLease_leasesHandlerOk {Req Rep : ProtoMsg GF} (Spec : GrpcSpec Req Rep)
    (q s : Loc) (ls : GoInterfaceOk) (S : IProp GF) :
    v3rpc.quotaLeaseServerAt (GF := GF) q ls s ∗
        grpcHandlerOk #(methods ls.ty go!"LeaseLeases" ls.v) S Spec ⊢
      grpcHandlerOk (q @!! go.GoType.PointerType v3rpc.quotaLeaseServer.ty @!! go!"LeaseLeases")
        S Spec := by
  iintro ⟨#Hq, #Hh⟩
  iunfold v3rpc.quotaLeaseServerAt at Hq
  icases Hq with ⟨%Hqn, #Hls, -⟩
  unfold grpcHandlerOk
  iintro %m %Φ %ci %cd %r !> %Ψ Hpre HΨ
  rw [method_unfold (t := go.GoType.PointerType v3rpc.quotaLeaseServer.ty) (m := go!"LeaseLeases")]
  wp_pures
  wp_auto
  iapply Hh $$ %m %Φ %ci %cd %r Hpre
  inext
  iexact HΨ

/-- **`quotaLeaseServer.LeaseTimeToLive`** (the embedded service's, promoted) meets the metadata-indexed
spec the embedded service's meets (auth-lease S4, Freeze §4: `etcd_lease_read_served`). -/
theorem v3rpc.quotaLease_ttlHandlerOkMd {Req Rep : ProtoMsg GF} (Spec : GrpcSpecMd Req Rep)
    (q s : Loc) (ls : GoInterfaceOk) (S : IProp GF) :
    v3rpc.quotaLeaseServerAt (GF := GF) q ls s ∗
        grpcHandlerOkMd #(methods ls.ty go!"LeaseTimeToLive" ls.v) S Spec ⊢
      grpcHandlerOkMd (q @!! go.GoType.PointerType v3rpc.quotaLeaseServer.ty @!! go!"LeaseTimeToLive")
        S Spec := by
  iintro ⟨#Hq, #Hh⟩
  iunfold v3rpc.quotaLeaseServerAt at Hq
  icases Hq with ⟨%Hqn, #Hls, -⟩
  unfold grpcHandlerOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ Hpre HΨ
  rw [method_unfold (t := go.GoType.PointerType v3rpc.quotaLeaseServer.ty) (m := go!"LeaseTimeToLive")]
  wp_pures
  wp_auto
  iapply Hh $$ %m %Φ %Ψe %ci %cd %r Hpre
  inext
  iexact HΨ

/-- **`quotaLeaseServer.LeaseLeases`** (the embedded service's, promoted) meets the metadata-indexed
spec the embedded service's meets (auth-lease S4, Freeze §4: `etcd_lease_read_served`). -/
theorem v3rpc.quotaLease_leasesHandlerOkMd {Req Rep : ProtoMsg GF} (Spec : GrpcSpecMd Req Rep)
    (q s : Loc) (ls : GoInterfaceOk) (S : IProp GF) :
    v3rpc.quotaLeaseServerAt (GF := GF) q ls s ∗
        grpcHandlerOkMd #(methods ls.ty go!"LeaseLeases" ls.v) S Spec ⊢
      grpcHandlerOkMd (q @!! go.GoType.PointerType v3rpc.quotaLeaseServer.ty @!! go!"LeaseLeases")
        S Spec := by
  iintro ⟨#Hq, #Hh⟩
  iunfold v3rpc.quotaLeaseServerAt at Hq
  icases Hq with ⟨%Hqn, #Hls, -⟩
  unfold grpcHandlerOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ Hpre HΨ
  rw [method_unfold (t := go.GoType.PointerType v3rpc.quotaLeaseServer.ty) (m := go!"LeaseLeases")]
  wp_pures
  wp_auto
  iapply Hh $$ %m %Φ %Ψe %ci %cd %r Hpre
  inext
  iexact HΨ

/-- **`quotaLeaseServer.LeaseKeepAlive`** (the embedded service's, promoted; #90 E2's keep-alive
served chain, 2026-12-13) meets the stream-handler contract the embedded service's meets
(`grpcStreamHandlerOk`; as `quotaLease_ttlHandlerOk` for the unary methods). -/
theorem v3rpc.quotaLease_kaHandlerOk {Req Rep : StreamMsg GF} (q s : Loc) (ls : GoInterfaceOk)
    (S : IProp GF) (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep) :
    v3rpc.quotaLeaseServerAt (GF := GF) q ls s ∗
        grpcStreamHandlerOk (Req := Req) (Rep := Rep) #(methods ls.ty go!"LeaseKeepAlive" ls.v) S Up
          Spec ⊢
      grpcStreamHandlerOk (Req := Req) (Rep := Rep)
        (q @!! go.GoType.PointerType v3rpc.quotaLeaseServer.ty @!! go!"LeaseKeepAlive") S Up Spec := by
  iintro ⟨#Hq, #Hh⟩
  iunfold v3rpc.quotaLeaseServerAt at Hq
  icases Hq with ⟨%Hqn, #Hls, -⟩
  unfold grpcStreamHandlerOk
  iintro !> %γ %Dn %ci %cd %st %Φ HSpec HS Hst HRt HSt HAux HΦ
  rw [method_unfold (t := go.GoType.PointerType v3rpc.quotaLeaseServer.ty) (m := go!"LeaseKeepAlive")]
  wp_pures
  wp_auto
  iapply Hh $$ %γ %Dn %ci %cd %st %Φ HSpec HS Hst HRt HSt HAux
  inext
  iexact HΦ

end lemmas

end EtcdGrove
end Perennial
