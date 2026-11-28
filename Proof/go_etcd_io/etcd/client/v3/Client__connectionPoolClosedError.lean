/-
Proof of `Spec/go_etcd_io/etcd/client/v3/Client__connectionPoolClosedError.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.Client__connectionPoolClosedError
public import Spec.google_golang_org.grpc.status.Error
public import Proof.go_etcd_io.etcd.client.v3.CtxErrLeaf

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.cache.v3 (statusErrOk errCellOk errCellOk_of_ty)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem Client.connectionPoolClosedError.wp_proof
    (wp_status_Error : status.Error.spec (GF := GF) (hG := hG)) :
    Client.connectionPoolClosedError.spec (GF := GF) (hG := hG) := by
  intro c
  wp_start as #Hce
  iunfold clientCtxErrs at Hce
  icases Hce with ⟨%cx, %cd, #Hcx, #Herr⟩
  wp_auto
  iunfold ctxErrClient at Herr
  wp_bind (App (Val #(methods cx.ty go!"Err" cx.v)) (Val #()))
  ihave Herr' := Herr $$ %Broadcast.Unknown
  iapply Herr'
  · itrivial
  inext
  iintro %err - %Hc #Hse #Hcl Hm
  icases Hm with (%Hnil | ⟨%e, %m, %Hem, #Hm⟩)
  · -- no context error: grpc's `Canceled` status error
    subst Hnil
    have hAs := Hc.1
    wp_auto
    wp_apply wp_status_Error as %e1 ⟨%He1, #He1s, #He1d, %He1ty, -⟩
    · ipureintro
      simp only [google_golang_org.grpc.codes.OK]
      exact fun h => absurd (go.intoVal_inj h) (by decide)
    obtain ⟨e1o, rfl⟩ : ∃ e1o, e1 = GoInterface.ok e1o := by
      cases e1 with
      | nil => exact absurd rfl He1
      | ok e => exact ⟨e, rfl⟩
    ihave #He1s' := He1s
    iunfold go_etcd_io.etcd.cache.v3.statusErrOk at He1s'
    ihave ⟨-, %Hl1, -, -⟩ := He1s' $$ %e1o %rfl
    iapply HΦ
    unfold poolClosedErr
    isplitl []
    · ipureintro; exact ⟨He1, clientErr_statusError e1o Hl1 (He1ty e1o rfl) hAs⟩
    isplitl []
    · iexact He1s
    isplitl []
    · iapply errCellOk_of_ty
      rw [He1ty e1o rfl]
      unfold google_golang_org.grpc.internal.status.Error.ty _root_.Perennial.errors.errorString.ty
      simp
    unfold notHandlerErr go_etcd_io.etcd.cache.v3.notDescIn
    isplitl []
    · ipureintro; exact He1
    iexists go!"etcdclient: client connection is closing"
    iframe He1d
    ipureintro; decide
  · -- the context's error
    obtain ⟨rfl, hm, hsh, -⟩ := Hem
    wp_auto
    iapply HΦ
    unfold poolClosedErr
    isplitl []
    · ipureintro; exact ⟨by simp, Hc⟩
    iframe Hse Hcl
    unfold notHandlerErr go_etcd_io.etcd.cache.v3.notDescIn
    isplitl []
    · ipureintro; simp
    iexists m
    isplitl []
    · iapply ctxErr_descIs e m Hc hsh $$ Hm
    ipureintro; exact ctxErrMsg_not_handler hm

end proof

end EtcdGrove
end Perennial
