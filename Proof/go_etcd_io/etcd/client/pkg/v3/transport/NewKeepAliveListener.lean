/-
The proof of `transport.NewKeepAliveListener`, the scheme not `"https"`: the `*keepaliveListener` promotes the wrapped
listener's `Close` and `Addr`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.NewKeepAliveListener
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.keepaliveListener__Accept
import all Proof.net.ListenerOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
variable [π : NetProtoGS]

theorem transport.NewKeepAliveListener.wp_proof
    (hAccept : transport.keepaliveListener.Accept.spec (GF := GF) (hG := hG)) :
    transport.NewKeepAliveListener.spec (GF := GF) (hG := hG) := by
  intro l scheme cfg la P Q hs
  wp_start as Hl
  iapply wp_fupd
  iunfold lisServe at Hl
  icases Hl with ⟨%ii, %A, %h, #Hsh, #Ha, A⟩
  subst h
  wp_auto
  rw [decide_eq_false hs]
  wp_auto
  ipersist «$r0»
  iStructNamed «$r0»
  imodintro
  iapply HΦ
  unfold lisServe
  iexists ⟨go.GoType.PointerType transport.keepaliveListener.ty, #«$r0_ptr»⟩, A
  iframe A
  isplit
  · ipureintro; rfl
  isplit
  · iapply lisSharedOk_fwd _ ii
    · method_set (go.GoType.PointerType transport.keepaliveListener.ty) go!"ServeConnFunc"
    · method_set (go.GoType.PointerType transport.keepaliveListener.ty) go!"SyscallConn"
    iframe Hsh
    isplit
    · method_fwd (go.GoType.PointerType transport.keepaliveListener.ty)
    isplit
    · method_fwd (go.GoType.PointerType transport.keepaliveListener.ty)
    iintro !> %Φ HΦ
    wp_auto
    iapply HΦ
  iunfold lisAcceptOk
  iintro !> !> %Φ A HΦ
  iapply hAccept _ ii A la P Q $$ [A] HΦ
  iframe
  iframe #

end proof

end EtcdGrove
end Perennial
