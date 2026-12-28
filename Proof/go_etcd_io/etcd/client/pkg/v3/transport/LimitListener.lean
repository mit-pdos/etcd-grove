/-
The proof of `transport.LimitListener`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.LimitListener
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.limitListener__Accept
import all Proof.net.ListenerOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
variable [π : NetProtoGS]

theorem transport.LimitListener.wp_proof
    (hAccept : transport.limitListener.Accept.spec (GF := GF) (hG := hG)) :
    transport.LimitListener.spec (GF := GF) (hG := hG) := by
  intro l n la P Q hn
  wp_start as Hl
  iunfold lisServe at Hl
  icases Hl with ⟨%ii, %A, %h, #Hsh, #Ha, A⟩
  subst h
  wp_auto
  wp_apply chan.wp_make2 (V := Unit) (t := go.GoType.StructType []) n $$ [] as %sem %γ ⟨#Hch, -, Hoc⟩
  · ipureintro; exact hn
  iapply fupd_wp
  imod start_bag (fun _ : Unit => iprop(True)) _ sem γ ?hs $$ Hch Hoc with #Hbag
  case hs =>
    rcases Classical.em (n = W64 0) with h | h
    · rw [if_pos h]; trivial
    · rw [if_neg h]; trivial
  imodintro
  wp_alloc ln as Hln
  ipersist Hln
  iStructNamed Hln
  wp_auto
  iapply HΦ
  unfold lisServe
  iexists ⟨go.GoType.PointerType transport.limitListener.ty, #ln⟩, A
  iframe A
  isplit
  · ipureintro; rfl
  isplit
  · iapply lisSharedOk_fwd _ ii
    · method_set (go.GoType.PointerType transport.limitListener.ty) go!"ServeConnFunc"
    · method_set (go.GoType.PointerType transport.limitListener.ty) go!"SyscallConn"
    iframe Hsh
    isplit
    · method_fwd (go.GoType.PointerType transport.limitListener.ty)
    isplit
    · method_fwd (go.GoType.PointerType transport.limitListener.ty)
    iintro !> %Φ HΦ
    wp_auto
    iapply HΦ
  iunfold lisAcceptOk
  iintro !> !> %Φ A HΦ
  iapply hAccept ln ii A la P Q $$ [A] HΦ
  iframe A Ha
  isplit
  · iPkgInit
  iunfold transport.isLimitListener
  iexists sem
  iframe #
  iunfold transport.limitSem
  iexists γ; iexact Hbag

end proof

end EtcdGrove
end Perennial
