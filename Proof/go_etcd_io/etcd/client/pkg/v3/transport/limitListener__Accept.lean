/-
The proof of `(*limitListener).Accept`: the `*limitListenerConn` it returns promotes every method a server calls but
`Close`, and has none of the optional ones (`limitConn_connOk`).
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.limitListener__Accept
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.limitListener__acquire
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.limitListener__release
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.limitListenerConn__Close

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

/-- A `*limitListenerConn` has the contract of the connection it wraps. -/
theorem transport.limitConn_connOk
    (hClose : transport.limitListenerConn.Close.spec (GF := GF) (hG := hG))
    (lc : Loc) (ii : GoInterfaceOk) (cn : Nat) (P Q : Proto GF) (D S : Nat → IProp GF)
    (Rd : RdSt → List w8 → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗ transport.isLimitConn lc ii ∗ connMethodsOk ii cn P Q D S Rd ⊢
      connMethodsOk (GF := GF) ⟨go.GoType.PointerType transport.limitListenerConn.ty, #lc⟩ cn P Q D S Rd := by
  iintro ⟨#Hi, #Hlc, #H⟩
  ihave #Hl2 := Hlc
  iunfold transport.isLimitConn at Hl2
  icases Hl2 with ⟨%rel, #HConn, -⟩
  iapply connMethodsOk_fwd _ ii cn P Q D S Rd Rd
  iframe H
  isplit
  · isplit
    · method_fwd (go.GoType.PointerType transport.limitListenerConn.ty)
    isplit
    · method_fwd (go.GoType.PointerType transport.limitListenerConn.ty)
    isplit
    · method_fwd (go.GoType.PointerType transport.limitListenerConn.ty)
    isplit
    · method_fwd (go.GoType.PointerType transport.limitListenerConn.ty)
    · method_fwd (go.GoType.PointerType transport.limitListenerConn.ty)
  iunfold connMethodsOk at H
  icases H with ⟨-, #HR, #HL, #HW, #HC, -⟩
  iframe HL
  isplit
  · iapply connReadOk_fwd
    iframe HR
    method_fwd (go.GoType.PointerType transport.limitListenerConn.ty)
  isplit
  · iapply connWriteOk_fwd
    iframe HW
    method_fwd (go.GoType.PointerType transport.limitListenerConn.ty)
  isplit
  · iunfold errMethodOk
    iintro !> !> %Φ - HΦ
    iapply hClose lc ii _ $$ [] HΦ
    iframe Hi Hlc
    iexact HC
  iapply connOptOk_none
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · method_set (go.GoType.PointerType transport.limitListenerConn.ty) go!"CloseWrite"
    · method_set (go.GoType.PointerType transport.limitListenerConn.ty) go!"ReadFrom"
    · method_set (go.GoType.PointerType transport.limitListenerConn.ty) go!"WriteTo"
    · method_set (go.GoType.PointerType transport.limitListenerConn.ty) go!"SyscallConn"
    · method_set (go.GoType.PointerType transport.limitListenerConn.ty) go!"ConnectionState"
    · method_set (go.GoType.PointerType transport.limitListenerConn.ty) go!"HandshakeContext"
    · method_set (go.GoType.PointerType transport.limitListenerConn.ty) go!"ReadOnReady"
    · method_set (go.GoType.PointerType transport.limitListenerConn.ty) go!"PassServerTransport"
  · unfold transport.limitListenerConn.ty crypto.tls.Conn.ty
    intro h; cases h

theorem transport.limitListener.Accept.wp_proof
    (hAcq : transport.limitListener.acquire.spec (GF := GF) (hG := hG))
    (hRel : transport.limitListener.release.spec (GF := GF) (hG := hG))
    (hClose : transport.limitListenerConn.Close.spec (GF := GF) (hG := hG)) :
    transport.limitListener.Accept.spec (GF := GF) (hG := hG) := by
  intro ln ii A la P Q
  wp_start as ⟨#Hl, #HA, A⟩
  ihave #Hl2 := Hl
  iunfold transport.isLimitListener at Hl2
  icases Hl2 with ⟨%sem, #HL, #Hsem, -⟩
  wp_auto
  wp_apply hAcq ln ii $$ []
  · iframe Hl
  wp_bind (App (Val #(methods ii.ty go!"Accept" ii.v)) (Val #()))
  iunfold lisAcceptOk at HA
  iapply HA $$ A
  iintro !> %c %err ⟨A, H⟩
  icases H with (⟨%he, Hc⟩ | #He)
  · subst he
    wp_auto
    iunfold netAccepted at Hc
    icases Hc with ⟨%a, %cn, %ha, #Hat, Hc⟩
    iunfold netConnOk at Hc
    icases Hc with ⟨%ci, %D, %S, %Rd, %hci, #Hok, HD, HRd, Hs, Hfr⟩
    subst hci
    wp_alloc lc as Hlc
    iapply wp_fupd
    wp_auto
    iStructNamed Hlc
    ipersist Conn
    ipersist release
    imod _root_.Perennial.sync.init_Once _ iprop(True) iprop(True) ⊤ $$ [releaseOnce] with #Honce
    · iframe releaseOnce
    imodintro
    iapply HΦ
    iframe A
    ileft
    isplit
    · ipureintro; rfl
    unfold netAccepted
    iexists a, cn
    iframe Hat
    isplit
    · ipureintro; exact ha
    unfold netConnOk
    iexists ⟨go.GoType.PointerType transport.limitListenerConn.ty, #lc⟩, D, S, Rd
    iframe HD HRd Hs Hfr
    isplit
    · ipureintro; rfl
    iapply transport.limitConn_connOk hClose lc ci
    iframe Hok
    isplit
    · iPkgInit
    unfold transport.isLimitConn
    iexists _
    iframe Conn release Honce
    iintro !> %Ψ - HΨ
    iapply hRel ln ii $$ [] HΨ
    iframe Hl
    iPkgInit
  · ihave %hne := netErrOk_ne_nil _ $$ He
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl hne
      | ok ei => exact ⟨ei, rfl⟩
    wp_auto
    wp_apply hRel ln ii $$ []
    · iframe Hl
    iapply HΦ
    iframe A
    iright; iexact He

end proof

end EtcdGrove
end Perennial
