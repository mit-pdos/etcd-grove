/-
The proof of `(*rwTimeoutListener).Accept`: the `timeoutConn` it returns promotes every method a server calls but `Read`
and `Write`, and has none of the optional ones (`timeoutConn_connOk`).
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.rwTimeoutListener__Accept
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn__Read
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn__Write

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

/-- A `timeoutConn` with no read timeout has the contract of the connection it wraps. -/
theorem transport.timeoutConn_connOk
    (hRead : transport.timeoutConn.Read.spec (GF := GF) (hG := hG))
    (hWrite : transport.timeoutConn.Write.spec (GF := GF) (hG := hG))
    (tc : transport.timeoutConn) (ii : GoInterfaceOk) (htc : tc.Conn' = GoInterface.ok ii) (hrt : sint.Z tc.readTimeout' ≤ 0)
    (cn : Nat) (P Q : Proto GF) (D S : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗ connMethodsOk ii cn P Q D S Rd ⊢
      connMethodsOk (GF := GF) ⟨transport.timeoutConn.ty, #tc⟩ cn P Q D S Rd := by
  obtain ⟨c0, wt, rt⟩ := tc
  simp only at htc hrt
  subst htc
  iintro ⟨#Hi, #H⟩
  ihave #HD2 : deadlineMethodOk ii go!"SetWriteDeadline" $$ []
  · iunfold connMethodsOk at H
    icases H with ⟨-, -, -, -, -, -, -, #H2, -⟩
    iexact H2
  iapply connMethodsOk_fwd _ ii cn P Q D S Rd Rd
  iframe H
  isplit
  · isplit
    · method_fwd transport.timeoutConn.ty
    isplit
    · method_fwd transport.timeoutConn.ty
    isplit
    · method_fwd transport.timeoutConn.ty
    isplit
    · method_fwd transport.timeoutConn.ty
    · method_fwd transport.timeoutConn.ty
  iunfold connMethodsOk at H
  icases H with ⟨-, #HR, #HL, #HW, #HC, -⟩
  iframe HL
  isplit
  · iunfold connReadOk
    iintro !> %k %e %R %p %xs !> %Φ ⟨%hpos, HS, HP, Hp⟩ HΦ
    iapply hRead ii wt rt S Rd k e R p xs hrt $$ [HS HP Hp] HΦ
    iframe Hi HS HP Hp
    isplit
    · iexact HR
    ipureintro; exact hpos
  isplit
  · iunfold connWriteOk
    iintro !> %W %p %dq %xs !> %Φ ⟨HS, Hp, #HQ⟩ HΦ
    iapply hWrite ii wt rt cn Q W p dq xs $$ [HS Hp] HΦ
    iframe Hi HD2 HS Hp HQ
    iexact HW
  isplit
  · iapply errMethodOk_fwd
    iframe HC
    method_fwd transport.timeoutConn.ty
  iapply connOptOk_none
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · method_set (transport.timeoutConn.ty) go!"CloseWrite"
    · method_set (transport.timeoutConn.ty) go!"ReadFrom"
    · method_set (transport.timeoutConn.ty) go!"WriteTo"
    · method_set (transport.timeoutConn.ty) go!"SyscallConn"
    · method_set (transport.timeoutConn.ty) go!"ConnectionState"
    · method_set (transport.timeoutConn.ty) go!"HandshakeContext"
    · method_set (transport.timeoutConn.ty) go!"ReadOnReady"
    · method_set (transport.timeoutConn.ty) go!"PassServerTransport"
  · unfold transport.timeoutConn.ty crypto.tls.Conn.ty
    intro h; cases h

theorem transport.rwTimeoutListener.Accept.wp_proof
    (hRead : transport.timeoutConn.Read.spec (GF := GF) (hG := hG))
    (hWrite : transport.timeoutConn.Write.spec (GF := GF) (hG := hG)) :
    transport.rwTimeoutListener.Accept.spec (GF := GF) (hG := hG) := by
  intro ln ii A la P Q wt rt hrt
  wp_start as ⟨#HL, #HWt, #HRt, #HA, A⟩
  wp_auto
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
    iexists ⟨transport.timeoutConn.ty, #(({ Conn' := GoInterface.ok ci, writeTimeout' := wt, readTimeout' := rt } :
      transport.timeoutConn))⟩, D, S, Rd
    iframe HD HRd Hs Hfr
    isplit
    · ipureintro; rfl
    iapply transport.timeoutConn_connOk hRead hWrite _ ci rfl hrt
    iframe Hok
    iPkgInit
  · ihave %hne := netErrOk_ne_nil _ $$ He
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl hne
      | ok ei => exact ⟨ei, rfl⟩
    wp_auto
    iapply HΦ
    iframe A
    iright; iexact He

end proof

end EtcdGrove
end Perennial
