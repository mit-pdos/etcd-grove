/-
The proof of `(*rwTimeoutListener).Accept`: the `*timeoutConn` it returns has `Read`, `Write`, `SetReadDeadline` and
`SetDeadline` of its own, promotes the other methods a server calls, and has none of the optional ones (`timeoutConn_connOk`).
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.rwTimeoutListener__Accept
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn__Read
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn__Write
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn__SetReadDeadline
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.timeoutConn__SetDeadline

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

/-- **A `*timeoutConn` has the contract of a connection.** -/
theorem transport.timeoutConn_connOk
    (hRead : transport.timeoutConn.Read.spec (GF := GF) (hG := hG))
    (hWrite : transport.timeoutConn.Write.spec (GF := GF) (hG := hG))
    (hSetR : transport.timeoutConn.SetReadDeadline.spec (GF := GF) (hG := hG))
    (hSet : transport.timeoutConn.SetDeadline.spec (GF := GF) (hG := hG))
    (γ : transport.TcNames) (c : Loc) (ii : GoInterfaceOk) (wt rt : w64) (cn : Nat) (P Q : Proto GF) (D S : Nat → IProp GF)
    (Rd : RdSt → List w8 → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗
      transport.isTimeoutConn γ c ii wt rt cn P Q D S Rd ⊢
      connMethodsOk (GF := GF) ⟨go.GoType.PointerType transport.timeoutConn.ty, #c⟩ cn P Q (transport.tcD γ rt D)
        (transport.tcS γ rt S) (transport.tcRd γ rt Rd) := by
  iintro ⟨#Hi, #Hc⟩
  ihave #Hc0 := Hc
  iunfold transport.isTimeoutConn at Hc
  icases Hc with ⟨#HConn, -, -, #Hm, -, #H0, -⟩
  iunfold connMethodsOk at Hm
  icases Hm with ⟨#Hlaws, -, #HL, -, #HC, -, -, #HW, #HA, -⟩
  unfold connMethodsOk
  isplit
  · iapply transport.tc_rdlLaws $$ [$Hlaws $H0]
  isplit
  · unfold connReadOk
    iintro !> %k %st %R %p %xs !> %Φ ⟨%hpos, HS, HR, Hp⟩ HΦ
    iapply hRead γ c ii wt rt cn P Q D S Rd k st R p xs $$ [HS HR Hp] HΦ
    iframe Hi Hc0 HS HR Hp
    ipureintro; exact hpos
  isplit
  · iapply transport.tc_connReadLaw $$ HL
  isplit
  · unfold connWriteOk
    iintro !> %W %p %dq %xs !> %Φ ⟨HS, Hp, #HQ⟩ HΦ
    iapply hWrite γ c ii wt rt cn P Q D S Rd W p dq xs $$ [HS Hp] HΦ
    iframe Hi Hc0 HS Hp HQ
  isplit
  · iapply errMethodOk_fwd
    iframe HC
    method_fwd (go.GoType.PointerType transport.timeoutConn.ty)
  isplit
  · unfold rdlMethodOk
    iintro !> %k %tm !> %Φ HD HΦ
    iapply hSet γ c ii wt rt cn P Q D S Rd k tm $$ [HD] HΦ
    iframe Hi Hc0 HD
  isplit
  · unfold rdlMethodOk
    iintro !> %k %tm !> %Φ HD HΦ
    iapply hSetR γ c ii wt rt cn P Q D S Rd k tm $$ [HD] HΦ
    iframe Hi Hc0 HD
  isplit
  · iapply deadlineMethodOk_fwd
    iframe HW
    method_fwd (go.GoType.PointerType transport.timeoutConn.ty)
  isplit
  · iapply connAddrsOk_fwd
    iframe HA
    isplit
    · method_fwd (go.GoType.PointerType transport.timeoutConn.ty)
    · method_fwd (go.GoType.PointerType transport.timeoutConn.ty)
  iapply connOptOk_none
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · method_set (go.GoType.PointerType transport.timeoutConn.ty) go!"CloseWrite"
    · method_set (go.GoType.PointerType transport.timeoutConn.ty) go!"ReadFrom"
    · method_set (go.GoType.PointerType transport.timeoutConn.ty) go!"WriteTo"
    · method_set (go.GoType.PointerType transport.timeoutConn.ty) go!"SyscallConn"
    · method_set (go.GoType.PointerType transport.timeoutConn.ty) go!"ConnectionState"
    · method_set (go.GoType.PointerType transport.timeoutConn.ty) go!"HandshakeContext"
    · method_set (go.GoType.PointerType transport.timeoutConn.ty) go!"ReadOnReady"
    · method_set (go.GoType.PointerType transport.timeoutConn.ty) go!"PassServerTransport"
  · unfold transport.timeoutConn.ty crypto.tls.Conn.ty
    intro h; cases h

theorem transport.rwTimeoutListener.Accept.wp_proof
    (hRead : transport.timeoutConn.Read.spec (GF := GF) (hG := hG))
    (hWrite : transport.timeoutConn.Write.spec (GF := GF) (hG := hG))
    (hSetR : transport.timeoutConn.SetReadDeadline.spec (GF := GF) (hG := hG))
    (hSet : transport.timeoutConn.SetDeadline.spec (GF := GF) (hG := hG)) :
    transport.rwTimeoutListener.Accept.spec (GF := GF) (hG := hG) := by
  intro ln ii A la P Q wt rt
  wp_start as ⟨#HL, #HWt, #HRt, #HA, A⟩
  wp_auto
  wp_bind (App (Val #(methods ii.ty go!"Accept" ii.v)) (Val #()))
  iunfold lisAcceptOk at HA
  iapply HA $$ A
  iintro !> %c %err ⟨A, H⟩
  icases H with (⟨%he, Hc⟩ | #He)
  · subst he
    wp_auto
    iunfold netAcceptedFinal at Hc
    icases Hc with ⟨%a, %cn, %ha, #Hat, Hc⟩
    iunfold netConnFinalOk at Hc
    icases Hc with ⟨%ci, %D, %S, %Rd, %hci, #Hok, #Hfin, HD, HRd, Hs, Hfr⟩
    subst hci
    wp_alloc tc as Htc
    iapply fupd_wp
    imod transport.isTimeoutConn_new tc ci wt rt cn (P a) (Q a) D S Rd $$ [$Htc $Hok $Hfin $HD $HRd] with ⟨%γ, #Htc, HD, HRd⟩
    imodintro
    wp_auto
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
    iexists ⟨go.GoType.PointerType transport.timeoutConn.ty, #tc⟩, transport.tcD γ rt D, transport.tcS γ rt S,
      transport.tcRd γ rt Rd
    iframe HD HRd Hs Hfr
    isplit
    · ipureintro; rfl
    iapply transport.timeoutConn_connOk hRead hWrite hSetR hSet
    iframe Htc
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
