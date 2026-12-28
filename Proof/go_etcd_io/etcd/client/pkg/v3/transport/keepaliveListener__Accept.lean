/-
The proof of `(*keepaliveListener).Accept`: the `*keepAliveConn` it returns promotes every method of the `*net.TCPConn` a
server calls, so it has its contract (`keepAliveConn_connOk`).
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.keepaliveListener__Accept
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.createKeepaliveConn
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.keepAliveConn__SetKeepAlive
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.keepAliveConn__SetKeepAlivePeriod
public import Spec.fmt.ErrorfWraps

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

/-- A `*keepAliveConn` has the contract of the `*net.TCPConn` it embeds. -/
theorem transport.keepAliveConn_connOk (k t : Loc) (cn : Nat) (P Q : Proto GF) (D S : Nat → IProp GF)
    (Rd : RdSt → List w8 → IProp GF) :
    k.[transport.keepAliveConn, go!"TCPConn"] ↦□ t ∗
      connMethodsOk ⟨go.GoType.PointerType _root_.Perennial.net.TCPConn.ty, #t⟩ cn P Q D S Rd ⊢
      connMethodsOk (GF := GF) ⟨go.GoType.PointerType transport.keepAliveConn.ty, #k⟩ cn P Q D S Rd := by
  iintro ⟨#Hk, #H⟩
  iapply connMethodsOk_fwd _ ⟨go.GoType.PointerType _root_.Perennial.net.TCPConn.ty, #t⟩ cn P Q D S Rd Rd
  iframe H
  isplit
  · isplit
    · method_fwd (go.GoType.PointerType transport.keepAliveConn.ty)
    isplit
    · method_fwd (go.GoType.PointerType transport.keepAliveConn.ty)
    isplit
    · method_fwd (go.GoType.PointerType transport.keepAliveConn.ty)
    isplit
    · method_fwd (go.GoType.PointerType transport.keepAliveConn.ty)
    · method_fwd (go.GoType.PointerType transport.keepAliveConn.ty)
  iunfold connMethodsOk at H
  icases H with ⟨-, #HR, #HL, #HW, #HC, -, -, -, -, #HO⟩
  iframe HL
  isplit
  · iapply connReadOk_fwd
    iframe HR
    method_fwd (go.GoType.PointerType transport.keepAliveConn.ty)
  isplit
  · iapply connWriteOk_fwd
    iframe HW
    method_fwd (go.GoType.PointerType transport.keepAliveConn.ty)
  isplit
  · iapply errMethodOk_fwd
    iframe HC
    method_fwd (go.GoType.PointerType transport.keepAliveConn.ty)
  iunfold connOptOk at HO
  icases HO with ⟨#HO1, #HO2, #HOw, #HO3, #HO4, -⟩
  unfold connOptOk
  isplit
  · icases HO1 with (%h | #HO1)
    · exfalso
      revert h
      method_set_some (go.GoType.PointerType _root_.Perennial.net.TCPConn.ty) go!"CloseWrite"
    · iright
      iapply errMethodOk_fwd
      iframe HO1
      method_fwd (go.GoType.PointerType transport.keepAliveConn.ty)
  isplit
  · iapply connPromoted_fwd _ ⟨go.GoType.PointerType _root_.Perennial.net.TCPConn.ty, #t⟩ cn _ (by method_set_some (go.GoType.PointerType _root_.Perennial.net.TCPConn.ty) go!"ReadFrom")
    iframe HO2
    method_fwd (go.GoType.PointerType transport.keepAliveConn.ty)
  isplit
  · iright
    icases HOw with (%h | #HOw)
    · exfalso
      revert h
      method_set_some (go.GoType.PointerType _root_.Perennial.net.TCPConn.ty) go!"ReadFrom"
    iapply connPromoted_fwd _ ⟨go.GoType.PointerType _root_.Perennial.net.TCPConn.ty, #t⟩ cn _ (by method_set_some (go.GoType.PointerType _root_.Perennial.net.TCPConn.ty) go!"Write")
    iframe HOw
    method_fwd (go.GoType.PointerType transport.keepAliveConn.ty)
  isplit
  · iapply connPromoted_fwd _ ⟨go.GoType.PointerType _root_.Perennial.net.TCPConn.ty, #t⟩ cn _ (by method_set_some (go.GoType.PointerType _root_.Perennial.net.TCPConn.ty) go!"WriteTo")
    iframe HO3
    method_fwd (go.GoType.PointerType transport.keepAliveConn.ty)
  isplit
  · iapply connPromoted_fwd _ ⟨go.GoType.PointerType _root_.Perennial.net.TCPConn.ty, #t⟩ cn _ (by method_set_some (go.GoType.PointerType _root_.Perennial.net.TCPConn.ty) go!"SyscallConn")
    iframe HO4
    method_fwd (go.GoType.PointerType transport.keepAliveConn.ty)
  ipureintro
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · method_set (go.GoType.PointerType transport.keepAliveConn.ty) go!"ConnectionState"
  · method_set (go.GoType.PointerType transport.keepAliveConn.ty) go!"HandshakeContext"
  · method_set (go.GoType.PointerType transport.keepAliveConn.ty) go!"ReadOnReady"
  · method_set (go.GoType.PointerType transport.keepAliveConn.ty) go!"PassServerTransport"
  · unfold transport.keepAliveConn.ty crypto.tls.Conn.ty
    intro h; cases h

/-- `fmt.Errorf(format, err)`, `format` with one verb, `%w`: an error of a listener. -/
theorem transport.wp_netErrorf (hWrap : fmt.ErrorfWraps.spec (GF := GF) (hG := hG)) (format : GoString)
    (sl : GoSlice) (ii : GoInterfaceOk) (hwf : fmt.errArgsWf [ii] format [GoInterface.ok ii])
    (hw : fmt.wrapsErr format [GoInterface.ok ii] ii) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ sl ↦* [GoInterface.ok ii] ∗ netErrOk (GoInterface.ok ii) }}
      (App (App (Val (@! _root_.Perennial.fmt.Errorf)) (Val #format)) (Val #sl))
    {{ (e : GoInterfaceOk), RET #(GoInterface.ok e); netErrOk (GF := GF) (GoInterface.ok e) }} := by
  iintro %Φ ⟨#Hi, Hsl, #He⟩ HΦ
  iunfold netErrOk at He
  icases He with ⟨%ii', %h, #Hf, -⟩
  iapply hWrap format sl [GoInterface.ok ii] [ii] ii hwf hw (by simp) $$ [Hsl]
  · iframe Hi Hsl
    iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => errOk (GF := GF) e)).2
    iapply errOk_of_fmtErrorOk ii $$ Hf
  iintro !> %e ⟨#Hok, #Hwr⟩
  iapply HΦ
  iapply netErrOk_wrapsTo e _ $$ [$Hok $Hwr]

theorem transport.keepaliveListener.Accept.wp_proof
    (hCreate : transport.createKeepaliveConn.spec (GF := GF) (hG := hG))
    (hSet : transport.keepAliveConn.SetKeepAlive.spec (GF := GF) (hG := hG))
    (hPeriod : transport.keepAliveConn.SetKeepAlivePeriod.spec (GF := GF) (hG := hG))
    (hWrap : fmt.ErrorfWraps.spec (GF := GF) (hG := hG)) :
    transport.keepaliveListener.Accept.spec (GF := GF) (hG := hG) := by
  intro k ii A la P Q
  wp_start as ⟨#Hk, #HA, A⟩
  wp_auto
  wp_bind (App (Val #(methods ii.ty go!"Accept" ii.v)) (Val #()))
  iunfold lisAcceptOk at HA
  iapply HA $$ A
  iintro !> %c %err ⟨A, H⟩
  icases H with (⟨%he, Hc⟩ | #He)
  · subst he
    wp_auto
    iunfold tcpAcceptedFinal at Hc
    icases Hc with ⟨%a, %cn, %t, %x, %y, %ha, %hc, #Hat, Hc⟩
    subst hc
    iunfold netConnFinalOk at Hc
    icases Hc with ⟨%ci, %D, %S, %Rd, %hci, #Hok, #Hfin, HD, HRd, Hs, Hfr⟩
    ihave #His := sendTok_connIs _ _ _ _ $$ Hs
    cases hci
    wp_apply hCreate t as %kc Hkc
    ipersist Hkc
    wp_apply hSet kc t cn a x y true $$ [] as %e1 #He1
    · iframe Hkc Hat His
    iunfold netErrOrNil at He1
    icases He1 with (%h | #He1)
    · subst h
      wp_auto
      wp_apply hPeriod kc t cn a x y _ $$ [] as %e2 #He2
      · iframe Hkc Hat His
      iunfold netErrOrNil at He2
      icases He2 with (%h | #He2)
      · subst h
        wp_auto
        iapply HΦ
        iframe A
        ileft
        isplit
        · ipureintro; rfl
        unfold netAcceptedFinal
        iexists a, cn
        isplit
        · ipureintro; exact ha
        isplit
        · iapply net.connAt_conn $$ Hat
        unfold netConnFinalOk
        iexists ⟨go.GoType.PointerType transport.keepAliveConn.ty, #kc⟩, D, S, Rd
        iframe HD HRd Hs Hfr
        isplit
        · ipureintro; rfl
        isplit
        · iapply transport.keepAliveConn_connOk $$ [$Hkc $Hok]
        iapply connDeadlineFinal_fwd _ ⟨go.GoType.PointerType _root_.Perennial.net.TCPConn.ty, #t⟩
        iframe Hfin
        isplit
        · method_fwd (go.GoType.PointerType transport.keepAliveConn.ty)
        · method_fwd (go.GoType.PointerType transport.keepAliveConn.ty)
      · ihave ⟨%ei, %hei⟩ : ⌜∃ ei, e2 = GoInterface.ok ei⌝ $$ []
        · iunfold netErrOk at He2
          icases He2 with ⟨%ei, %h, -⟩
          ipureintro; exact ⟨ei, h.1⟩
        subst hei
        wp_auto
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %sl ⟨Hsl, -⟩
        wp_apply transport.wp_netErrorf hWrap _ _ ei ?wfe2 ?wwe2 $$ [Hsl] as %ew #Hew
        case wfe2 => errargs_wf
        case wwe2 => wraps_err
        · iframe Hsl He2
        try wp_auto
        iapply HΦ
        iframe A
        iright; iexact Hew
    · ihave ⟨%ei, %hei⟩ : ⌜∃ ei, e1 = GoInterface.ok ei⌝ $$ []
      · iunfold netErrOk at He1
        icases He1 with ⟨%ei, %h, -⟩
        ipureintro; exact ⟨ei, h.1⟩
      subst hei
      wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl ⟨Hsl, -⟩
      wp_apply transport.wp_netErrorf hWrap _ _ ei ?wfe1 ?wwe1 $$ [Hsl] as %ew #Hew
      case wfe1 => errargs_wf
      case wwe1 => wraps_err
      · iframe Hsl He1
      try wp_auto
      iapply HΦ
      iframe A
      iright; iexact Hew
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
