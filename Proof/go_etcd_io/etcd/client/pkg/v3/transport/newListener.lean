/-
The proof of `transport.newListener`, TLS and socket options off. With a timeout the listener is an `*rwTimeoutListener`, whose
right to serve is made of the wrapped listener's (`rwTimeoutListener_serve`), so this file sees `lisServe`'s body.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.newListener
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.newListenOpts
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.newKeepAliveListener
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.wrapTLS
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.rwTimeoutListener__Accept
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.ListenerOptions__IsTimeout
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.ListenerOptions__IsSocketOpts
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.ListenerOptions__IsTLS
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

/-- **The right to serve an `*rwTimeoutListener`**, from the wrapped listener's. -/
theorem transport.rwTimeoutListener_serve
    (hAccept : transport.rwTimeoutListener.Accept.spec (GF := GF) (hG := hG))
    (ln : Loc) (l : GoInterface) (wt rt : w64) (la : GoString) (P Q : GoString → Proto GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport ∗
      ln.[transport.rwTimeoutListener, go!"Listener"] ↦□ l ∗ ln.[transport.rwTimeoutListener, go!"writeTimeout"] ↦□ wt ∗
      ln.[transport.rwTimeoutListener, go!"readTimeout"] ↦□ rt ∗ lisServe l (netAcceptedFinal la P Q) ⊢
      lisServe (GF := GF) (interface.mkOk (go.GoType.PointerType transport.rwTimeoutListener.ty) #ln) (netAccepted la P Q) := by
  unfold lisServe
  iintro ⟨#Hi, #Listener, #Hw, #Hr, ⟨%ii, %A, %h, #Hsh, #Ha, A⟩⟩
  subst h
  iexists ⟨go.GoType.PointerType transport.rwTimeoutListener.ty, #ln⟩, A
  iframe A
  isplit
  · ipureintro; rfl
  isplit
  · iapply lisSharedOk_fwd _ ii
    · method_set (go.GoType.PointerType transport.rwTimeoutListener.ty) go!"ServeConnFunc"
    · method_set (go.GoType.PointerType transport.rwTimeoutListener.ty) go!"SyscallConn"
    iframe Hsh
    isplit
    · method_fwd (go.GoType.PointerType transport.rwTimeoutListener.ty)
    isplit
    · method_fwd (go.GoType.PointerType transport.rwTimeoutListener.ty)
    iintro !> %Φ HΦ
    wp_auto
    iapply HΦ
  iunfold lisAcceptOk
  iintro !> !> %Φ A HΦ
  iapply hAccept ln ii A la P Q wt rt $$ [A] HΦ
  iframe A Ha Hi Listener Hw Hr

theorem transport.newListener.wp_proof
    (hOpts : transport.newListenOpts.spec (GF := GF) (hG := hG))
    (hKal : transport.newKeepAliveListener.spec (GF := GF) (hG := hG))
    (hWrap : transport.wrapTLS.spec (GF := GF) (hG := hG))
    (hTimeout : transport.ListenerOptions.IsTimeout.spec (GF := GF) (hG := hG))
    (hSock : transport.ListenerOptions.IsSocketOpts.spec (GF := GF) (hG := hG))
    (hTLS : transport.ListenerOptions.IsTLS.spec (GF := GF) (hG := hG))
    (hAccept : transport.rwTimeoutListener.Accept.spec (GF := GF) (hG := hG)) :
    transport.newListener.spec (GF := GF) (hG := hG) := by
  intro scheme sl dq fs us ds dt so ti la P Q h1 h2 h3 hso hlc
  wp_start as ⟨#Ha, Hsl, #Hopts, Hso, Hti⟩
  wp_auto
  rw [decide_eq_false h1]
  wp_auto
  rw [decide_eq_false h2]
  wp_auto
  wp_apply hOpts sl dq fs us $$ [Hsl] as %lo ⟨Hlo, Hsl⟩
  · iframe Hsl Hopts
  generalize hv : transport.optsOf us = v at *
  have hsw : ∀ b : Bool, decide (true = b) = b := by decide
  wp_apply hSock lo _ v ds so $$ [Hlo Hso] as %b1 ⟨Hlo, Hso, %hb1⟩
  · iframe Hlo Hso
  obtain rfl := hb1 hso.1 hso.2
  simp only [hsw]
  wp_auto
  wp_apply hSock lo _ v ds so $$ [Hlo Hso] as %b3 ⟨Hlo, Hso, %hb3⟩
  · iframe Hlo Hso
  obtain rfl := hb3 hso.1 hso.2
  simp only [hsw]
  wp_auto
  wp_apply hTimeout lo _ v $$ [Hlo] as %b2 ⟨Hlo, %hb2⟩
  · iframe Hlo
  cases b2
  · simp only [hsw]
    wp_auto
    wp_apply hTimeout lo _ v $$ [Hlo] as %b4 ⟨Hlo, %hb4⟩
    · iframe Hlo
    obtain rfl : b4 = false := by rw [hb4, ← hb2]
    simp only [hsw]
    wp_auto
    wp_apply hKal null (DFrac.own 1) (zero_val net.ListenConfig) la P Q rfl $$ [] as %l %err ⟨-, H⟩
    · iframe Ha
      ileft; ipureintro; rfl
    icases H with (⟨%he, Hs⟩ | ⟨%hl, #He, #Hrd⟩)
    · subst he
      ihave Hs : lisServe l (netAccepted la P Q) $$ [Hs]
      · iapply lisServe_mono $$ [$Hs]
        iintro !> %c H
        imodintro
        iapply netAcceptedFinal_plain $$ H
      wp_auto
      cases hsk : v.skipTLSInfoCheck'
      · wp_auto
        wp_apply hWrap scheme _ l h3 h2 $$ []
        iapply HΦ
        iframe Hsl Hso Hti
        ileft
        iframe Hs
        try (ipureintro; rfl)
      · wp_auto
        wp_apply hTLS lo _ _ dt ti $$ [Hlo Hti] as %b ⟨Hlo, Hti⟩
        · iframe Hlo Hti
        cases b
        · wp_auto
          iapply HΦ
          iframe Hsl Hso Hti
          ileft
          iframe Hs
          try (ipureintro; rfl)
        · wp_auto
          wp_apply hWrap scheme _ l h3 h2 $$ []
          iapply HΦ
          iframe Hsl Hso Hti
          ileft
          iframe Hs
          try (ipureintro; rfl)
    · ihave %hne := netErrOk_ne_nil _ $$ He
      obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
        cases err with
        | nil => exact absurd rfl hne
        | ok ei => exact ⟨ei, rfl⟩
      wp_auto
      iapply HΦ
      iframe Hsl Hso Hti
      iright
      iframe He
      iframe Hrd
      ipureintro; rfl
  · replace hlc : v.ListenConfig'.Control' = func.nil := by
      rcases hlc with h | h
      · rw [h.1, h.2] at hb2; cases hb2
      · exact h
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hlo
    iStructNamed Hlo
    ihave %Hnc := typedPointsto_not_null _ _ _ $$ ListenConfig
    wp_auto
    wp_apply hKal _ (DFrac.own 1) v.ListenConfig' la P Q hlc $$ [ListenConfig] as %l %err ⟨Hcfg, H⟩
    · iframe Ha
      iright; iexact ListenConfig
    icases H with (⟨%he, Hs⟩ | ⟨%hl, #He, #Hrd⟩)
    · subst he
      wp_auto
      wp_alloc ln as Hln
      iStructNamedSuffix Hln "_l"
      ipersist Listener_l
      ipersist writeTimeout_l
      ipersist readTimeout_l
      ihave Hs := transport.rwTimeoutListener_serve hAccept ln l v.writeTimeout' v.readTimeout' la P Q $$ [Hs]
      · iframe Listener_l writeTimeout_l readTimeout_l Hs
        iPkgInit
      wp_auto
      cases hsk : v.skipTLSInfoCheck'
      · wp_auto
        wp_apply hWrap scheme _ _ h3 h2 $$ []
        iapply HΦ
        iframe Hsl Hso Hti
        ileft
        iframe Hs
        try (ipureintro; rfl)
      · wp_auto
        rw [← hsk]
        icases Hcfg with (%h | Hcfg)
        · exact absurd h Hnc
        ihave Hlo : lo ↦ ({ v with Listener' := interface.mkOk (go.GoType.PointerType transport.rwTimeoutListener.ty) #ln } :
            transport.ListenerOptions) $$ [Listener Hcfg socketOpts tlsInfo skipTLSInfoCheck writeTimeout readTimeout]
        · iapply typedPointsto_combine _ _ _ Hnn
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        wp_apply hTLS lo _ _ dt ti $$ [Hlo Hti] as %b ⟨Hlo, Hti⟩
        · iframe Hlo Hti
        cases b
        · wp_auto
          iapply HΦ
          iframe Hsl Hso Hti
          ileft
          iframe Hs
          try (ipureintro; rfl)
        · wp_auto
          wp_apply hWrap scheme _ _ h3 h2 $$ []
          iapply HΦ
          iframe Hsl Hso Hti
          ileft
          iframe Hs
          try (ipureintro; rfl)
    · ihave %hne := netErrOk_ne_nil _ $$ He
      obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
        cases err with
        | nil => exact absurd rfl hne
        | ok ei => exact ⟨ei, rfl⟩
      wp_auto
      iapply HΦ
      iframe Hsl Hso Hti
      iright
      iframe He
      iframe Hrd
      ipureintro; rfl

end proof

end EtcdGrove
end Perennial
