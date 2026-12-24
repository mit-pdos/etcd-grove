/-
The proof of `transport.newListener`, TLS, timeouts and socket options off.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.newListener
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.newListenOpts
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.newKeepAliveListener
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.wrapTLS
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.ListenerOptions__IsTimeout
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.ListenerOptions__IsSocketOpts
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.ListenerOptions__IsTLS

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

theorem transport.newListener.wp_proof
    (hOpts : transport.newListenOpts.spec (GF := GF) (hG := hG))
    (hKal : transport.newKeepAliveListener.spec (GF := GF) (hG := hG))
    (hWrap : transport.wrapTLS.spec (GF := GF) (hG := hG))
    (hTimeout : transport.ListenerOptions.IsTimeout.spec (GF := GF) (hG := hG))
    (hSock : transport.ListenerOptions.IsSocketOpts.spec (GF := GF) (hG := hG))
    (hTLS : transport.ListenerOptions.IsTLS.spec (GF := GF) (hG := hG)) :
    transport.newListener.spec (GF := GF) (hG := hG) := by
  intro scheme sl dq fs us ds dt so ti la P Q h1 h2 h3 hso hto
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
  obtain rfl : b2 = false := by rw [hb2, hto.1, hto.2]; rfl
  simp only [hsw]
  wp_auto
  wp_apply hTimeout lo _ v $$ [Hlo] as %b4 ⟨Hlo, %hb4⟩
  · iframe Hlo
  obtain rfl : b4 = false := by rw [hb4, hto.1, hto.2]; rfl
  simp only [hsw]
  wp_auto
  wp_apply hKal la P Q $$ [] as %l %err H
  · iframe Ha
  icases H with (⟨%he, Hs⟩ | ⟨%hl, #He⟩)
  · subst he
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
    ipureintro; rfl

end proof

end EtcdGrove
end Perennial
