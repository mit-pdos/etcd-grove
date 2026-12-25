/-
The proof of `transport.NewTimeoutListener`: `newListener` with the options `WithTimeout` and `WithTLSInfo`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutListener
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.WithTimeout
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.WithTLSInfo
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.newListener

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

theorem transport.NewTimeoutListener.wp_proof
    (hWT : transport.WithTimeout.spec (GF := GF) (hG := hG))
    (hWI : transport.WithTLSInfo.spec (GF := GF) (hG := hG))
    (hNew : transport.newListener.spec (GF := GF) (hG := hG)) :
    transport.NewTimeoutListener.spec (GF := GF) (hG := hG) := by
  intro la scheme t rd wt dt ti P Q h1 h2 h3
  wp_start as ⟨#Ha, Hti⟩
  wp_auto
  wp_apply hWT rd wt as %f1 #H1
  wp_apply hWI t as %f2 #H2
  wp_apply wp_slice_literal (V := GoFunc) [f1, f2]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply hNew scheme _ (DFrac.own 1) [f1, f2]
    [fun v => { v with writeTimeout' := wt, readTimeout' := rd }, fun v => { v with tlsInfo' := t }] (DFrac.own 1) dt
    (zero_val transport.SocketOpts) ti la P Q h1 h2 h3 ⟨rfl, rfl⟩ (.inr rfl) $$ [Hsl Hti] as %l %err ⟨-, -, Hti, H⟩
  · iframe Ha Hsl
    isplitr
    · iapply BigSepL2.bigSepL2_cons.2
      iframe H1
      iapply BigSepL2.bigSepL2_cons.2
      iframe H2
      iapply BigSepL2.bigSepL2_nil.2
      itrivial
    isplitr
    · unfold transport.soptsAt
      ileft; ipureintro; rfl
    simp only [transport.optsOf, List.foldl]
    iexact Hti
  iapply HΦ
  isplitl [Hti]
  · iexact Hti
  icases H with (⟨%he, Hs⟩ | ⟨%hl, #He, -⟩)
  · ileft; iframe Hs; ipureintro; exact he
  · iright; iframe He; ipureintro; exact hl

end proof

end EtcdGrove
end Perennial
