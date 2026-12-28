/-
**`Transport.Start`, field by field** (rafthttp stage 6c; its axiom's statement is restated over
this in 6d): the two round trippers, the two empty maps, the two probers and the dial-retry
rate. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.newStreamRoundTripper
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.NewRoundTripper
public import Spec.golang_org.x.time.rate.Every

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions]

/-- **A round tripper `NewTimeoutTransport` made is one the prober may probe on** (etcd-grove#94 prober,
2026-12-18): `transport.peerRtOk rt` (what `NewRoundTripper` and `newStreamRoundTripper` return) gives
`probing.rtProbeOk rt` (what makes `NewProber`'s post a `probing.proberOk`, `rafthttp.proberOk_of_newProberOk`): its `roundTripperOk`, at any network `H`, holds the
transport's `transportOk` for its dynamic type `*http.Transport`. -/
theorem rafthttp.rtProbeOk_of_peerRtOk (H : http.HttpNet GF) (rt : GoInterface) :
    transport.peerRtOk rt ⊢ probing.rtProbeOk (GF := GF) rt := by
  iintro #Hp
  iunfold transport.peerRtOk at Hp
  icases Hp with ⟨%t, %Ht, #Hall⟩
  ihave #Hrt := Hall $$ %H
  iunfold http.roundTripperOk at Hrt
  icases Hrt with ⟨%ti, %Hti, #Hty, -⟩
  injection Hti with Hti
  subst Hti
  ihave ⟨%tr, %Htv, #Htok⟩ := Hty $$ %rfl
  iunfold probing.rtProbeOk
  iexists tr
  isplitr
  · ipureintro; simp only at Htv; rw [Ht, Htv]
  · iexact Htok

private theorem probeRT_nonNil (rt : GoInterface) :
    probing.rtProbeOk (GF := GF) rt ⊢ ⌜rt ≠ interface.nil⌝ := by
  iintro Hrt
  iunfold probing.rtProbeOk at Hrt
  icases Hrt with ⟨%_, %Hrt, -⟩
  ipureintro
  rw [Hrt]
  exact fun h => nomatch h

/-- **A prober `NewProber(rt)` returned, over a round tripper the probes may use, is a prober** (etcd-grove#94
prober, 2026-12-18): `NewProber`'s post `probing.newProberOk p rt` with `probing.rtProbeOk rt` is the `probing.proberOk p`
that `addPeerToProber` takes. -/
theorem rafthttp.proberOk_of_newProberOk (p rt : GoInterface) :
    probing.newProberOk p rt ∗ probing.rtProbeOk rt ⊢ probing.proberOk (GF := GF) p := by
  iintro ⟨#Hn, #Hrt⟩
  iunfold probing.newProberOk at Hn
  icases Hn with ⟨%ti, %Hti, #Hra, #Hrm, #Hret⟩
  iunfold probing.proberOk
  iexists ti
  isplitr
  · ipureintro; exact Hti
  isplitr
  · iexact Hra
  isplitr
  · iexact Hrm
  iexists rt
  isplitr
  · iexact Hret
  · iexact Hrt

/-- `rafthttp.Transport.Start_core` for any predicate of the error (p2-su-err) and any premise `T` of the `TLSInfo`
(p2-mainlibs, 2026-12-28). -/
theorem rafthttp.Transport.Start_coreErr (Er : GoInterface → IProp GF) [hA : ErrAny Er]
    (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop)
    (hNSRT : rafthttp.newStreamRoundTripper.specErrT T Er (GF := GF) (hG := hG))
    (hNRT : rafthttp.NewRoundTripper.specErrT T Er (GF := GF) (hG := hG))
    (hNewProber : probing.NewProber.spec (GF := GF) (hG := hG))
    (hEvery : rate.Every.spec (GF := GF) (hG := hG))
    (H : http.HttpNet GF) (t : Loc) (tls : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo)
    (dt : w64) (dq1 dq2 : DFrac) (srt0 prt0 pp0 sp0 : GoInterface) (pm0 rm0 : Loc) (drf0 : w64)
    (Htls : transport.tlsEmpty tls) (HT : T tls) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗ startOver ∗
        t.[rafthttp.Transport, go!"TLSInfo"] ↦{dq1} tls ∗
        t.[rafthttp.Transport, go!"DialTimeout"] ↦{dq2} dt ∗
        t.[rafthttp.Transport, go!"streamRt"] ↦ srt0 ∗
        t.[rafthttp.Transport, go!"pipelineRt"] ↦ prt0 ∗
        t.[rafthttp.Transport, go!"peers"] ↦ pm0 ∗
        t.[rafthttp.Transport, go!"remotes"] ↦ rm0 ∗
        t.[rafthttp.Transport, go!"pipelineProber"] ↦ pp0 ∗
        t.[rafthttp.Transport, go!"streamProber"] ↦ sp0 ∗
        t.[rafthttp.Transport, go!"DialRetryFrequency"] ↦ drf0 }}
      (App (Val (t @!! go.GoType.PointerType rafthttp.Transport.ty @!! go!"Start")) (Val #()))
    {{ (err : GoInterface), RET #err;
        t.[rafthttp.Transport, go!"TLSInfo"] ↦{dq1} tls ∗
        t.[rafthttp.Transport, go!"DialTimeout"] ↦{dq2} dt ∗
        (Er err ∗ (∃ srt prt : GoInterface,
          t.[rafthttp.Transport, go!"streamRt"] ↦ srt ∗
          t.[rafthttp.Transport, go!"pipelineRt"] ↦ prt) ∗
          t.[rafthttp.Transport, go!"peers"] ↦ pm0 ∗
          t.[rafthttp.Transport, go!"remotes"] ↦ rm0 ∗
          t.[rafthttp.Transport, go!"pipelineProber"] ↦ pp0 ∗
          t.[rafthttp.Transport, go!"streamProber"] ↦ sp0 ∗
          t.[rafthttp.Transport, go!"DialRetryFrequency"] ↦ drf0 ∨
         ⌜err = GoInterface.nil⌝ ∗ ∃ (srt prt pp sp : GoInterface) (pm rm : Loc) (drf : w64),
          t.[rafthttp.Transport, go!"streamRt"] ↦ srt ∗ http.roundTripperOk H srt ∗
          t.[rafthttp.Transport, go!"pipelineRt"] ↦ prt ∗ http.roundTripperOk H prt ∗
          t.[rafthttp.Transport, go!"peers"] ↦ pm ∗ pm ↦$ (∅ : GMap w64 GoInterface) ∗
          t.[rafthttp.Transport, go!"remotes"] ↦ rm ∗ rm ↦$ (∅ : GMap w64 Loc) ∗
          t.[rafthttp.Transport, go!"pipelineProber"] ↦ pp ∗ probing.proberOk pp ∗
          t.[rafthttp.Transport, go!"streamProber"] ↦ sp ∗ probing.proberOk sp ∗
          t.[rafthttp.Transport, go!"DialRetryFrequency"] ↦ drf) }} := by
  wp_start as ⟨#Hover, Htls, Hdt, Hsrt, Hprt, Hpm, Hrm, Hpp, Hsp, Hdrf⟩
  wp_alloc_auto
  wp_auto
  wp_apply hNSRT tls dt Htls HT $$ [$Hover] as %srt %err1 Hsrtok
  (try wp_auto)
  icases Hsrtok with (He1 | ⟨%Heq1, #Hsrtok⟩)
  · ihave %Hne1 := hA.ne _ $$ He1
    cases err1 with
    | nil => exact absurd rfl Hne1
    | ok ei =>
      wp_auto
      iapply HΦ
      iframe
      ileft
      iframe
  subst Heq1
  ihave #HsrtH : http.roundTripperOk H srt $$ []
  · iunfold transport.peerRtOk at Hsrtok
    icases Hsrtok with ⟨%_, %Ht, #Hall⟩
    rw [Ht]
    iexact Hall
  ihave #Hsrtp := rafthttp.rtProbeOk_of_peerRtOk H srt $$ Hsrtok
  wp_auto
  wp_apply hNRT tls dt Htls HT as %prt %err2 Hprtok
  (try wp_auto)
  icases Hprtok with (He2 | ⟨%Heq2, #Hprtok⟩)
  · ihave %Hne2 := hA.ne _ $$ He2
    cases err2 with
    | nil => exact absurd rfl Hne2
    | ok ei =>
      wp_auto
      iapply HΦ
      iframe
      ileft
      iframe
  subst Heq2
  ihave #HprtH : http.roundTripperOk H prt $$ []
  · iunfold transport.peerRtOk at Hprtok
    icases Hprtok with ⟨%_, %Ht, #Hall⟩
    rw [Ht]
    iexact Hall
  ihave #Hprtp := rafthttp.rtProbeOk_of_peerRtOk H prt $$ Hprtok
  (try wp_auto)
  wp_apply (wp_map_make1 (K := w64) (V := Loc) _ _) as %rm Hrmm
  (try wp_auto)
  wp_apply (wp_map_make1 (K := w64) (V := GoInterface) _ _) as %pm Hpmm
  (try wp_auto)
  ihave %Hpnn := probeRT_nonNil prt $$ Hprtp
  wp_apply hNewProber prt Hpnn as %pp #Hppn
  ihave #Hppok := rafthttp.proberOk_of_newProberOk _ prt $$ [Hppn Hprtp]
  · isplitl
    · iexact Hppn
    · iexact Hprtp
  (try wp_auto)
  ihave %Hsnn := probeRT_nonNil srt $$ Hsrtp
  wp_apply hNewProber srt Hsnn as %sp #Hspn
  ihave #Hspok := rafthttp.proberOk_of_newProberOk _ srt $$ [Hspn Hsrtp]
  · isplitl
    · iexact Hspn
    · iexact Hsrtp
  (try wp_auto)
  -- `DialRetryFrequency == 0` on a float64: the uninterpreted `float64Eq` (Perennial `08d191151`)
  cases float64Eq drf0 (W64 0)
  rotate_left
  all_goals (try wp_auto)
  · wp_apply hEvery as %drf _
    (try wp_auto)
    iapply HΦ
    iframe
    iright
    iframe
    iframe #
    ipureintro; rfl
  · iapply HΦ
    iframe
    iright
    iframe
    iframe #
    ipureintro; rfl

/-- **`t.Start()`** on the fields it reads (`TLSInfo`, with no certificate: `transport.tlsEmpty`;
`DialTimeout`) and writes, for the network `H`, once the program's start is over: an error (the round trippers' fields written), or the two round trippers of `H`, the two maps
empty, the two probers and a dial-retry rate. -/
theorem rafthttp.Transport.Start_core
    (hNSRT : rafthttp.newStreamRoundTripper.spec (GF := GF) (hG := hG))
    (hNRT : rafthttp.NewRoundTripper.spec (GF := GF) (hG := hG))
    (hNewProber : probing.NewProber.spec (GF := GF) (hG := hG))
    (hEvery : rate.Every.spec (GF := GF) (hG := hG))
    (H : http.HttpNet GF) (t : Loc) (tls : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo)
    (dt : w64) (dq1 dq2 : DFrac) (srt0 prt0 pp0 sp0 : GoInterface) (pm0 rm0 : Loc) (drf0 : w64)
    (Htls : transport.tlsEmpty tls) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗ startOver ∗
        t.[rafthttp.Transport, go!"TLSInfo"] ↦{dq1} tls ∗
        t.[rafthttp.Transport, go!"DialTimeout"] ↦{dq2} dt ∗
        t.[rafthttp.Transport, go!"streamRt"] ↦ srt0 ∗
        t.[rafthttp.Transport, go!"pipelineRt"] ↦ prt0 ∗
        t.[rafthttp.Transport, go!"peers"] ↦ pm0 ∗
        t.[rafthttp.Transport, go!"remotes"] ↦ rm0 ∗
        t.[rafthttp.Transport, go!"pipelineProber"] ↦ pp0 ∗
        t.[rafthttp.Transport, go!"streamProber"] ↦ sp0 ∗
        t.[rafthttp.Transport, go!"DialRetryFrequency"] ↦ drf0 }}
      (App (Val (t @!! go.GoType.PointerType rafthttp.Transport.ty @!! go!"Start")) (Val #()))
    {{ (err : GoInterface), RET #err;
        t.[rafthttp.Transport, go!"TLSInfo"] ↦{dq1} tls ∗
        t.[rafthttp.Transport, go!"DialTimeout"] ↦{dq2} dt ∗
        (⌜err ≠ GoInterface.nil⌝ ∗ (∃ srt prt : GoInterface,
          t.[rafthttp.Transport, go!"streamRt"] ↦ srt ∗
          t.[rafthttp.Transport, go!"pipelineRt"] ↦ prt) ∗
          t.[rafthttp.Transport, go!"peers"] ↦ pm0 ∗
          t.[rafthttp.Transport, go!"remotes"] ↦ rm0 ∗
          t.[rafthttp.Transport, go!"pipelineProber"] ↦ pp0 ∗
          t.[rafthttp.Transport, go!"streamProber"] ↦ sp0 ∗
          t.[rafthttp.Transport, go!"DialRetryFrequency"] ↦ drf0 ∨
         ⌜err = GoInterface.nil⌝ ∗ ∃ (srt prt pp sp : GoInterface) (pm rm : Loc) (drf : w64),
          t.[rafthttp.Transport, go!"streamRt"] ↦ srt ∗ http.roundTripperOk H srt ∗
          t.[rafthttp.Transport, go!"pipelineRt"] ↦ prt ∗ http.roundTripperOk H prt ∗
          t.[rafthttp.Transport, go!"peers"] ↦ pm ∗ pm ↦$ (∅ : GMap w64 GoInterface) ∗
          t.[rafthttp.Transport, go!"remotes"] ↦ rm ∗ rm ↦$ (∅ : GMap w64 Loc) ∗
          t.[rafthttp.Transport, go!"pipelineProber"] ↦ pp ∗ probing.proberOk pp ∗
          t.[rafthttp.Transport, go!"streamProber"] ↦ sp ∗ probing.proberOk sp ∗
          t.[rafthttp.Transport, go!"DialRetryFrequency"] ↦ drf) }} :=
  rafthttp.Transport.Start_coreErr errNe (fun _ => True) (fun tls dt h _ => hNSRT tls dt h)
    (fun tls dt h _ => hNRT tls dt h) hNewProber hEvery H t tls dt dq1 dq2 srt0 prt0 pp0 sp0 pm0 rm0 drf0 Htls trivial

end proof

end EtcdGrove
end Perennial
