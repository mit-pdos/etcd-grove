/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/traceutil/EnsureTrace.lean`. Lean-first (no Rocq counterpart); unit P1b (2026-10-14).
(pr-nocrash/etcd-22774, 2026-11-27) The new trace's child span (etcd-io/etcd#22774): the context's
otel span (`trace.SpanFromContext.specOtel`), its provider and tracer (`trace.otelSpan_tp`), the
tracer's `Start` (`trace.tracerStartOk`), then `WithValue` at `TraceKey{}` over the context `Start`
returns.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.EnsureTrace
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Get
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__IsEmpty
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.newTrace
public import Spec.context.WithValue
public import Proof.go_opentelemetry_io.otel.trace.SpanCtxLaws
public import Spec.context.WithValueWeak
public import Spec.go_opentelemetry_io.otel.trace.SpanFromContext
public import Spec.go_opentelemetry_io.otel.trace.WithAttributes
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.fieldsToAttributes
public import Proof.go_opentelemetry_io.otel.trace.OtelSpanOk
public import Proof.context.ReqKeys

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_etcd_io.etcd.pkg.v3.traceutil

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.traceutil.Assumptions]

/-- `TraceKey{}` is none of the libraries' keys (`context.libKeys`). -/
private theorem traceKey_libKeys_ne : ∀ k ∈ context.libKeys, ∀ k' : GoInterfaceOk,
    k = GoInterface.ok k' →
    k'.ty ≠ (⟨go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty,
      #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.TraceKey)⟩ : GoInterfaceOk).ty := by
  intro k hk k' h
  simp only [context.libKeys, List.mem_cons, List.not_mem_nil, _root_.or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [metadata.mdIncomingKeyAny, metadata.mdOutgoingKeyAny, peer.peerKeyAny,
      trace.spanKeyVal, interface.mkOk, GoInterface.ok.injEq] at h <;> subst h <;>
    simp [google_golang_org.grpc.metadata.mdIncomingKey.ty,
      google_golang_org.grpc.metadata.mdOutgoingKey.ty, google_golang_org.grpc.peer.peerKey.ty,
      go_opentelemetry_io.otel.trace.traceContextKeyType.ty,
      go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty]

/-- **The start time through `WithValue` at `TraceKey{}`**: a `valueCtx` at a key of another type
than `StartTimeKey` answers `Value(StartTimeKey{})` as its parent does. -/
private theorem startTimeOk_traceKey (ctx1 c' : GoInterfaceOk) (v : GoInterface) :
    (□ (∀ (k : GoInterface) (R : GoInterface → Prop),
        ⌜k = GoInterface.ok ⟨go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty,
            #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.TraceKey)⟩ ∨
          ∀ k' : GoInterfaceOk, k = GoInterface.ok k' →
            k'.ty ≠ go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty⌝ -∗
        ⌜k = GoInterface.ok ⟨go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty,
            #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.TraceKey)⟩ → R v⌝ -∗
        (⌜k ≠ GoInterface.ok ⟨go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty,
            #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.TraceKey)⟩⌝ -∗
          {{ True }} (App (Val #(methods ctx1.ty go!"Value" ctx1.v)) (Val #k))
          {{ (w : GoInterface), RET #w; ⌜R w⌝ }}) -∗
        {{ True }} (App (Val #(methods c'.ty go!"Value" c'.v)) (Val #k))
        {{ (w : GoInterface), RET #w; ⌜R w⌝ }}) ∗
      context.startTimeOk (GF := GF) ctx1 : IProp GF) ⊢ context.startTimeOk c' := by
  have hk : go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty ≠
      go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty := by
    simp [go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty,
      go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty]
  iintro ⟨#Hdel, #Hst⟩
  iunfold context.startTimeOk
  imodintro
  iintro %Φ' HΦ'
  iapply Hdel $$ %startTimeKeyAny %startTimeRes
  · ipureintro; right; intro k' hk'
    rcases k' with ⟨kty, kv⟩
    simp only [startTimeKeyAny, interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq] at hk'
    rw [← hk'.1]; exact hk
  · ipureintro; intro h
    exfalso
    simp only [startTimeKeyAny, interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq] at h
    exact hk h.1
  · iintro %_ %Φ''
    imodintro
    iintro - HΦ''
    iunfold context.startTimeOk at Hst
    iapply Hst
    iexact HΦ''
  · itrivial
  · iexact HΦ'

set_option hygiene false in
/-- The new trace (`IsEmpty()` true): its child span (etcd-io/etcd#22774), `newTrace`, then
`context.WithValue(ctx', TraceKey{}, t)` over the context `ctx'` the tracer's `Start` returns. -/
local macro "et_new" : tactic => `(tactic| (
  icases Hsv with (%Hc | #Hsv)
  · simp_all
  (try wp_auto)
  iunfold traceutil.ownFields at Hf
  icases Hf with ⟨%ffs, Hffs, Hfcap, %Hfwf⟩
  wp_apply hFA fields ffs _ $$ [Hffs] as %attrs Hffs
  · iframe #; iframe Hffs; (try (ipureintro; exact Hfwf))
  ihave Hf : traceutil.ownFields fields $$ [Hffs Hfcap]
  · iunfold traceutil.ownFields
    iexists _
    iframe
    (try (ipureintro; exact Hfwf))
  (try wp_auto)
  wp_apply hWA as %o1 -
  (try wp_auto)
  wp_apply wp_slice_literal
  (try (isplitr; · ipureintro; rfl))
  (try iintro %osl ⟨-, -⟩)
  (try wp_auto)
  wp_apply hSFC ctx $$ [] as %sp %Hsp
  · iframe #; (try iPkgInit)
  ihave #HTP := trace.otelSpan_tp (GF := GF) _ Hsp
  iunfold trace.otelSpanTP at HTP
  icases HTP with ⟨%si, %Hsi, #HTPc⟩
  subst Hsi
  (try wp_auto)
  wp_apply HTPc as %tp #HTr
  (try wp_auto)
  wp_apply HTr as %tr #HSt
  (try wp_auto)
  iunfold trace.tracerStartOk at HSt
  wp_apply HSt as %ctx1 %sp1
    ⟨⟨%vs1, #Htx1, Hic1⟩, -, #Htr1, #Hmd1, %Hsp1, #Hspw1, #Hstw1, #Hlibw1, -, -⟩
  · iframe #; (try (ileft; iexact Hctr))
  (try wp_auto)
  wp_apply hNew op lg sp1 fields $$ [Hf] as %t1 ⟨%Ht1n, Ht1⟩
  · iframe #; iframe Hf; (try (ipureintro; right; exact Hsp1))
  (try wp_auto)
  ihave #Hctr1 := Htx1 $$ Hctr
  wp_apply hWV ctx1 ⟨go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty,
      #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.TraceKey)⟩ _ $$ []
    as %c ⟨%Hcnn, -, -, %c', %vs, %Hc, #Hmd, #Htx, #Hic, #Htr, -, #Hdel⟩
  · iframe #; ipureintro; right; right; right; left; rfl
  subst Hc
  (try wp_auto)
  iapply HΦ
  iframe Ht1
  isplitr
  · ipureintro
    refine ⟨Ht1n, ?_⟩
    intro t0 _ hf
    simp_all
  isplitr
  · iapply Htr
    ipureintro; first | exact ⟨rfl, Ht1n, rfl⟩ | exact ⟨Ht1n, rfl⟩ | simp [Ht1n]
  isplitr
  · iintro !> %md #H
    iapply Hmd
    iapply Hmd1 $$ H
  iexists vs
  isplitr
  · ihave #Hc2 := Htx $$ %_ Hctr1
    iexact Hc2
  isplitl [Hic1]
  · iintro Hi
    ihave Hi1 := Hic1 $$ Hi
    ihave Hi2 := Hic $$ %_ Hi1
    iexact Hi2
  isplitr
  · iintro !> #Hsp
    ihave #Hsp1' := Hspw1 $$ Hsp
    have hk : go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty ≠
        go_opentelemetry_io.otel.trace.traceContextKeyType.ty := by
      simp [go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty,
        go_opentelemetry_io.otel.trace.traceContextKeyType.ty]
    iapply (trace.spanCtxOk_valueCtx (GF := GF) ctx1 ⟨go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty,
        #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.TraceKey)⟩ c' _ hk)
    iframe Hdel Hsp1'
  isplitr
  · iintro !> #Hlib
    ihave #Hlib1 := Hlibw1 $$ Hlib
    iapply (context.libCtxOk_of_valueWand (GF := GF) ctx1 c' ⟨go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty,
        #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.TraceKey)⟩ _
        traceKey_libKeys_ne) $$ Hdel Hmd Hlib1
  iintro !> #Hst
  ihave #Hst1 := Hstw1 $$ Hst
  iapply (startTimeOk_traceKey (GF := GF) ctx1 c' _)
  (try iframe Hdel Hst1)))

theorem traceutil.EnsureTrace.wp_proof
    (hGet : traceutil.Get.spec (GF := GF) (hG := hG))
    (hIE : traceutil.Trace.IsEmpty.spec (GF := GF) (hG := hG))
    (hNew : traceutil.newTrace.spec (GF := GF) (hG := hG))
    (hWV : context.WithValue.spec (GF := GF) (hG := hG))
    (hSFC : trace.SpanFromContext.specOtel (GF := GF) (hG := hG))
    (hFA : traceutil.fieldsToAttributes.spec (GF := GF) (hG := hG))
    (hWA : trace.WithAttributes.spec (GF := GF) (hG := hG)) :
    traceutil.EnsureTrace.spec (GF := GF) (hG := hG) := by
  intro ctx cd o e lg op fields
  wp_start as ⟨#Hctr, #Hctx, Ho, Hf, #Hlz, #Hsv⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #HsvG : (⌜o.isSome⌝ ∨ trace.spanValOk ctx) $$ []
  · icases Hsv with (%h | #h)
    · ileft; ipureintro; exact h.1
    · iright; iexact h
  wp_auto
  wp_apply hGet ctx o $$ [] as %t0 ⟨%Ht0n, Ht0⟩
  · iframe #
  cases o with
  | some t' =>
    icases Ht0 with %Ht0
    subst Ht0
    simp only [traceutil.ownTraceOpt]
    (try wp_auto)
    wp_apply hIE t0 e $$ [Ho] as Ho
    · iframe #; iframe Ho
    cases e
    · (try wp_auto)
      iapply HΦ
      iframe Ho
      isplitr
      · ipureintro
        refine ⟨Ht0n, ?_⟩
        intro t1 h _
        cases h; rfl
      isplitr
      · iexact Hctx
      isplitr
      · iintro !> %md #H; iexact H
      iexists cd.Values
      have hcd : ({ cd with Values := cd.Values } : context.ContextDesc (IProp GF)) = cd := by
        cases cd; rfl
      rw [hcd]
      iframe Hctr
      isplitr
      · iintro Hi; iexact Hi
      isplitr
      · iintro !> #Hsp; iexact Hsp
      isplitr
      · iintro !> #Hlib; iexact Hlib
      iintro !> #Hst; iexact Hst
    · et_new
  | none =>
    (try wp_auto)
    wp_apply hIE t0 true $$ [Ht0] as Ht0
    · iframe #; iframe Ht0
    et_new

theorem traceutil.EnsureTrace.wp_proofWeak
    (hGet : traceutil.Get.spec (GF := GF) (hG := hG))
    (hIE : traceutil.Trace.IsEmpty.spec (GF := GF) (hG := hG))
    (hNew : traceutil.newTrace.spec (GF := GF) (hG := hG))
    (hWVW : context.WithValue.specWeak (GF := GF) (hG := hG))
    (hSFC : trace.SpanFromContext.specOtel (GF := GF) (hG := hG))
    (hFA : traceutil.fieldsToAttributes.spec (GF := GF) (hG := hG))
    (hWA : trace.WithAttributes.spec (GF := GF) (hG := hG)) :
    traceutil.EnsureTrace.specWeak (GF := GF) (hG := hG) := by
  intro ctx cd o e lg op fields
  wp_start as ⟨#Hweak, #Hctx, Ho, Hf, #Hlz, #Hsv⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #HsvG : (⌜o.isSome⌝ ∨ trace.spanValOk ctx) $$ []
  · icases Hsv with (%h | #h)
    · ileft; ipureintro; exact h.1
    · iright; iexact h
  wp_auto
  wp_apply hGet ctx o $$ [] as %t0 ⟨%Ht0n, Ht0⟩
  · iframe #
  cases o with
  | some t' =>
    icases Ht0 with %Ht0
    subst Ht0
    simp only [traceutil.ownTraceOpt]
    (try wp_auto)
    wp_apply hIE t0 e $$ [Ho] as Ho
    · iframe #; iframe Ho
    cases e
    · (try wp_auto)
      iapply HΦ
      iframe Ho
      isplitr
      · ipureintro
        refine ⟨Ht0n, ?_⟩
        intro t1 h _
        cases h; rfl
      isplitr
      · iexact Hctx
      isplitr
      · iintro !> %md #H; iexact H
      isplitr
      · iexact Hweak
      isplitr
      · iintro !> #Hlib; iexact Hlib
      isplitr
      · iintro !> #Hn; iexact Hn
      iintro !> #Hc; iexact Hc
    · icases Hsv with (%Hc | #Hsv)
      · simp_all
      (try wp_auto)
      iunfold traceutil.ownFields at Hf
      icases Hf with ⟨%ffs, Hffs, Hfcap, %Hfwf⟩
      wp_apply hFA fields ffs _ $$ [Hffs] as %attrs Hffs
      · iframe #; iframe Hffs; (try (ipureintro; exact Hfwf))
      ihave Hf : traceutil.ownFields fields $$ [Hffs Hfcap]
      · iunfold traceutil.ownFields
        iexists _
        iframe
        (try (ipureintro; exact Hfwf))
      (try wp_auto)
      wp_apply hWA as %o1 -
      (try wp_auto)
      wp_apply wp_slice_literal
      (try (isplitr; · ipureintro; rfl))
      (try iintro %osl ⟨-, -⟩)
      (try wp_auto)
      wp_apply hSFC ctx $$ [] as %sp %Hsp
      · iframe #; (try iPkgInit)
      ihave #HTP := trace.otelSpan_tp (GF := GF) _ Hsp
      iunfold trace.otelSpanTP at HTP
      icases HTP with ⟨%si, %Hsi, #HTPc⟩
      subst Hsi
      (try wp_auto)
      wp_apply HTPc as %tp #HTr
      (try wp_auto)
      wp_apply HTr as %tr #HSt
      (try wp_auto)
      iunfold trace.tracerStartOk at HSt
      wp_apply HSt as %ctx1 %sp1
        ⟨-, #Hwk1, #Htr1, #Hmd1, %Hsp1, -, -, #Hlibw1, #Hnetw1, #Hcausew1⟩
      · isplitr
        · iright; iexact Hweak
        iexact Hsv
      (try wp_auto)
      wp_apply hNew op lg sp1 fields $$ [Hf] as %t1 ⟨%Ht1n, Ht1⟩
      · iframe #; iframe Hf; (try (ipureintro; right; exact Hsp1))
      (try wp_auto)
      ihave #Hweak1 := Hwk1 $$ Hweak
      wp_apply hWVW ctx1 _ $$ [] as %c' ⟨#Hmd, #Htr, #Hdel, #Hwkw, #Hnetw, #Hcausew⟩
      (try wp_auto)
      iapply HΦ
      iframe Ht1
      isplitr
      · ipureintro
        refine ⟨Ht1n, ?_⟩
        intro t0 _ hf
        simp_all
      isplitr
      · iapply Htr
        ipureintro; first | exact ⟨Ht1n, rfl⟩ | simp [Ht1n]
      isplitr
      · iintro !> %md #H
        iapply Hmd
        iapply Hmd1 $$ H
      isplitr
      · iapply Hwkw $$ Hweak1
      isplitr
      · iintro !> #Hlib
        ihave #Hlib1 := Hlibw1 $$ Hlib
        iapply (context.libCtxOk_of_valueWand (GF := GF) ctx1 c' ⟨go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty,
            #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.TraceKey)⟩ _
            traceKey_libKeys_ne) $$ Hdel Hmd Hlib1
      isplitr
      · iintro !> #Hn
        iapply Hnetw
        iapply Hnetw1 $$ Hn
      iintro !> #Hc
      iapply Hcausew
      iapply Hcausew1 $$ Hc

  | none =>
    (try wp_auto)
    wp_apply hIE t0 true $$ [Ht0] as Ht0
    · iframe #; iframe Ht0
    icases Hsv with (%Hc | #Hsv)
    · simp_all
    (try wp_auto)
    iunfold traceutil.ownFields at Hf
    icases Hf with ⟨%ffs, Hffs, Hfcap, %Hfwf⟩
    wp_apply hFA fields ffs _ $$ [Hffs] as %attrs Hffs
    · iframe #; iframe Hffs; (try (ipureintro; exact Hfwf))
    ihave Hf : traceutil.ownFields fields $$ [Hffs Hfcap]
    · iunfold traceutil.ownFields
      iexists _
      iframe
      (try (ipureintro; exact Hfwf))
    (try wp_auto)
    wp_apply hWA as %o1 -
    (try wp_auto)
    wp_apply wp_slice_literal
    (try (isplitr; · ipureintro; rfl))
    (try iintro %osl ⟨-, -⟩)
    (try wp_auto)
    wp_apply hSFC ctx $$ [] as %sp %Hsp
    · iframe #; (try iPkgInit)
    ihave #HTP := trace.otelSpan_tp (GF := GF) _ Hsp
    iunfold trace.otelSpanTP at HTP
    icases HTP with ⟨%si, %Hsi, #HTPc⟩
    subst Hsi
    (try wp_auto)
    wp_apply HTPc as %tp #HTr
    (try wp_auto)
    wp_apply HTr as %tr #HSt
    (try wp_auto)
    iunfold trace.tracerStartOk at HSt
    wp_apply HSt as %ctx1 %sp1
      ⟨-, #Hwk1, #Htr1, #Hmd1, %Hsp1, -, -, #Hlibw1, #Hnetw1, #Hcausew1⟩
    · isplitr
      · iright; iexact Hweak
      iexact Hsv
    (try wp_auto)
    wp_apply hNew op lg sp1 fields $$ [Hf] as %t1 ⟨%Ht1n, Ht1⟩
    · iframe #; iframe Hf; (try (ipureintro; right; exact Hsp1))
    (try wp_auto)
    ihave #Hweak1 := Hwk1 $$ Hweak
    wp_apply hWVW ctx1 _ $$ [] as %c' ⟨#Hmd, #Htr, #Hdel, #Hwkw, #Hnetw, #Hcausew⟩
    (try wp_auto)
    iapply HΦ
    iframe Ht1
    isplitr
    · ipureintro
      refine ⟨Ht1n, ?_⟩
      intro t0 _ hf
      simp_all
    isplitr
    · iapply Htr
      ipureintro; first | exact ⟨Ht1n, rfl⟩ | simp [Ht1n]
    isplitr
    · iintro !> %md #H
      iapply Hmd
      iapply Hmd1 $$ H
    isplitr
    · iapply Hwkw $$ Hweak1
    isplitr
    · iintro !> #Hlib
      ihave #Hlib1 := Hlibw1 $$ Hlib
      iapply (context.libCtxOk_of_valueWand (GF := GF) ctx1 c' ⟨go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty,
          #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.TraceKey)⟩ _
          traceKey_libKeys_ne) $$ Hdel Hmd Hlib1
    isplitr
    · iintro !> #Hn
      iapply Hnetw
      iapply Hnetw1 $$ Hn
    iintro !> #Hc
    iapply Hcausew
    iapply Hcausew1 $$ Hc

end proof

end EtcdGrove
end Perennial
