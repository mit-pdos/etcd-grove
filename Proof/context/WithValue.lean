/-
The trust boundary: `context.WithValue`'s context facts (Perennial proves `WithValue` with a post giving the new `*valueCtx`'s fields; see the spec's file), as the axiom `context.WithValue.wp_core`, whose post gives those fields in place of the incoming-metadata transfer; `context.WithValue.wp_proof` proves the spec from it.
-/
module

public import Spec.context.WithValue
public import Proof.context.LibKeysChain

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI 

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- (TRUSTED) **`context.WithValue`'s context facts, with the new context's fields** (#94 `dyn`, pinS ctx,
2026-12-16): `context.WithValue.spec` with its incoming-metadata transfer
`□ (∀ md, metadata.ctxInMD parent md -∗ metadata.ctxInMD c' md)` replaced by what the code does: `c'` is
`&valueCtx{parent, key, val}` (go1.27.3 `src/context/context.go:738`, `WithValue`'s only return), whose
fields are never written again; the field facts are what Perennial proves of `WithValue`
(`Perennial.context.WithValue.wp_proof`). The transfer is then a theorem (`metadata.ctxInMD_valueCtx`,
below): the old statement claimed it of the root of `parent`'s chain (a context of a type nothing
fixes, `ctxChain`'s last case), which it only passes on. The rest is the old axiom's (see the spec's
docstring for why it is faithful). (2026-12-23, #91) `[HasExt reflectExt]`: the body asks `reflectlite` whether the key's
type is comparable. -/
axiom context.WithValue.wp_core [HasExt reflectExt] [_root_.Perennial.context.Assumptions] :
  ∀ (parent key : GoInterfaceOk) (v : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
      ⌜key.ty = go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty ∨
        key.ty = go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty ∨
        key.ty = go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty ∨
        key = ⟨go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty,
          #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.TraceKey)⟩ ∨
        key.ty = go_etcd_io.etcd.client.v3.keepAliveCtxKey.ty⌝ }}
    (App (App (App (Val (@! context.WithValue)) (Val #(GoInterface.ok parent)))
      (Val #(GoInterface.ok key))) (Val #v))
  {{ (c : GoInterface), RET #c; ⌜c ≠ GoInterface.nil⌝ ∗
      □ (∀ cd : context.ContextDesc (IProp GF), mvcc.txnCtx parent cd -∗
        ∃ (c' : GoInterfaceOk) (vs : GMap GoInterface GoInterface), ⌜c = GoInterface.ok c'⌝ ∗
          ⌜c'.ty = go.GoType.PointerType _root_.Perennial.context.valueCtx.ty⌝ ∗
          mvcc.txnCtx c' { cd with Values := vs }) ∗
      □ (∀ cd : context.ContextDesc (IProp GF), context.isContext parent cd -∗
        ∃ (c' : GoInterfaceOk) (vs : GMap GoInterface GoInterface), ⌜c = GoInterface.ok c'⌝ ∗
          ⌜c'.ty = go.GoType.PointerType _root_.Perennial.context.valueCtx.ty⌝ ∗
          context.isContext c' { cd with Values := vs }) ∗
      ∃ (c' : GoInterfaceOk) (vs : GMap GoInterface GoInterface), ⌜c = GoInterface.ok c'⌝ ∗
        ⌜c'.ty = go.GoType.PointerType _root_.Perennial.context.valueCtx.ty⌝ ∗
        (∃ q : Loc, ⌜c' = interface.mk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q⌝ ∗
          _root_.Perennial.context.vctxField q ↦□ (interface.ok parent : GoInterface) ∗
          structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□ (interface.ok key : GoInterface) ∗
          structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ v) ∗
        □ (∀ cd : context.ContextDesc (IProp GF), mvcc.txnCtx parent cd -∗
          mvcc.txnCtx c' { cd with Values := vs }) ∗
        □ (∀ cd : context.ContextDesc (IProp GF), context.isContext parent cd -∗
          context.isContext c' { cd with Values := vs }) ∗
        □ (∀ t : Loc, ⌜key.ty = go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty ∧ t ≠ null ∧
            v = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.traceutil.Trace.ty) #t⌝ -∗
          traceutil.ctxTraceIs c' (some t)) ∗
        □ (∀ o : Option Loc, ⌜key.ty ≠ go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty⌝ -∗
          traceutil.ctxTraceIs parent o -∗ traceutil.ctxTraceIs c' o) ∗
        □ (∀ (k : GoInterface) (R : GoInterface → Prop),
          ⌜k = GoInterface.ok key ∨ ∀ k' : GoInterfaceOk, k = GoInterface.ok k' → k'.ty ≠ key.ty⌝ -∗
          ⌜k = GoInterface.ok key → R v⌝ -∗
          (⌜k ≠ GoInterface.ok key⌝ -∗
            {{ True }} (App (Val #(methods parent.ty go!"Value" parent.v)) (Val #k))
            {{ (w : GoInterface), RET #w; ⌜R w⌝ }}) -∗
          {{ True }} (App (Val #(methods c'.ty go!"Value" c'.v)) (Val #k))
          {{ (w : GoInterface), RET #w; ⌜R w⌝ }}) }}

/-- A key of one of the types `WithValue`'s spec admits is not grpc's incoming-metadata key. -/
theorem context.WithValue.key_ne_mdIncoming (key : GoInterfaceOk)
    (hk : key.ty = go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty ∨
        key.ty = go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty ∨
        key.ty = go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty ∨
        key = ⟨go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty,
          #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.TraceKey)⟩ ∨
        key.ty = go_etcd_io.etcd.client.v3.keepAliveCtxKey.ty) :
    ∀ kk : GoInterfaceOk, (GoInterface.ok key : GoInterface) = GoInterface.ok kk →
      kk.ty ≠ google_golang_org.grpc.metadata.mdIncomingKey.ty := by
  intro kk hkk
  cases hkk
  rcases hk with h | h | h | h | h
  all_goals first
    | (rw [h]; unfold google_golang_org.grpc.metadata.mdIncomingKey.ty
         go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty; simp)
    | (rw [h]; unfold google_golang_org.grpc.metadata.mdIncomingKey.ty
         go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty; simp)
    | (rw [h]; unfold google_golang_org.grpc.metadata.mdIncomingKey.ty
         go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty; simp)
    | (subst h; unfold google_golang_org.grpc.metadata.mdIncomingKey.ty
         go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty; simp)
    | (rw [h]; unfold google_golang_org.grpc.metadata.mdIncomingKey.ty
         go_etcd_io.etcd.client.v3.keepAliveCtxKey.ty; simp)

/-- `context.WithValue.spec` from the core axiom: the incoming-metadata transfer from the new
`*valueCtx`'s fields (`metadata.ctxInMD_valueCtx`, proved over Perennial's chain). -/
theorem context.WithValue.wp_proof [HasExt reflectExt] [_root_.Perennial.context.Assumptions] :
    context.WithValue.spec (GF := GF) (hG := hG) := by
  intro parent key v
  iintro %Φ Hpre HΦ
  ihave %hk : ⌜_⌝ $$ [Hpre]
  · icases Hpre with ⟨-, %hk⟩
    ipureintro; exact hk
  iapply (context.WithValue.wp_core parent key v) $$ Hpre
  inext
  iintro %c ⟨%hne, #Htxn, #Hctx, %c', %vs, %hc, %hty, ⟨%q, %hq, #Hf, #Hkf, #Hvf⟩, #Htxn', #Hctx',
      #Htr1, #Htr2, #Hval⟩
  iapply HΦ
  iframe %hne
  isplitl []
  · iexact Htxn
  isplitl []
  · iexact Hctx
  iexists c', vs
  isplitl []
  · ipureintro; exact hc
  isplitl []
  · ipureintro; exact hty
  iframe #
  isplitl []
  · imodintro
    iintro %md #Hmd
    subst hq
    iapply metadata.ctxInMD_valueCtx q parent (GoInterface.ok key) v
      (context.WithValue.key_ne_mdIncoming key hk) md
    iframe #
  ipureintro; exact hq

end proof

end EtcdGrove
end Perennial
