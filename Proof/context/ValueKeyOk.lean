/-
The keys etcd gives `context.WithValue` (`context.valueKeyOk`): what `WithValue` and the new context's `Value`
need of a key, and the proof for each of etcd's five, all empty structs. Lean-first (no Rocq counterpart).
-/
module

public import Proof.context.LibKeysChain
public import Code.go_etcd_io.etcd.server.v3.auth
public import Code.go_etcd_io.etcd.pkg.v3.traceutil
public import Code.go_etcd_io.etcd.client.v3
public import Perennial.Proof.context.ValueCtxContext

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]

/-- **`key` may be given to `context.WithValue`** (persistent): its type is comparable (`WithValue` panics
otherwise), it is neither a `*int` (the type of the `context` package's own key) nor grpc's
incoming-metadata key, and comparing it with itself does not panic (`Value` does). -/
def context.valueKeyOk (key : GoInterfaceOk) : IProp GF :=
  iprop(⌜(∃ n, reflect.comparableN n key.ty = some true) ∧
      _root_.Perennial.context.notIntPtrKey (GoInterface.ok key) ∧
      google_golang_org.grpc.metadata.mdIncomingKey.ty ≠ key.ty⌝ ∗
    _root_.Perennial.context.keyEqOk (GoInterface.ok key) (GoInterface.ok key))

instance context.valueKeyOk_persistent (key : GoInterfaceOk) :
    Persistent (context.valueKeyOk (GF := GF) key) := by
  unfold context.valueKeyOk; infer_instance

end defs

section keys
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]

theorem context.valueKeyOk_authParamIndex [go_etcd_io.etcd.server.v3.auth.Assumptions] :
    ⊢ context.valueKeyOk (GF := GF) ⟨go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty,
        #(zero_val go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex)⟩ := by
  have hc : reflect.comparableN 1 go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty = some true := by
    have hu : underlying go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty =
        go.StructType go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.fields := go.is_underlying
    have hf : go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.fields = [] := by
      unfold go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.fields; rfl
    have hm : go.layoutModelled go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty = false := by
      unfold go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty; decide
    simp [reflect.comparableN, hu, hf, hm, reflect.allTrue]
  unfold context.valueKeyOk
  isplitl []
  · ipureintro
    refine ⟨⟨1, hc⟩, ?_, ?_⟩
    · intro ki h
      cases h
      simp [go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty]
    · simp [google_golang_org.grpc.metadata.mdIncomingKey.ty,
        go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty]
  unfold _root_.Perennial.context.keyEqOk
  iintro !> %ki %kk %Φ %h HΦ
  obtain ⟨h1 | h1, -⟩ := h <;> obtain ⟨h1, h2⟩ := h1 <;>
    simp only [GoInterface.ok.injEq] at h1 h2 <;> subst h1 <;> subst h2 <;>
    simp only [_root_.decide_true] <;> wp_auto <;> iexact HΦ

theorem context.valueKeyOk_authParamPrefix [go_etcd_io.etcd.server.v3.auth.Assumptions] :
    ⊢ context.valueKeyOk (GF := GF) ⟨go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty,
        #(zero_val go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix)⟩ := by
  have hc : reflect.comparableN 1 go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty = some true := by
    have hu : underlying go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty =
        go.StructType go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.fields := go.is_underlying
    have hf : go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.fields = [] := by
      unfold go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.fields; rfl
    have hm : go.layoutModelled go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty = false := by
      unfold go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty; decide
    simp [reflect.comparableN, hu, hf, hm, reflect.allTrue]
  unfold context.valueKeyOk
  isplitl []
  · ipureintro
    refine ⟨⟨1, hc⟩, ?_, ?_⟩
    · intro ki h
      cases h
      simp [go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty]
    · simp [google_golang_org.grpc.metadata.mdIncomingKey.ty,
        go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty]
  unfold _root_.Perennial.context.keyEqOk
  iintro !> %ki %kk %Φ %h HΦ
  obtain ⟨h1 | h1, -⟩ := h <;> obtain ⟨h1, h2⟩ := h1 <;>
    simp only [GoInterface.ok.injEq] at h1 h2 <;> subst h1 <;> subst h2 <;>
    simp only [_root_.decide_true] <;> wp_auto <;> iexact HΦ

theorem context.valueKeyOk_startTime [go_etcd_io.etcd.pkg.v3.traceutil.Assumptions] :
    ⊢ context.valueKeyOk (GF := GF) ⟨go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty,
        #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey)⟩ := by
  have hc : reflect.comparableN 1 go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty = some true := by
    have hu : underlying go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty =
        go.StructType go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.fields := go.is_underlying
    have hf : go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.fields = [] := by
      unfold go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.fields; rfl
    have hm : go.layoutModelled go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty = false := by
      unfold go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty; decide
    simp [reflect.comparableN, hu, hf, hm, reflect.allTrue]
  unfold context.valueKeyOk
  isplitl []
  · ipureintro
    refine ⟨⟨1, hc⟩, ?_, ?_⟩
    · intro ki h
      cases h
      simp [go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty]
    · simp [google_golang_org.grpc.metadata.mdIncomingKey.ty,
        go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty]
  unfold _root_.Perennial.context.keyEqOk
  iintro !> %ki %kk %Φ %h HΦ
  obtain ⟨h1 | h1, -⟩ := h <;> obtain ⟨h1, h2⟩ := h1 <;>
    simp only [GoInterface.ok.injEq] at h1 h2 <;> subst h1 <;> subst h2 <;>
    simp only [_root_.decide_true] <;> wp_auto <;> iexact HΦ

theorem context.valueKeyOk_trace [go_etcd_io.etcd.pkg.v3.traceutil.Assumptions] :
    ⊢ context.valueKeyOk (GF := GF) ⟨go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty,
        #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.TraceKey)⟩ := by
  have hc : reflect.comparableN 1 go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty = some true := by
    have hu : underlying go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty =
        go.StructType go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.fields := go.is_underlying
    have hf : go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.fields = [] := by
      unfold go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.fields; rfl
    have hm : go.layoutModelled go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty = false := by
      unfold go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty; decide
    simp [reflect.comparableN, hu, hf, hm, reflect.allTrue]
  unfold context.valueKeyOk
  isplitl []
  · ipureintro
    refine ⟨⟨1, hc⟩, ?_, ?_⟩
    · intro ki h
      cases h
      simp [go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty]
    · simp [google_golang_org.grpc.metadata.mdIncomingKey.ty,
        go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty]
  unfold _root_.Perennial.context.keyEqOk
  iintro !> %ki %kk %Φ %h HΦ
  obtain ⟨h1 | h1, -⟩ := h <;> obtain ⟨h1, h2⟩ := h1 <;>
    simp only [GoInterface.ok.injEq] at h1 h2 <;> subst h1 <;> subst h2 <;>
    simp only [_root_.decide_true] <;> wp_auto <;> iexact HΦ

theorem context.valueKeyOk_keepAlive [go_etcd_io.etcd.client.v3.Assumptions] :
    ⊢ context.valueKeyOk (GF := GF) ⟨go_etcd_io.etcd.client.v3.keepAliveCtxKey.ty,
        #(zero_val go_etcd_io.etcd.client.v3.keepAliveCtxKey)⟩ := by
  have hc : reflect.comparableN 1 go_etcd_io.etcd.client.v3.keepAliveCtxKey.ty = some true := by
    have hu : underlying go_etcd_io.etcd.client.v3.keepAliveCtxKey.ty =
        go.StructType go_etcd_io.etcd.client.v3.keepAliveCtxKey.fields := go.is_underlying
    have hf : go_etcd_io.etcd.client.v3.keepAliveCtxKey.fields = [] := by
      unfold go_etcd_io.etcd.client.v3.keepAliveCtxKey.fields; rfl
    have hm : go.layoutModelled go_etcd_io.etcd.client.v3.keepAliveCtxKey.ty = false := by
      unfold go_etcd_io.etcd.client.v3.keepAliveCtxKey.ty; decide
    simp [reflect.comparableN, hu, hf, hm, reflect.allTrue]
  unfold context.valueKeyOk
  isplitl []
  · ipureintro
    refine ⟨⟨1, hc⟩, ?_, ?_⟩
    · intro ki h
      cases h
      simp [go_etcd_io.etcd.client.v3.keepAliveCtxKey.ty]
    · simp [google_golang_org.grpc.metadata.mdIncomingKey.ty,
        go_etcd_io.etcd.client.v3.keepAliveCtxKey.ty]
  unfold _root_.Perennial.context.keyEqOk
  iintro !> %ki %kk %Φ %h HΦ
  obtain ⟨h1 | h1, -⟩ := h <;> obtain ⟨h1, h2⟩ := h1 <;>
    simp only [GoInterface.ok.injEq] at h1 h2 <;> subst h1 <;> subst h2 <;>
    simp only [_root_.decide_true] <;> wp_auto <;> iexact HΦ

end keys

end EtcdGrove
end Perennial
