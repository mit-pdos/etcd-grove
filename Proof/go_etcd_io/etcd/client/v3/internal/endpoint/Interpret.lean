/-
Proof of `Spec/go_etcd_io/etcd/client/v3/internal/endpoint/Interpret.lean`, over the translated code
(#81 group D, 2026-12-03). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.internal.endpoint.Interpret

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.internal.endpoint.Assumptions]

/-- `Interpret(ep)` returns `translateEndpoint(ep)`'s address and server name; for a plain endpoint
neither unix prefix holds (`HasPrefix`) nor does `://` occur (`Contains`), so `translateEndpoint`
returns `ep, ep, CredsOptional` (`endpoint.go:116-117`). -/
theorem endpoint.Interpret.wp_proof
    (wp_HasPrefix : _root_.Perennial.strings.HasPrefix.spec (GF := GF) (hG := hG))
    (wp_Contains : _root_.Perennial.strings.Contains.spec (GF := GF) (hG := hG)) :
    endpoint.Interpret.spec (GF := GF) (hG := hG) := by
  intro ep
  wp_start as %Hp
  obtain ⟨h1, h2, h3⟩ := Hp
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  wp_auto
  wp_func_call
  wp_auto
  wp_apply wp_HasPrefix
  rw [decide_eq_false h2]
  wp_auto
  wp_apply wp_HasPrefix
  rw [decide_eq_false h3]
  wp_auto
  wp_apply wp_Contains
  rw [decide_eq_false h1]
  wp_auto
  simp only [go_etcd_io.etcd.client.v3.internal.endpoint.CredsOptional]
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
