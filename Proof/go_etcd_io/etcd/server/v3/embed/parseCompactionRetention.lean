/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/parseCompactionRetention.lean`: `Atoi`, then the mode or `ParseDuration`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.parseCompactionRetention
public import Perennial.Spec.strconv.Atoi
public import Proof.time.DurationText

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.parseCompactionRetention.wp_proof
    (hAtoi : _root_.Perennial.strconv.Atoi.spec (GF := GF) (hG := hG))
    (hParse : _root_.Perennial.time.ParseDuration.specText (GF := GF) (hG := hG)) :
    embed.parseCompactionRetention.spec (GF := GF) (hG := hG) := by
  intro mode retention ret h
  wp_start as #Hv
  unfold embed.varsInit
  icases Hv with ⟨#Hmp, #Hmr, -⟩
  wp_auto
  wp_apply hAtoi $$ [] as %x %err Herr
  rcases h with ⟨n, hn, h0, h⟩ | ⟨h0, rfl⟩
  · rw [hn]
    icases Herr with ⟨%hx, %he⟩
    subst hx he
    wp_auto
    rw [decide_eq_true (show sint.Z (W64 0) ≤ sint.Z (W64 n) from h0)]
    wp_auto
    rcases h with ⟨hm, rfl⟩ | ⟨hm, rfl⟩
    · rw [decide_eq_true hm]
      wp_auto
      iapply HΦ; itrivial
    · rw [decide_eq_false (show ¬ mode = go!"revision" by rw [hm]; decide)]
      wp_auto
      rw [decide_eq_true hm]
      wp_auto
      iapply HΦ; itrivial
  · rw [_root_.Perennial.time.parseInt_durationText]
    unfold _root_.Perennial.strconv.numErrorOf
    icases Herr with ⟨-, %l, %e, %he, -, -⟩
    subst he
    wp_auto
    wp_apply hParse ret h0 $$ []
    iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
