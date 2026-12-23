/-
Proof of `Spec/go_etcd_io/etcd/client/v3/mirror/syncer__SyncUpdates.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.mirror.syncer__SyncUpdates
public import Spec.go_etcd_io.etcd.client.v3.WithPrefix
public import Spec.go_etcd_io.etcd.client.v3.WithRev

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 client mirror

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.mirror.Assumptions]

theorem syncer.SyncUpdates.wp_proof (wp_WithPrefix : WithPrefix.spec (GF := GF) (hG := hG))
    (wp_WithRev : WithRev.spec (GF := GF) (hG := hG)) :
    syncer.SyncUpdates.spec (GF := GF) (hG := hG) := by
  intro s cl p R dq ctx w Post
  iintro %Φ ⟨#Hpkg, #Hs, Hrev, %HR, #Hw, Hwatch⟩ HΦ
  rw [go_etcd_io.etcd.client.v3.mirror.syncer.TypeAssumptions.ptr_SyncUpdates_unfold.method_unfold]
  wp_pures
  iunfold isSyncer at Hs
  icases Hs with ⟨#Hc, #Hp⟩
  wp_auto
  simp only [HR, decide_false]
  wp_auto
  wp_apply wp_WithPrefix as %f0 #H0
  wp_apply wp_WithRev as %f1 #H1
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  ipersist Hsl
  wp_auto
  ihave #Hopts : optsAt (GF := GF) _ [withPrefixM, withRevM (R + W64 1)] $$ []
  · unfold optsAt
    iexists _
    iframe Hsl
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %f %g %Hf %Hg
    simp only [show sint.nat (W64 (0 + 1)) = 1 from rfl, List.set_cons_succ, List.set_cons_zero] at Hf
    rcases i with _ | _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at Hf Hg
      subst Hf Hg; iexact H0
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at Hf Hg
      subst Hf Hg; iexact H1
    · simp at Hf
  rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Watch_unfold.method_unfold]
  wp_pures
  wp_auto
  wp_apply Hwatch $$ %_ [] as %ch HPost
  · iexact Hopts
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
