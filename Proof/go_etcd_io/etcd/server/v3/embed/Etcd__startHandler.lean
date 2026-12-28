/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/Etcd__startHandler.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.Etcd__startHandler
public import Spec.go_etcd_io.etcd.server.v3.embed.Etcd__errHandler
public import Perennial.Spec.sync.WaitGroup__Add
public import Perennial.Spec.sync.WaitGroup__Done

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.Etcd.startHandler.wp_proof
    (wp_errHandler : embed.Etcd.errHandler.spec (GF := GF) (hG := hG))
    (wp_Add : sync.WaitGroup.Add.spec (GF := GF) (hG := hG))
    (wp_Done : sync.WaitGroup.Done.spec (GF := GF) (hG := hG)) :
    embed.Etcd.startHandler.spec (GF := GF) (hG := hG) := by
  intro e c γ h
  wp_start as ⟨#He, Hown, Htok, Hh⟩
  iunfold embed.ownHandlers at Hown
  icases Hown with ⟨%q, Hq, Hg⟩
  iunfold embed.ownGroup at Hg
  icases Hg with ⟨%n, Hg⟩
  icases (embed.errSend_half γ q).1 $$ Hq with ⟨Hq, Hq'⟩
  wp_auto
  wp_apply (sync.tokJoinL.WaitGroup.wp_Add_of wp_Add (embed.errSend γ q.half) _ 1 _ n _) $$ [$Hpkg $Hg $Htok] as ⟨Hg, Hpend⟩
  wp_apply (sync.tokJoinL.wp_fork _ 1 _ (embed.errSend γ q.half) _ _ CoPset.subseteq_top) $$ [Hpend] [e handler Hq' Hh]
  · iexact Hpend
  · iintro Hdone Hrest
    wp_auto
    wp_apply wp_with_defer as %defer defer
    (try wp_auto)
    wp_apply_core (wp_wand) $$ [Hh Hq' Hrest]
    · iapply Hh $$ Hq' Hrest
    iintro %v ⟨%err, %Hv, Hq', Hrest⟩
    subst Hv
    wp_auto
    icases (threadTokFrom_succ (GF := GF) 1 threadBound_gt).1 $$ Hrest with ⟨Htok, Hrest⟩
    wp_apply wp_errHandler e c γ q.half err $$ [$Hpkg $Hpkg2 $Hpkg3 $He $Hq' $Htok] as ⟨Hq', Htok⟩
    wp_apply (sync.tokJoinL.WaitGroup.wp_Done_of wp_Done (nroot.@"embed.wg") 1 (structFieldRef go_etcd_io.etcd.server.v3.embed.Etcd go!"wg" e) (embed.errSend γ q.half)) $$ [$Hpkg $Hdone $Hq'] as Htok0
    ihave Hrest := (threadTokFrom_succ (GF := GF) 1 threadBound_gt).2 $$ [Htok Hrest]
    · iframe
    ihave Htt := (threadTok_level0 (GF := GF)).2 $$ [Htok0 Hrest]
    · iframe
    iframe Htt
    try itrivial
  iintro Htok
  wp_auto
  iapply HΦ
  iframe Htok
  unfold embed.ownHandlers embed.ownGroup
  iexists q.half
  iframe Hq
  iexists n + 1
  iapply sync.tokJoinL.ownAdder_wand _ _ 1 _ (n + 1) _ $$ [] Hg
  iintro ⟨Hw, Hq'⟩ Hq
  iapply Hw
  iapply (embed.errSend_half γ q).2
  iframe

end proof

end EtcdGrove
end Perennial
