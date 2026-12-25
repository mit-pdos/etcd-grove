/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/serveCtx__startHandler.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.serveCtx__startHandler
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

theorem embed.serveCtx.startHandler.wp_proof
    (wp_Add : sync.WaitGroup.Add.spec (GF := GF) (hG := hG))
    (wp_Done : sync.WaitGroup.Done.spec (GF := GF) (hG := hG)) :
    embed.serveCtx.startHandler.spec (GF := GF) (hG := hG) := by
  intro sctx errh h P R Q
  wp_start as ⟨Hg, Htok, Hh, Herrh⟩
  iunfold embed.ownGroup at Hg
  icases Hg with ⟨%n, Hg⟩
  wp_auto
  wp_apply (sync.tokJoinL.WaitGroup.wp_Add_of wp_Add R _ 1 _ n _) $$ [$Hpkg $Hg $Htok] as ⟨Hg, Hpend⟩
  wp_apply (sync.tokJoinL.wp_fork _ 1 _ R _ _ CoPset.subseteq_top) $$ [Hpend] [sctx handler errHandler Hh Herrh]
  · iexact Hpend
  · iintro Hdone Hrest
    wp_auto
    wp_apply wp_with_defer as %defer defer
    (try wp_auto)
    wp_apply_core (wp_wand) $$ [Hh Hrest]
    · iapply Hh $$ Hrest
    iintro %v ⟨%err, %Hv, Hrest, HQ⟩
    subst Hv
    wp_auto
    ihave Herrh := Herrh $$ Hrest HQ
    wp_if_destruct
    · icases Herrh with ⟨Herrh, -⟩
      icases Herrh $$ [] with ⟨Hrest, HR⟩
      · itrivial
      wp_apply (sync.tokJoinL.WaitGroup.wp_Done_of wp_Done (nroot.@"embed.wg") 1 (structFieldRef go_etcd_io.etcd.server.v3.embed.serveCtx go!"wg" sctx) R) $$ [$Hpkg $Hdone $HR] as Htok0
      ihave Htt := (threadTok_level0 (GF := GF)).2 $$ [Htok0 Hrest]
      · iframe
      iframe Htt
      try itrivial
    · icases Herrh with ⟨-, Herrh⟩
      wp_apply_core (wp_wand) $$ [Herrh]
      · iapply Herrh; ipureintro; assumption
      iintro %v ⟨%Hv, Hrest, HR⟩
      subst Hv
      wp_auto
      wp_apply (sync.tokJoinL.WaitGroup.wp_Done_of wp_Done (nroot.@"embed.wg") 1 (structFieldRef go_etcd_io.etcd.server.v3.embed.serveCtx go!"wg" sctx) R) $$ [$Hpkg $Hdone $HR] as Htok0
      ihave Htt := (threadTok_level0 (GF := GF)).2 $$ [Htok0 Hrest]
      · iframe
      iframe Htt
      try itrivial
  iintro Htok
  wp_auto
  iapply HΦ
  iframe Htok
  unfold embed.ownGroup
  iexists n + 1
  iexact Hg

end proof

end EtcdGrove
end Perennial
