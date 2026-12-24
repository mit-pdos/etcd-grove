/-
zapcore's `ioCore`, the core `NewCore` builds, meets the core contract at its enabler's level
(p2-su-zap, 2026-12-24). Its `Write` is a hypothesis: the model of `ioCore.Write` is not approved yet.
-/
module

public import Spec.go_uber_org.zap.zapcore.NewCoreOk
public import Proof.go_uber_org.zap.zapcore.AddCore

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_uber_org.zap.zapcore.Assumptions]

/-- `NewCore(enc, ws, enab)` is a core at `enab`'s level. -/
theorem zapcore.NewCore.wp_proofOk
    (wp_Get : zap.internal.pool.Pool.Get.spec (GF := GF) (hG := hG))
    (wp_Write : zapcore.ioCore.Write.spec (GF := GF) (hG := hG)) :
    zapcore.NewCore.specOk (GF := GF) (hG := hG) := by
  intro m enc ws enab
  wp_start as ⟨#He, #Henc, #Hws⟩
  iapply wp_fupd
  wp_auto
  wp_alloc c as Hc
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hc
  wp_auto
  iStructNamed Hc
  ipersist LevelEnabler
  ipersist enc
  ipersist out
  imodintro
  iapply HΦ
  ihave %Hei : (iprop(⌜∃ ei : GoInterfaceOk, enab = GoInterface.ok ei⌝) : IProp GF) $$ []
  · unfold zapcore.enablerOk
    icases He with ⟨%ei, %hei, -⟩
    ipureintro; exact ⟨ei, hei⟩
  obtain ⟨ei, rfl⟩ := Hei
  unfold zapcore.coreOk
  iexists _
  isplitr
  · ipureintro; rfl
  isplitl []
  · iintro %lvl !> %Φ - HΦ
    wp_method_call
    wp_call
    wp_auto
    icases enabler_wp $$ He with #He
    wp_apply He as %b %hb
    iapply HΦ
    ipureintro; exact hb
  · iintro %ent !> %Φ - HΦ
    wp_method_call
    wp_call
    wp_auto
    icases enabler_wp $$ He with #He
    wp_apply He as %b %hb
    cases b
    · wp_auto
      iapply HΦ
      ileft; ipureintro; rfl
    · wp_auto
      wp_apply zapcore.CheckedEntry.wp_AddCore_nil wp_Get ent _ $$ [] as %ce Hce
      · iframe #
        unfold zapcore.coreWrites
        iexists _
        isplitr
        · ipureintro; rfl
        iintro %ent' %fields %fs %dq %R !> %Φ' Hfs HΦ
        wp_apply wp_Write _ enc ws ent' fields fs dq R $$ [Hfs] as %err ⟨Hfs, Herr⟩
        · iframe; iframe #
          ipureintro; exact Hnn
        iapply HΦ
        iframe
      iapply HΦ
      iright
      iframe
      ipureintro; exact hb rfl

end proof

end EtcdGrove
end Perennial
