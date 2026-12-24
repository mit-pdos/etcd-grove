/-
Proof of `Spec/go_uber_org/zap/sinkRegistry__newSink.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.sinkRegistry__newSink
public import Spec.go_uber_org.zap.sinkRegistry__newFileSinkFromURL
public import Spec.net.url.Parse
public import Spec.path.filepath.IsAbs
public import Perennial.Proof.sync.Results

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
variable [package_sem : go_uber_org.zap.Assumptions]

theorem zap.stderr_parse : _root_.Perennial.net.url.parseURL go!"stderr" = .ok { path := go!"stderr" } := by
  rfl

theorem zap.sinkRegistry.newSink.wp_proofStderr
    (wp_Parse : _root_.Perennial.net.url.Parse.spec (GF := GF) (hG := hG))
    (wp_IsAbs : filepath.IsAbs.spec (GF := GF) (hG := hG))
    (wp_URL : zap.sinkRegistry.newFileSinkFromURL.specStderr (GF := GF) (hG := hG)) :
    zap.sinkRegistry.newSink.specStderr (GF := GF) (hG := hG) := by
  intro sr
  wp_start as #Hsr
  unfold zap.sinkRegistryOk
  icases Hsr with ⟨%mref, %m, %γ, %Hnn, #Hfac, #Hm, %Hf, #Hmu⟩
  try wp_auto
  wp_apply wp_IsAbs
  try wp_auto
  have hok : _root_.Perennial.net.url.parseOk go!"stderr" := by
    unfold _root_.Perennial.net.url.parseOk; rw [zap.stderr_parse]; rfl
  have hP := wp_Parse _ hok
  rw [zap.stderr_parse] at hP
  simp only [_root_.Perennial.net.url.userAt] at hP
  wp_apply hP as %u %err Hr
  icases Hr with ⟨%Herr, %ul, Hu, %Hul⟩
  subst Herr Hul
  try wp_auto
  unfold zap.schemeFile
  try wp_auto
  wp_apply sync.Mutex.wp_Lock _ _ _ $$ [$Hmu] as ⟨Hlocked, -⟩
  try wp_auto
  wp_apply wp_map_lookup2 $$ [$Hm] as -
  rw [Hf]
  simp only [Option.getD_some, Option.isSome_some, _root_.decide_true]
  try wp_auto
  wp_apply sync.Mutex.wp_Unlock _ _ _ $$ [$Hmu $Hlocked]
  · itrivial
  try wp_auto
  wp_apply wp_URL sr u $$ [Hu] as %s %Hs
  · unfold zap.stderrURL _root_.Perennial.net.url.URLRec.val; iexact Hu
  try wp_auto
  iapply HΦ
  ipureintro; exact Hs

end proof

end EtcdGrove
end Perennial
