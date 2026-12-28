/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdmain/config__parse.lean`: `Parse` sets the flags one by one
(`etcdmain.MainArg_set`), `configFromCmdLine` does the rest. Lean-first (real start-up, 2026-12-24).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdmain.config__parse
public import Spec.go_etcd_io.etcd.server.v3.etcdmain.config__configFromCmdLine
public import Spec.go_etcd_io.etcd.server.v3.etcdmain.config__parseWarningUnaryRequestDuration
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.ArgLaws
public import Spec.flag.FlagSet__Parse
public import Spec.flag.FlagSet__Args
public import Spec.go_etcd_io.etcd.pkg.v3.flags.FlagToEnv
public import Spec.os.Getenv

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

private theorem applyArgs_warning (args : List etcdmain.MainArg) (s : etcdmain.MainSt) :
    (etcdmain.applyArgs s args).cfg.WarningUnaryRequestDuration' = s.cfg.WarningUnaryRequestDuration' := by
  induction args generalizing s with
  | nil => rfl
  | cons a args ih =>
    refine (ih (a.apply s)).trans ?_
    cases a <;> rfl

private theorem applyArgs_succ (args : List etcdmain.MainArg) (s : etcdmain.MainSt) (i : Nat) (a : etcdmain.MainArg)
    (h : args[i]? = some a) : etcdmain.applyArgs s (args.take (i + 1)) = a.apply (etcdmain.applyArgs s (args.take i)) := by
  unfold etcdmain.applyArgs
  rw [List.take_add_one, h, List.foldl_append]; rfl

theorem etcdmain.config.parse.wp_proof
    (P : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config → IProp GF)
    (wp_Parse : flag.FlagSet.Parse.spec (GF := GF) (hG := hG))
    (wp_Args : flag.FlagSet.Args.spec (GF := GF) (hG := hG))
    (wp_BoolSet : flag.boolValue.Set.spec (GF := GF) (hG := hG))
    (wp_StringSet : flag.stringValue.Set.spec (GF := GF) (hG := hG))
    (wp_UintSet : flag.uintValue.Set.spec (GF := GF) (hG := hG))
    (wp_Uint64Set : flag.uint64Value.Set.spec (GF := GF) (hG := hG))
    (wp_Int64Set : flag.int64Value.Set.spec (GF := GF) (hG := hG))
    (wp_DurationSet : flag.durationValue.Set.spec (GF := GF) (hG := hG))
    (wp_URLsSet : flags.UniqueURLs.Set.spec (GF := GF) (hG := hG))
    (wp_SelSet : flags.SelectiveStringValue.Set.spec (GF := GF) (hG := hG))
    (wp_GateSet : featuregate.featureGate.Set.spec (GF := GF) (hG := hG))
    (wp_FlagToEnv : flags.FlagToEnv.spec (GF := GF) (hG := hG))
    (wp_Getenv : os.Getenv.spec (GF := GF) (hG := hG))
    (wp_configFromCmdLine : etcdmain.config.configFromCmdLine.spec (GF := GF) (hG := hG) P)
    (wp_parseWarning : etcdmain.config.parseWarningUnaryRequestDuration.spec (GF := GF) (hG := hG)) :
    etcdmain.config.parse.spec (GF := GF) (hG := hG) P := by
  intro _S _ok _hX p f l m r0 lvl arguments args g σ0 hargs hs hver henv hP
  wp_start as ⟨#Hv, #Hmv, #HRT, Hown, Hcmd, #Hsl⟩
  ihave #Hpflag : isPkgInit (PROP := IProp GF) pkg_id.flag $$ []
  · iframe #
  ihave #Hpflags : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags $$ []
  · iframe #
  ihave #Hpfg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate $$ []
  · iframe #
  iunfold etcdmain.ownCmd at Hcmd
  iNamed Hcmd
  iunfold etcdmain.ownMainRest at Hrest
  iNamed Hrest
  iunfold flag.flagsBound at Hflags
  icases Hflags with ⟨%st, Hfs, %hst⟩
  wp_auto
  wp_apply wp_Parse f st arguments (args.map (·.pair)) []
    (fun i => etcdmain.ownMainSt p r0.gate l m (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) (args.take i)))
    (by intro s h; simp at h) $$ [Hfs Hst] as ⟨Hfs, Hst⟩
  · iframe Hfs
    isplitl []
    · rw [List.append_nil, List.map_map, show ((fun a : GoString × GoString => flag.argText a.1 a.2) ∘ fun x : etcdmain.MainArg => x.pair) = (fun a => flag.argText a.name a.text) from rfl]
      iexact Hsl
    isplitl []
    · unfold flag.valueSets
      iintro !> %i %a %ha
      rw [List.getElem?_map, Option.map_eq_some_iff] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      ihave ⟨%v, %hv, #Hset⟩ := etcdmain.MainArg_set wp_BoolSet wp_StringSet wp_UintSet wp_Uint64Set wp_Int64Set wp_DurationSet
        wp_URLsSet wp_SelSet wp_GateSet p r0 l m (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) (args.take i))
        (etcdmain.gatesKnown_args _ (by intro k h; simp [etcdmain.mainSt0] at h) fun a ha => hargs a (List.mem_of_mem_take ha)) b
        (hargs b (List.mem_of_getElem? hb)) $$ []
      · iframe #
      obtain ⟨fl, hfl, hn, hvl⟩ := flag.flagsBound_mem hst.1 hv
      iexists fl
      isplitr
      · ipureintro
        refine ⟨hfl, hn, ?_⟩
        cases b <;> exact List.cons_ne_nil _ _
      · simp only []
        rw [hvl, applyArgs_succ args _ i b hb, show b.pair.snd = b.text from rfl]
        iexact Hset
    · rw [show etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) (args.take 0) = etcdmain.mainSt0 r0 lvl from rfl]
      iexact Hst
  rw [List.length_map, List.take_length]
  try wp_auto
  wp_apply wp_Args $$ [Hfs] as %asl ⟨Hfs, #Hasl⟩
  · iframe Hfs
  ihave %Hal := ownSlice_len $$ Hasl
  have hal : asl.len = W64 0 := by have := Hal.1; simp only [List.length_nil] at this; word
  rw [hal]
  wp_auto
  -- no configuration file
  have hcf : go!"config-file" ∉ args.map (·.name) := by
    intro h
    obtain ⟨a, -, ha⟩ := List.mem_map.1 h
    cases a <;> (simp only [etcdmain.MainArg.name] at ha; exact absurd ha (by decide))
  have hmem : go!"config-file" ∈ etcdmain.mainNames := by decide +kernel
  wp_apply wp_FlagToEnv go!"ETCD" go!"config-file" (etcdmain.mainNames_env _ hmem)
  wp_apply wp_Getenv
  rw [henv _ hmem hcf]
  wp_auto
  have hw : (args.map (·.pair)).map Prod.fst = args.map (·.name) := by rw [List.map_map]; rfl
  ihave Hcmd : etcdmain.ownCmd p f l m r0 (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) args) (args.map (·.name)) $$
      [Hst Hcf HconfigFile HprintVersion Hfallback HflagsSet HloggerMu Hfs]
  · unfold etcdmain.ownCmd etcdmain.ownMainRest flag.flagsBound named
    iframe
    iframe #
    isplitl
    · ipureintro
      refine ⟨hst.1, ?_, rfl⟩
      simp only [flag.FlagSetSt.setAll, hw, hst.2.1, List.nil_append]
    · ipureintro; exact Hign
  wp_apply wp_configFromCmdLine p f l m r0 _ _ g σ0 hs hver henv hP $$ [Hown Hcmd]
    as %r %c' ⟨%hk, Hec, #Hlg, Hmu, #Hlgd, Hparsed, #Hgate, Hset, Hown⟩
  · iframe Hown Hcmd; iframe #
  try wp_auto
  have hwd : c'.WarningUnaryRequestDuration' = W64 300000000 := by
    have h := hk.2
    unfold embed.sameButLogging at h
    rw [h]
    exact applyArgs_warning args _
  wp_apply wp_parseWarning p c' (by rw [hwd]; show (W64 300000000 : w64) ≠ W64 0; decide) $$ Hec as Hec
  try wp_auto
  iapply HΦ $$ %r %c'
  iframe
  iframe #
  ipureintro; exact hk

end proof

end EtcdGrove
end Perennial
