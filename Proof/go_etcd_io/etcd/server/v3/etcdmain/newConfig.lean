/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdmain/newConfig.lean`. The registrations of `etcdmain`'s own flags follow
embed's (`Proof/flag/Bound.lean`); the loop over the ignored names fills in the values' locations one by one.
`fmt.SprintfStrs.spec` (the usage text of `--discovery-fallback`) is a hypothesis. Lean-first (real start-up, 2026-12-24).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdmain.newConfig
public import Spec.go_etcd_io.etcd.server.v3.embed.NewConfig
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__AddFlags
public import Proof.go_etcd_io.etcd.pkg.v3.flags.ValueLaws
public import Spec.go_etcd_io.etcd.pkg.v3.flags.NewSelectiveStringValue
public import Spec.go_etcd_io.etcd.pkg.v3.flags.SelectiveStringValue__Valids
public import Spec.flag.NewFlagSet
public import Spec.fmt.SprintfStrs
public import Proof.google_golang_org.grpc.mem.SliceLoop

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode map

namespace etcdmain

private theorem take_set_zip {α β γ : Type} (A B : List γ) (f : α → β → γ) (ns : List α) (qs : List β) (i : Nat) (q : β)
    (n : Nat) (hn : A.length + B.length = n) :
    (A ++ (B ++ List.zipWith f ns (qs.set i q))).take (n + i) = (A ++ (B ++ List.zipWith f ns qs)).take (n + i) := by
  subst hn
  rw [Nat.add_assoc, List.take_length_add_append, List.take_length_add_append, List.take_length_add_append,
    List.take_length_add_append, List.take_zipWith, List.take_zipWith, List.take_set_of_le (Nat.le_refl i)]

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
set_option linter.unusedSectionVars false

/-- The bindings with the first `111 + i` made do not depend on the values of the ignored names after the `i`-th. -/
private theorem mainBindings_take (p : Loc)
    (r : embed.CfgRefs) (l : embed.FlagLocs) (cs fb : Loc) (ig : List Loc) (i : Nat) (q : Loc) :
    (mainBindings p r l ⟨cs, fb, ig.set i q⟩).take (111 + i) = (mainBindings p r l ⟨cs, fb, ig⟩).take (111 + i) :=
  take_set_zip _ _ _ _ _ _ _ 111 rfl

private theorem mainBindings_get (p : Loc)
    (r : embed.CfgRefs) (l : embed.FlagLocs) (m : MainLocs) (i : Nat) (n : GoString) (q : Loc) (hn : ignoredNames[i]? = some n)
    (hm : m.ignored[i]? = some q) :
    (mainBindings p r l m)[111 + i]? =
      some (n, flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.IgnoredFlag.ty q) := by
  unfold mainBindings
  have h7 : (embed.flagBindings (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p) r.secure r.auth r.gate l).length = 107 := rfl
  rw [List.getElem?_append_right (by rw [h7]; omega), h7, show 111 + i - 107 = 4 + i by omega,
    List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  simp only [List.length_cons, List.length_nil]
  rw [show 4 + i - (0 + 1 + 1 + 1 + 1) = i by omega, List.getElem?_zipWith, hn, hm]

theorem mainBindings_names (p : Loc)
    (r : embed.CfgRefs) (l : embed.FlagLocs) (m : MainLocs) (hm : m.ignored.length = ignoredNames.length) :
    (mainBindings p r l m).map Prod.fst = mainNames := by
  unfold mainBindings mainNames
  rw [List.map_append, embed.flagBindings_names, List.map_append, List.map_zipWith]
  congr 2
  apply List.ext_getElem
  · simp [hm]
  · intro i h1 h2
    simp

end

end etcdmain

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

private theorem idAcc (P : IProp GF) : P ⊢ P ∗ (P -∗ P) := by
  iintro H; iframe H; iintro H; iexact H

attribute [-instance] pure_wp_slice_for_range

set_option maxRecDepth 20000 in
theorem etcdmain.newConfig.wp_proof
    (wp_NewConfig : embed.NewConfig.spec (GF := GF) (hG := hG))
    (wp_AddFlags : embed.Config.AddFlags.spec (GF := GF) (hG := hG))
    (wp_NewFlagSet : flag.NewFlagSet.spec (GF := GF) (hG := hG))
    (wp_StringVar : flag.FlagSet.StringVar.spec (GF := GF) (hG := hG))
    (wp_BoolVar : flag.FlagSet.BoolVar.spec (GF := GF) (hG := hG))
    (wp_Var : flag.FlagSet.Var.spec (GF := GF) (hG := hG))
    (wp_NewSelective : flags.NewSelectiveStringValue.spec (GF := GF) (hG := hG))
    (wp_Valids : flags.SelectiveStringValue.Valids.spec (GF := GF) (hG := hG))
    (wp_SelString : flags.SelectiveStringValue.String.spec (GF := GF) (hG := hG))
    (wp_IgnString : flags.IgnoredFlag.String.spec (GF := GF) (hG := hG))
    (wp_IgnBool : flags.IgnoredFlag.IsBoolFlag.spec (GF := GF) (hG := hG))
    (wp_Sprintf : fmt.SprintfStrs.spec (GF := GF) (hG := hG)) :
    etcdmain.newConfig.spec (GF := GF) (hG := hG) := by
  intro lvl
  wp_start as ⟨#Hv, #Hmv, #Hlvl, #Hfmt, HRT⟩
  ihave #Hpflag : isPkgInit (PROP := IProp GF) pkg_id.flag $$ []
  · iframe #
  ihave #Hpflags : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags $$ []
  · iframe #
  ihave #Hmv2 := Hmv
  iunfold etcdmain.varsInit at Hmv2
  icases Hmv2 with ⟨⟨%isl, #Hig, #Higs⟩, #Hfe, #Hfp⟩
  wp_auto
  wp_apply wp_NewConfig lvl as %p0 %r ⟨Hp0, -, -, -, -, -, HflagsSet, HloggerMu, %hgn, Hgate, Hdisc⟩
  · iframe #
  obtain ⟨c, hc⟩ : ∃ c, c = embed.defaultCfg r lvl := ⟨_, rfl⟩
  rw [← hc]
  ihave ⟨«$r0», %hpnn⟩ := typedPointsto_not_null_dup _ _ _ $$ «$r0»
  wp_apply wp_NewFlagSet as %fs HF
  wp_apply wp_slice_literal (V := GoString) [go!"new", go!"existing"]
  isplitr
  · ipureintro; rfl
  iintro %sl1 ⟨Hsl1, -⟩
  wp_auto
  wp_apply wp_NewSelective _ _ go!"new" [go!"existing"] $$ [Hsl1] as %cs ⟨-, Hcs⟩
  · iframe #; iexact Hsl1
  wp_apply wp_slice_literal (V := GoString) [go!"exit", go!"proxy"]
  isplitr
  · ipureintro; rfl
  iintro %sl2 ⟨Hsl2, -⟩
  wp_auto
  wp_apply wp_NewSelective _ _ go!"exit" [go!"proxy"] $$ [Hsl2] as %fb ⟨-, Hfb⟩
  · iframe #; iexact Hsl2
  iStructNamed «$r0»
  ihave ⟨%u, Hu, HF⟩ := flag.ownFlagSet_usage fs {} $$ HF
  wp_auto
  ihave HF := HF $$ Hu
  ihave HF := flag.flagsBound_new fs $$ HF
  iunfold ownFeatureGate at Hgate
  icases Hgate with ⟨-, Hgate, #Hgenv, #Hglaw⟩
  ihave Hgate := (featuregate.ownGateAt_false r.gate serverGateKnown ∅).2 $$ Hgate
  rw [hc]
  wp_apply wp_AddFlags _ fs r lvl $$ [HF ec Hdisc HRT Hgate] as %l ⟨HF, HV, ec, Hdisc, HRT, Hgate⟩
  · iframe HF ec Hdisc HRT Hgate; iframe #
  obtain ⟨p, hp⟩ : ∃ q, q = «$r0_ptr» := ⟨_, rfl⟩
  rw [← hp]
  let B (ig : List Loc) := etcdmain.mainBindings p r l ⟨cs, fb, ig⟩
  have hB : ∀ ig, ig.length = etcdmain.ignoredNames.length → flag.bindingsOk ((B ig).map Prod.fst) := fun ig h => by
    rw [etcdmain.mainBindings_names p r l ⟨cs, fb, ig⟩ h]; exact etcdmain.mainNames_ok
  obtain ⟨ig, hig⟩ : ∃ ig : List Loc, ig.length = etcdmain.ignoredNames.length := ⟨List.replicate etcdmain.ignoredNames.length null, by simp⟩
  ihave HF : flag.flagsBound fs ((B ig).take 107) [] $$ [HF]
  · rw [show (B ig).take 107 = embed.flagBindings (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p) r.secure r.auth r.gate l from rfl]
    iexact HF
  wp_apply flag.wp_StringVar_bound wp_StringVar (B ig) (hB _ hig) fs 107 [] _ go!"config-file" _ _ _ _ rfl rfl (idAcc _) $$ [HF configFile] as ⟨HF, configFile⟩
  · iframe HF configFile
  ihave #Hok := flags.SelectiveStringValue_ok fb
  ihave #Hstr := flags.SelectiveStringValue_string wp_SelString fb [go!"exit", go!"proxy"] go!"exit" $$ Hpflags
  wp_apply wp_Valids fb _ [go!"exit", go!"proxy"] _ (flags.sortedSet_self (by decide)) (by decide) $$ [Hfb] as %vs ⟨Hvs, Hfb⟩
  · iframe Hfb
  wp_apply wp_slice_literal (V := GoInterface) [interface.ok (interface.mk (go.GoType.SliceType go.string) #vs)]
  isplitr
  · ipureintro; rfl
  iintro %sl3 ⟨Hsl3, -⟩
  wp_auto
  have hS := wp_Sprintf go!"Valid values include "
  rw [show go!"Valid values include " ++ go!"%q" = go!"Valid values include %q" from rfl] at hS
  wp_apply hS _ vs _ _ _ (by decide) $$ [Hsl3 Hvs] as %usage -
  · iframe Hsl3 Hvs
  wp_apply flag.wp_Var_bound wp_Var (B ig) (hB _ hig) fs 108 [] (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.SelectiveStringValue.ty fb) go!"discovery-fallback" _ _ _ rfl $$ [HF Hfb] as ⟨HF, Hfb⟩
  · iframe HF Hfb; iframe #
  iclear Hok Hstr
  wp_auto
  ihave #Hok := flags.SelectiveStringValue_ok cs
  ihave #Hstr := flags.SelectiveStringValue_string wp_SelString cs [go!"new", go!"existing"] go!"new" $$ Hpflags
  wp_apply flag.wp_Var_bound wp_Var (B ig) (hB _ hig) fs 109 [] (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.SelectiveStringValue.ty cs) go!"initial-cluster-state" _ _ _ rfl $$ [HF Hcs] as ⟨HF, Hcs⟩
  · iframe HF Hcs; iframe #
  iclear Hok Hstr
  wp_apply flag.wp_BoolVar_bound wp_BoolVar (B ig) (hB _ hig) fs 110 [] _ go!"version" _ _ _ _ rfl rfl (idAcc _) $$ [HF printVersion] as ⟨HF, printVersion⟩
  · iframe HF printVersion
  wp_apply (grpc.mem.wp_slice_range_ro (V := GoString) _ isl etcdmain.ignoredNames DFrac.discard _
    (fun i => iprop(∃ (ig : List Loc) (v : GoString), f_ptr ↦ v ∗ fs_ptr ↦ fs ∗ ⌜ig.length = etcdmain.ignoredNames.length⌝ ∗
      flag.flagsBound fs ((B ig).take (111 + i)) []))) $$ Higs [f fs HF]
  · iexists ig, _
    iframe
    ipureintro; exact hig
  · imodintro
    iintro %i %n %hn ⟨%ig1, %v, f, fs, %h1, HF⟩ -
    wp_auto
    wp_alloc q as Hq
    wp_auto
    have hi : i < etcdmain.ignoredNames.length := (List.getElem?_eq_some_iff.1 hn).1
    rw [show (B ig1).take (111 + i) = (B (ig1.set i q)).take (111 + i) from (etcdmain.mainBindings_take p r l cs fb ig1 i q).symm]
    ihave #Hok := flags.IgnoredFlag_ok wp_IgnBool q $$ Hpflags
    ihave #Hstr := flags.IgnoredFlag_string wp_IgnString q $$ Hpflags
    wp_apply flag.wp_Var_bound wp_Var (B (ig1.set i q)) (hB _ (by rw [List.length_set]; exact h1)) fs (111 + i) []
      (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.IgnoredFlag.ty q) n _ _ iprop(True)
      (etcdmain.mainBindings_get p r l _ i n q hn (by simp [h1, hi])) $$ [HF] as ⟨HF, -⟩
    · iframe HF; iframe #
    try wp_auto
    isplitr
    · ipureintro; rfl
    iframe Higs
    iexists (ig1.set i q), n
    iframe
    ipureintro; rw [List.length_set]; exact h1
  iintro ⟨%ig1, %v, f, fs, %h1, HF⟩ -
  wp_auto
  iapply HΦ $$ %p %fs %l %(⟨cs, fb, ig1⟩ : etcdmain.MainLocs) %r
  iframe Hdisc HRT Hglaw
  unfold etcdmain.ownCmd etcdmain.ownMainSt etcdmain.ownMainRest named
  rw [show (B ig1).take (111 + etcdmain.ignoredNames.length) = B ig1 from List.take_of_length_le (by
    have h2 : (B ig1).map Prod.fst = etcdmain.mainNames := by
      rw [etcdmain.mainBindings_names p r l ⟨cs, fb, ig1⟩ h1]
    have := congrArg List.length h2
    rw [List.length_map] at this
    rw [this]; exact Nat.le_of_eq rfl)]
  simp only [etcdmain.mainSt0]
  iframe
  iframe #
  ipureintro; exact h1

end proof

end EtcdGrove
end Perennial
