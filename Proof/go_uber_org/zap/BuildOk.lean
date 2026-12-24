/-
`zap.New` and its options build a `zapLoggerAt` (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.LoggerAt
public import Spec.go_uber_org.zap.zapcore.jsonEncoder__EncodeEntryLaw
public import Spec.go_uber_org.zap.BuildOk
public import Spec.go_uber_org.zap.Config__Build
public import Spec.go_uber_org.zap.Config__buildEncoder
public import Spec.go_uber_org.zap.Config__openSinks
public import Spec.go_uber_org.zap.zapcore.NewSamplerWithOptionsOk
public import Spec.go_uber_org.zap.zapcore.NewCoreOk
public import Proof.go_uber_org.zap.Init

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

attribute [-instance] pure_wp_slice_for_range

private theorem w64_succ (j : Nat) : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word

theorem zap.Logger.WithOptions.wp_proofBuild (m : Int) (b : Bool) (l : Loc) (s : GoSlice)
    (os : List GoInterface) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zap.loggerBuild m b l ∗ s ↦* os ∗
        zap.optsOk m b os true }}
      (App (Val (l @!! go.GoType.PointerType zap.Logger.ty @!! go!"WithOptions")) (Val #s))
    {{ (l' : Loc), RET #l'; zapLoggerAt m l' }} := by
  wp_start as ⟨Hl, Hs, #Hos⟩
  unfold zap.loggerBuild
  icases Hl with ⟨%v, %m', Hv, #Hco, %hv, #Hst, #He⟩
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  ihave %HnnC := typedPointsto_not_null _ _ _ $$ clone
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  wp_auto
  ihave Hinv : (∃ (j : Nat) (bj : Bool), "i" ∷ i_ptr ↦ W64 j ∗ "Hs" ∷ s ↦* os ∗
      "Hc" ∷ zap.loggerBuild m bj clone_ptr ∗ "#Hrest" ∷ zap.optsOk m bj (os.drop j) true ∗
      "Hopt" ∷ (∃ v : GoInterface, opt_ptr ↦ v) ∗
      "%Hj" ∷ ⌜j ≤ os.length⌝ : IProp GF) $$ [i Hs clone opt]
  · iexists 0, b
    iframe
    isplitl [clone]
    · unfold zap.loggerBuild
      iexists v, m'
      iframe
      iframe #
      ipureintro; exact hv
    rw [List.drop_zero]
    iframe #
    isplitl [opt]
    · iexists _; iexact opt
    ipureintro; omega
  wp_for Hinv
  by_cases hj : j < os.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z s.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, os[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := go_uber_org.zap.Option.ty) s (sint.Z (W64 (j : Int))) os _ x h0)
      $$ [Hs] as Hs
    · iframe; ipureintro; rw [hsj]; exact hx
    icases Hopt with ⟨%v0, opt⟩
    have hdr : os.drop j = x :: os.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons hj]
      congr 1
      exact Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hx)
    rw [hdr]
    simp only [zap.optsOk]
    icases Hrest with ⟨%b1, #Hx, #Hrest'⟩
    iunfold zap.optOk at Hx
    icases Hx with ⟨%oi, %Hoi, #Happly⟩
    subst Hoi
    wp_auto
    wp_apply Happly $$ [Hc] as Hc
    · iexact Hc
    iapply wp_for_post_do
    wp_auto
    iframe
    iexists (j + 1), b1
    rw [w64_succ j]
    have hj1 : j + 1 ≤ os.length := hj
    iframe
    iframe #
    isplitl [opt]
    · iexists _; iexact opt
    ipureintro; exact hj1
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z s.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    iapply wp_fupd
    wp_auto
    have hd : os.drop j = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd]
    simp only [zap.optsOk]
    icases Hrest with %hb
    subst hb
    unfold zap.loggerBuild
    icases Hc with ⟨%w, %m2, Hw, #Hco2, %hw, ⟨%k, #Hst2⟩, #He2⟩
    obtain ⟨h1, h2, h3, h4, h5, ⟨c, h6⟩⟩ := hw
    icases He2 with (%hf | #He2)
    · cases hf
    ipersist Hw
    iStructNamed Hw
    imodintro
    iapply HΦ
    unfold zapLoggerAt zap.loggerW zap.writerOk
    rw [h2, h3, h4, h6]
    isplitr
    · ipureintro; exact HnnC
    imodintro
    isplitl []
    · iexists w.core', m2
      isplitl []
      · iexact core
      isplitl []
      · iexact Hco2
      isplitl []
      · ipureintro; exact h1
      iright
      isplitl []
      · iexists w.errorOutput'
        iframe #
      iexists w.addStack', k
      iframe #
    iframe #
    ipureintro
    exact ⟨h5, c, trivial⟩


theorem zap.ErrorOutput.wp_proofBuild (m : Int) (e : GoInterface) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zapcore.errSinkOk e }}
      (App (Val (@! zap.ErrorOutput)) (Val #e))
    {{ (o : GoInterface), RET #o; ∀ b, zap.optOk m b o true }} := by
  wp_start as #Hsink
  iapply wp_fupd
  wp_auto
  ipersist w
  imodintro
  iapply HΦ
  iintro %b
  unfold zap.optOk
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %l !> %Ψ Hl HΨ
  rw [method_unfold]
  wp_func_lits
  unfold zap.loggerBuild
  icases Hl with ⟨%v, %m', Hv, #Hco, %hv, #Hst, #He⟩
  wp_auto
  iapply HΨ
  iexists _, m'
  iframe Hv
  isimp only
  iframe #
  ipureintro; exact hv

theorem zap.AddCaller.wp_proofBuild (m : Int) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ True }}
      (App (Val (@! zap.AddCaller)) (Val #()))
    {{ (o : GoInterface), RET #o; ∀ b, zap.optOk m b o b }} := by
  wp_start as -
  iapply wp_fupd
  wp_auto
  wp_func_call
  wp_call
  wp_auto
  ipersist enabled
  imodintro
  iapply HΦ
  iintro %b
  unfold zap.optOk
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %l !> %Ψ Hl HΨ
  rw [method_unfold]
  wp_func_lits
  unfold zap.loggerBuild
  icases Hl with ⟨%v, %m', Hv, #Hco, %hv, #Hst, #He⟩
  wp_auto
  iapply HΨ
  iexists _, m'
  iframe Hv
  isimp only
  iframe #
  ipureintro; exact hv

theorem zap.AddStacktrace.wp_proofBuild (m k : Int) (a : GoInterface) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zapcore.enablerOk k a }}
      (App (Val (@! zap.AddStacktrace)) (Val #a))
    {{ (o : GoInterface), RET #o; ∀ b, zap.optOk m b o b }} := by
  wp_start as #Ha
  iapply wp_fupd
  wp_auto
  ipersist lvl
  imodintro
  iapply HΦ
  iintro %b
  unfold zap.optOk
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %l !> %Ψ Hl HΨ
  rw [method_unfold]
  wp_func_lits
  unfold zap.loggerBuild
  icases Hl with ⟨%v, %m', Hv, #Hco, %hv, #Hst, #He⟩
  wp_auto
  iapply HΨ
  iexists _, m'
  iframe Hv
  isimp only
  isplitr
  · iexact Hco
  isplitr
  · ipureintro; exact hv
  isplitr
  · iexists k; iexact Ha
  iexact He

theorem zap.WrapCore.wp_proofBuild (m : Int) (f : GoFunc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ (∀ (m' : Int) (c : GoInterface), {{ zapcore.coreOk m' c }} (App (Val #f) (Val #c)) {{ (c' : GoInterface), RET #c'; zapcore.coreOk m' c' }}) }}
      (App (Val (@! zap.WrapCore)) (Val #f))
    {{ (o : GoInterface), RET #o; ∀ b, zap.optOk m b o b }} := by
  wp_start as #Hf
  iapply wp_fupd
  wp_auto
  ipersist f
  imodintro
  iapply HΦ
  iintro %b
  unfold zap.optOk
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %l !> %Ψ Hl HΨ
  rw [method_unfold]
  wp_func_lits
  unfold zap.loggerBuild
  icases Hl with ⟨%v, %m', Hv, #Hco, %hv, #Hst, #He⟩
  wp_auto
  wp_apply Hf $$ Hco as %c' #Hc'
  try wp_auto
  iapply HΨ
  iexists _, m'
  iframe Hv
  isimp only
  iframe #
  ipureintro; exact hv

/-- `zapcore.Level` as an enabler: `Enabled(l)` is `l >= lvl`. -/
theorem zap.Level_enablerOk (w : w8) :
    ⊢ zapcore.enablerOk (GF := GF) (sint.Z w) (interface.mkOk zap.zapcore.Level.ty #w) := by
  unfold zapcore.enablerOk
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %l !> %Φ - HΦ
  wp_method_call
  wp_call
  wp_auto
  iapply HΦ
  ipureintro
  simp only [decide_eq_true_eq]
  intro h; omega

theorem zap.os_Stderr :
    isPkgInit (PROP := IProp GF) pkg_id.os ⊢
      ∃ f : Loc, typedPointsto (globalAddr os.Stderr) f DFrac.discard := by
  with_unfolding_all exact (isPkgInit_access (PROP := IProp GF) pkg_id.os).trans sep_elim_left

theorem zap.New.wp_proofBuild (m : Int) (core : GoInterface) (s : GoSlice) (os : List GoInterface) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zapcore.coreOk m core ∗ s ↦* os ∗
        zap.optsOk m false os true }}
      (App (App (Val (@! zap.New)) (Val #core)) (Val #s))
    {{ (l : Loc), RET #l; zapLoggerAt m l }} := by
  wp_start as ⟨#Hco, Hs, #Hos⟩
  ihave %Hci : (iprop(⌜∃ ci : GoInterfaceOk, core = GoInterface.ok ci⌝) : IProp GF) $$ []
  · unfold zapcore.coreOk
    icases Hco with ⟨%ci, %hci, -⟩
    ipureintro; exact ⟨ci, hci⟩
  obtain ⟨ci, rfl⟩ := Hci
  ihave #Hos' : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  icases zap.os_Stderr $$ Hos' with ⟨%stderr, #Hstderr⟩
  ihave #Hzc : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.zapcore $$ []
  · iPkgInit
  ihave #Hzci := _root_.Perennial.go_uber_org.zap.zapcore.isInit_access $$ Hzc
  icases Hzci with ⟨⟨%dc, #Hdc⟩, -⟩
  wp_auto
  wp_func_call
  wp_call
  wp_auto
  wp_alloc lws as Hlws
  wp_auto
  wp_apply zap.Logger.WithOptions.wp_proofBuild m false _ s os $$ [«$r0» Hs] as %l' Hl'
  · iframe Hs
    iframe #
    unfold zap.loggerBuild
    iexists _, m
    iframe «$r0»
    isimp only
    isplitr
    · iexact Hco
    isplitr
    · ipureintro
      exact ⟨Int.le_refl _, trivial, trivial, trivial, by simp, dc, trivial⟩
    isplitr
    · iexists _; iapply zap.Level_enablerOk
    ileft; ipureintro; trivial
  iapply HΦ
  iexact Hl'

instance zap.ownInt32_discard_persistent (p : Loc) (v : w32) :
    Persistent (sync.atomic.ownInt32 (GF := GF) p DFrac.discard v) := by
  unfold sync.atomic.ownInt32 sync.atomic.ownInt32Def; infer_instance

/-- An `AtomicLevel` whose level is never changed (etcd's: `zap.NewAtomicLevelAt(level)`). -/
theorem zap.AtomicLevel_enablerOk (wp_Load : sync.atomic.Int32.Load.spec (GF := GF) (hG := hG))
    (p : Loc) (v : w32) :
    isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ sync.atomic.ownInt32 p DFrac.discard v ⊢
      zapcore.enablerOk (GF := GF) (sint.Z (W8 (sint.Z v))) (interface.mkOk zap.AtomicLevel.ty #(zap.AtomicLevel.mk p)) := by
  iintro ⟨#Hat, #Hp⟩
  unfold zapcore.enablerOk
  iexists _
  isplitr
  · ipureintro; rfl
  iintro %l !> %Φ - HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_Load p DFrac.discard $$ [$Hat]
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hcl !>
  iexists v
  iframe Hp
  iintro -
  imod Hcl with -
  imodintro
  try wp_auto
  wp_method_call
  wp_call
  wp_auto
  iapply HΦ
  ipureintro
  simp only [decide_eq_true_eq]
  intro h; omega

/-- The options `zap.Config.buildOptions` gives a production config (etcd's: no `Development`, no
`InitialFields`, a sampler without a hook). -/
theorem zap.Config.buildOptions.wp_proofOk (m : Int) (cfg : zap.Config) (e : GoInterface)
    (sampler : zapcore.NewSamplerWithOptions.specOk (GF := GF) (hG := hG))
    (hdev : cfg.Development' = false) (hfs : cfg.InitialFields' = map.nil)
    (hdc : cfg.DisableCaller' = false) (hds : cfg.DisableStacktrace' = false) (i t : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zapcore.errSinkOk e ∗
        cfg.Sampling' ↦□ (zap.SamplingConfig.mk i t func.nil) }}
      (App (Val (cfg @!! zap.Config.ty @!! go!"buildOptions")) (Val #e))
    {{ (s : GoSlice) (os : List GoInterface), RET #s; s ↦* os ∗ zap.optsOk m false os true }} := by
  wp_start as ⟨#He, #Hsam⟩
  ihave %Hsn := typedPointsto_not_null _ _ _ $$ Hsam
  iapply wp_fupd
  wp_auto
  ipersist cfg
  iStructNamedSuffix cfg "F"
  rw [hdev, hdc, hds, hfs]
  wp_apply zap.ErrorOutput.wp_proofBuild m e $$ [$He] as %o1 #Ho1
  try wp_auto
  wp_apply wp_slice_literal (V := GoInterface) [o1]
  isplitr
  · ipureintro; rfl
  iintro %s1 ⟨Hs, Hcap⟩
  wp_auto
  wp_apply zap.AddCaller.wp_proofBuild m $$ [] as %o2 #Ho2
  · itrivial
  try wp_auto
  wp_apply wp_slice_literal (V := GoInterface) [o2]
  isplitr
  · ipureintro; rfl
  iintro %t2 ⟨Ht, -⟩
  wp_auto
  wp_apply wp_slice_append (V := GoInterface) $$ [$Hs $Hcap $Ht] as %s2 ⟨Hs, Hcap, -⟩
  try wp_auto
  unfold zap.ErrorLevel
  wp_auto
  wp_apply zap.AddStacktrace.wp_proofBuild m (sint.Z (W8 2)) _ $$ [] as %o3 #Ho3
  · iapply zap.Level_enablerOk
  try wp_auto
  wp_apply wp_slice_literal (V := GoInterface) [o3]
  isplitr
  · ipureintro; rfl
  iintro %t3 ⟨Ht, -⟩
  wp_auto
  wp_apply wp_slice_append (V := GoInterface) $$ [$Hs $Hcap $Ht] as %s3 ⟨Hs, Hcap, -⟩
  try wp_auto
  rw [decide_eq_false Hsn]
  wp_auto
  ipersist scfg
  wp_func_lits
  wp_apply zap.WrapCore.wp_proofBuild m _ $$ [] as %o4 #Ho4
  · iintro %m1 %c !> %Ψ #Hc HΨ
    iStructNamedSuffix Hsam "S"
    wp_auto
    wp_apply sampler m1 c $$ [$Hc] as %c' #Hc'
    try wp_auto
    iapply HΨ
    iexact Hc'
  try wp_auto
  wp_apply wp_slice_literal (V := GoInterface) [o4]
  isplitr
  · ipureintro; rfl
  iintro %t4 ⟨Ht, -⟩
  wp_auto
  wp_apply wp_slice_append (V := GoInterface) $$ [$Hs $Hcap $Ht] as %s4 ⟨Hs, Hcap, -⟩
  try wp_auto
  imodintro
  iapply HΦ
  iframe Hs
  simp only [List.nil_append, List.cons_append, zap.optsOk]
  iexists true
  isplitl []
  · iapply Ho1
  iexists true
  isplitl []
  · iapply Ho2
  iexists true
  isplitl []
  · iapply Ho3
  iexists true
  isplitl []
  · iapply Ho4
  ipureintro; rfl

/-- `Config.Build` of etcd's kind of configuration, over its real encoder and sinks. -/
theorem zap.Config.Build.wp_proofJSON
    (wp_NewCore : zapcore.NewCore.specOk (GF := GF) (hG := hG))
    (wp_Load : sync.atomic.Int32.Load.spec (GF := GF) (hG := hG))
    (sampler : zapcore.NewSamplerWithOptions.specOk (GF := GF) (hG := hG))
    (wp_enc : zap.Config.buildEncoder.specJSON (GF := GF) (hG := hG))
    (wp_sinks : zap.Config.openSinks.specStderr (GF := GF) (hG := hG))
    (encodes : zapcore.jsonEncoder.EncodeEntry.law (GF := GF) (hG := hG)) :
    zap.Config.Build.specJSON (GF := GF) (hG := hG) := by
  intro cfg p v i t m dq dq' hdev hfs hdc hds hlv hm hj
  wp_start as ⟨#Henc, Htok, #Hcfg, #Hp, %Hpn, #Hsam, Ho, He⟩
  wp_auto
  ihave #Hso : zap.sinksOk $$ []
  · iapply zap.sinksOk_access $$ Hpkg
  ihave %ht : (iprop(⌜cfg.EncoderConfig'.TimeKey' = go!"" ∨ cfg.EncoderConfig'.EncodeTime' ≠ func.nil⌝) : IProp GF) $$ []
  · unfold zapcore.encCfgOk
    icases Hcfg with ⟨-, (%h | ⟨%h, -⟩), -⟩
    · ipureintro; exact Or.inl h
    · ipureintro; exact Or.inr h
  wp_apply wp_enc cfg hj ht $$ [Htok] as %enc ⟨Htok, #Hje⟩
  · iframe; iframe #; try iPkgInit
  try wp_auto
  wp_apply wp_sinks cfg dq dq' $$ [Ho He] as %ws %es ⟨#Hws, #Hes, Ho, He⟩
  · iframe; try iframe #
  try wp_auto
  have hlp : cfg.Level'.l' = p := by rw [hlv]
  rw [hlp, decide_eq_false Hpn]
  wp_auto
  ihave #Hen : zapcore.enablerOk m (interface.mkOk zap.AtomicLevel.ty #cfg.Level') $$ []
  · rw [hlv]
    iapply zapcore.enablerOk_mono _ _ _ hm
    iapply zap.AtomicLevel_enablerOk wp_Load
    iframe Hp
    iPkgInit
  ihave #Hzc : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.zapcore $$ []
  · iPkgInit
  ihave #Heok := encodes _ enc $$ [$Hzc $Hje $Hcfg]
  wp_apply wp_NewCore m enc ws _ $$ [$Hen $Heok $Hws] as %core #Hcore
  try wp_auto
  wp_apply zap.Config.buildOptions.wp_proofOk m cfg es sampler hdev hfs hdc hds i t $$ [$Hes $Hsam] as %so %os ⟨Hso, #Hos⟩
  try wp_auto
  wp_apply zap.New.wp_proofBuild m core so os $$ [$Hcore $Hso $Hos] as %l #Hl
  try wp_auto
  iapply HΦ
  iframe
  iexact Hl

end proof

end EtcdGrove
end Perennial
