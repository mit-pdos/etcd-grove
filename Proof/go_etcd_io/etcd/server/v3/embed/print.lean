/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/print.lean`. (p2-su-start, 2026-12-25) Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.print
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__getAdvertisePeerURLs
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__getListenPeerURLs
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__getAdvertiseClientURLs
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__getListenClientURLs
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__getMetricsURLs
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLsMap__String
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLsMap__StringNil
public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__String
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__MemberDir
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Strings
public import Spec.go_uber_org.zap.Bool
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.Uint
public import Spec.go_uber_org.zap.Uint32
public import Spec.go_uber_org.zap.Uint64
public import Spec.go_uber_org.zap.Duration
public import Spec.go_uber_org.zap.Logger__Info
public import Perennial.Spec.runtime.Version
public import Perennial.Spec.time.Duration__String
public import Perennial.Spec.sort.Strings
public import Perennial.Spec.strings.Join
public import Perennial.Spec.fmt.Sprintf
public import Proof.fmt.OutLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

open _root_.Perennial.fmt in
/-- A `time.Duration` is an argument `fmt` formats by its `String()`. -/
private theorem isArg_duration (hDur : _root_.Perennial.time.Duration.String.spec (GF := GF) (hG := hG)) (x : time.Duration) :
    ⊢ isArg (GF := GF) (interface.mkOk time.Duration.ty #x) (.method fun _ => True) := by
  have h1 := (go.MethodSetIs.method_set_is (t := time.Duration.ty) go!"Format")
  have h2 := (go.MethodSetIs.method_set_is (t := time.Duration.ty) go!"Error")
  have h3 := (go.MethodSetIs.method_set_is (t := time.Duration.ty) go!"String")
  have h4 := (go.MethodSetIs.method_set_is (t := time.Duration.ty) go!"CanInterface")
  simp (config := { decide := true }) only [go.methodSetLookup, reduceIte] at h1 h2 h3 h4
  iapply (EtcdGrove.fmt.isArg_stringer ⟨time.Duration.ty, #x⟩ (by simpa using h1)
    (by simpa using h2) (by simpa [noArgStringSig] using h3) (by simpa using h4))
  unfold stringMethodSpec
  imodintro
  iintro %Φ HΦ
  wp_apply hDur x
  iapply HΦ

/-- `fmt.Sprintf("%v", d)` of a duration: some string. -/
private theorem wp_sprintDuration (hSprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (hDur : _root_.Perennial.time.Duration.String.spec (GF := GF) (hG := hG)) (sl : GoSlice) (x : time.Duration) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ sl ↦* [interface.mkOk time.Duration.ty #x] }}
      (App (App (Val (@! _root_.Perennial.fmt.Sprintf)) (Val #(go!"%v" : GoString))) (Val #sl))
    {{ (s : GoString), RET #s; True }} := by
  iintro %Φ ⟨#Hfmt, Hsl⟩ HΦ
  wp_apply hSprintf go!"%v" [.dir none _root_.Perennial.fmt.verb_v] _ _ [.method fun _ => True] (DFrac.own 1) (by fmt_encode) (by fmt_fits)
    $$ [$Hfmt $Hsl] as %str ⟨-, -⟩
  · iapply BigSepL2.bigSepL2_cons.2
    isplitr
    · iapply isArg_duration hDur
    iapply BigSepL2.bigSepL2_nil.2
    iempintro
  iapply HΦ
  itrivial

/-- A URL parsed from a plain peer URL is plain. -/
private theorem parsed_plain {s : GoString} {u : _root_.Perennial.net.url.URL} (h : types.parsedPeerURL s u) : http.urlRootPlain u := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hh, -⟩ := h
  obtain ⟨hne, hb⟩ := types.plainHostPort_noEscape _ hh
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hne, hb⟩

attribute [-instance] _root_.Perennial.go_etcd_io.etcd.client.v3.SecureConfig.SecureConfig_access_store_InsecureTransport _root_.Perennial.go_etcd_io.etcd.client.v3.SecureConfig.SecureConfig_access_store_InsecureSkipVerify _root_.Perennial.go_etcd_io.etcd.client.v3.SecureConfig.SecureConfig_access_store_Cert _root_.Perennial.go_etcd_io.etcd.client.v3.SecureConfig.SecureConfig_access_store_Key _root_.Perennial.go_etcd_io.etcd.client.v3.SecureConfig.SecureConfig_access_store_Cacert _root_.Perennial.go_etcd_io.etcd.client.v3.AuthConfig.AuthConfig_access_store_Username

set_option maxRecDepth 20000 in
theorem embed.print.wp_proof
    (wp_GOMAXPROCS : runtime.GOMAXPROCS.law (GF := GF) (hG := hG))
    (wp_NumCPU : runtime.NumCPU.law (GF := GF) (hG := hG))
    (wp_Version : _root_.Perennial.runtime.Version.spec (GF := GF) (hG := hG))
    (wp_DurString : _root_.Perennial.time.Duration.String.spec (GF := GF) (hG := hG))
    (wp_Sort : _root_.Perennial.sort.Strings.spec (GF := GF) (hG := hG))
    (wp_Join : _root_.Perennial.strings.Join.spec (GF := GF) (hG := hG))
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (wp_advPeer : embed.Config.getAdvertisePeerURLs.spec (GF := GF) (hG := hG))
    (wp_lisPeer : embed.Config.getListenPeerURLs.spec (GF := GF) (hG := hG))
    (wp_advClient : embed.Config.getAdvertiseClientURLs.spec (GF := GF) (hG := hG))
    (wp_lisClient : embed.Config.getListenClientURLs.spec (GF := GF) (hG := hG))
    (wp_metrics : embed.Config.getMetricsURLs.spec (GF := GF) (hG := hG))
    (wp_MapString : types.URLsMap.String.spec (GF := GF) (hG := hG))
    (wp_MapNil : types.URLsMap.String.specNil (GF := GF) (hG := hG))
    (wp_Gate : featuregate.featureGate.String.spec (GF := GF) (hG := hG))
    (wp_MemberDir : config.ServerConfig.MemberDir.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (wp_Bool : zap.Bool.spec (GF := GF) (hG := hG))
    (wp_Int : zap.Int'.spec (GF := GF) (hG := hG))
    (wp_Int64 : zap.Int64.spec (GF := GF) (hG := hG))
    (wp_Uint : zap.Uint.spec (GF := GF) (hG := hG))
    (wp_Uint32 : zap.Uint32.spec (GF := GF) (hG := hG))
    (wp_Uint64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (wp_Duration : zap.Duration.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    embed.print.spec (GF := GF) (hG := hG) := by
  intro lg c sc mi im us es g K E hdisc hdir hgate hgl hfits
  wp_start as ⟨#Hlg, #Hrefs, #Hgate, #Hic⟩
  iunfold embed.isCfgRefs at Hrefs
  rw [← hdisc]
  simp only [named]
  icases Hrefs with ⟨%Hplain, Hlp, Hlc, Hlm, Hap, Hac, Hep, ⟨%MC, Hcors, %hcors⟩, ⟨%MH, Hhosts, %hhosts⟩, ⟨%sec, Hsec⟩, ⟨%au, Hau⟩⟩
  wp_auto
  wp_apply wp_map_len $$ Hcors as -
  wp_apply wp_slice_make3 (V := GoString) (W64 0) (W64 (GMap.size MC)) (by have := hcors; exact ⟨by decide, by word⟩) as %cors0 ⟨Hsl, Hcap, -⟩
  ihave Hcap := ownSliceCapZero_ownSliceCap _ $$ Hcap
  try wp_auto
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply (wp_map_for_range (K := GoString) (V := Unit) (fun keys i => iprop(∃ (ps : GoSlice) (xs : List GoString) (nm : GoString),
      ⌜0 ≤ i ∧ xs.length = i.toNat⌝ ∗ cors_ptr ↦ ps ∗ ps ↦* xs ∗ ownSliceCap GoString ps (DFrac.own 1) ∗ v_ptr ↦ nm)) _ _ _ _ MC DFrac.discard) $$ Hcors
  iintro %keys ⟨%_, %Hklen, %_⟩
  isplitl [cors Hsl Hcap v]
  · iexists cors0, [], _
    iframe cors Hcap v
    isplitr
    · ipureintro; simp
    rw [List.replicate_zero]
    iexact Hsl
  isplitr
  · imodintro
    iintro %i %key %vv ⟨%Hkey, %Hvv⟩ ⟨%ps, %xs, %nm, %hi, cors, Hps, Hcap, v⟩
    wp_auto
    wp_apply wp_slice_literal (V := GoString) [key]
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    wp_apply wp_slice_append (V := GoString) _ _ _ _ _ $$ [$Hps $Hcap $Hsl1] as %ps3 ⟨Hps, Hcap, -⟩
    try wp_auto
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists ps3, xs ++ [key], key
    iframe
    ipureintro
    refine ⟨by omega, ?_⟩
    rw [List.length_append, hi.2]; simp only [List.length_singleton]; omega
  iintro ⟨%ps, %xs, %nm, %hi, cors, Hps, -, v⟩ -
  try wp_auto
  wp_apply wp_Sort ps xs $$ [Hps] as %xs' ⟨Hps, -, -⟩
  · iframe Hps
    ipureintro; have := hi.2; omega
  try wp_auto
  wp_apply wp_map_len $$ Hhosts as -
  wp_apply wp_slice_make3 (V := GoString) (W64 0) (W64 (GMap.size MH)) (by have := hhosts; exact ⟨by decide, by word⟩) as %hss0 ⟨Hsl, Hcap, -⟩
  ihave Hcap := ownSliceCapZero_ownSliceCap _ $$ Hcap
  try wp_auto
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply (wp_map_for_range (K := GoString) (V := Unit) (fun keys i => iprop(∃ (ps : GoSlice) (xs : List GoString) (nm : GoString),
      ⌜0 ≤ i ∧ xs.length = i.toNat⌝ ∗ hss_ptr ↦ ps ∗ ps ↦* xs ∗ ownSliceCap GoString ps (DFrac.own 1) ∗ v_ptr ↦ nm)) _ _ _ _ MH DFrac.discard) $$ Hhosts
  iintro %keys ⟨%_, %Hklen, %_⟩
  isplitl [hss Hsl Hcap v]
  · iexists hss0, [], _
    iframe hss Hcap v
    isplitr
    · ipureintro; simp
    rw [List.replicate_zero]
    iexact Hsl
  isplitr
  · imodintro
    iintro %i %key %vv ⟨%Hkey, %Hvv⟩ ⟨%ps, %xs, %nm, %hi, hss, Hps, Hcap, v⟩
    wp_auto
    wp_apply wp_slice_literal (V := GoString) [key]
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    wp_apply wp_slice_append (V := GoString) _ _ _ _ _ $$ [$Hps $Hcap $Hsl1] as %ps3 ⟨Hps, Hcap, -⟩
    try wp_auto
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists ps3, xs ++ [key], key
    iframe
    ipureintro
    refine ⟨by omega, ?_⟩
    rw [List.length_append, hi.2]; simp only [List.length_singleton]; omega
  iintro ⟨%ps, %xs, %nm, %hi, hss, Hps, -, v⟩ -
  try wp_auto
  wp_apply wp_Sort ps xs $$ [Hps] as %xs' ⟨Hps, -, -⟩
  · iframe Hps
    ipureintro; have := hi.2; omega
  try wp_auto
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun w => iprop(⌜w = executeVal⌝ ∗ ∃ q : w64, quota_ptr ↦ q)) $$ [quota]
  · by_cases hq : c.QuotaBackendBytes' = W64 0
    · rw [decide_eq_true hq]
      wp_auto
      isplitr
      · ipureintro; rfl
      iexists _; iexact quota
    · rw [decide_eq_false hq]
      wp_auto
      isplitr
      · ipureintro; rfl
      iexists _; iexact quota
  iintro %w ⟨%hw, %q, quota⟩
  subst hw
  ihave #Hver : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version $$ []
  · iPkgInit
  ihave #Hvi : iprop(globalAddr go_etcd_io.etcd.api.v3.version.Version ↦□ go!"3.8.0-alpha.0" ∗
      (∃ o6 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_6 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 6) o6) ∗
      globalAddr go_etcd_io.etcd.api.v3.version.MinClusterVersion ↦□ go!"3.0.0" ∗
      (∃ o7 o8 : GoString,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_7 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 7) o7 ∗ globalAddr go_etcd_io.etcd.api.v3.version.V3_8 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 8) o8) ∗
      (∃ o5 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_5 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 5) o5) ∗
      (∃ av : GoString, globalAddr go_etcd_io.etcd.api.v3.version.APIVersion ↦□ av) ∗
      (∃ gs : GoString, globalAddr go_etcd_io.etcd.api.v3.version.GitSHA ↦□ gs)) $$ []
  · iapply isPkgInit_access $$ Hver
  icases Hvi with ⟨#Hv, -, -, -, -, -, ⟨%sha, #Hsha⟩⟩
  wp_auto
  wp_apply wp_String as %f0 -
  try wp_auto
  wp_apply wp_String as %f1 -
  try wp_auto
  wp_apply wp_Version $$ []
  · itrivial
  try wp_auto
  wp_apply wp_String as %f2 -
  try wp_auto
  wp_apply wp_String as %f3 -
  try wp_auto
  wp_apply wp_String as %f4 -
  try wp_auto
  wp_apply wp_GOMAXPROCS as %gmp -
  try wp_auto
  wp_apply wp_Int as %f5 -
  try wp_auto
  wp_apply wp_NumCPU as %ncpu -
  try wp_auto
  wp_apply wp_Int as %f6 -
  try wp_auto
  wp_apply wp_Bool as %f7 -
  try wp_auto
  wp_apply wp_String as %f8 -
  try wp_auto
  wp_apply wp_String as %f9 -
  try wp_auto
  wp_apply wp_String as %f10 -
  try wp_auto
  wp_apply wp_String as %f11 -
  try wp_auto
  have accD : ∀ (x : go_etcd_io.etcd.server.v3.config.ServerConfig), (sc_ptr ↦ x : IProp GF) ⊢
      structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"DataDir" sc_ptr ↦ x.DataDir' ∗
        (structFieldRef go_etcd_io.etcd.server.v3.config.ServerConfig go!"DataDir" sc_ptr ↦ x.DataDir' -∗ sc_ptr ↦ x) := fun x => Access.access
  icases accD sc $$ sc with ⟨HD, Hback⟩
  wp_apply wp_MemberDir sc_ptr (DFrac.own 1) _ hdir $$ [HD] as HD
  · iframe HD; try iPkgInit
  ihave sc := Hback $$ HD
  try wp_auto
  wp_apply wp_String as %f12 -
  try wp_auto
  wp_apply wp_Bool as %f13 -
  try wp_auto
  wp_apply wp_slice_literal (V := GoInterface)
  isplitr
  · ipureintro; rfl
  iintro %sd14 ⟨Hsd, -⟩
  wp_apply wp_sprintDuration wp_Sprintf wp_DurString $$ [Hsd] as %ds14 -
  · iframe Hsd; try iPkgInit
  try wp_auto
  wp_apply wp_String as %f14 -
  try wp_auto
  wp_apply wp_slice_literal (V := GoInterface)
  isplitr
  · ipureintro; rfl
  iintro %sd15 ⟨Hsd, -⟩
  wp_apply wp_sprintDuration wp_Sprintf wp_DurString $$ [Hsd] as %ds15 -
  · iframe Hsd; try iPkgInit
  try wp_auto
  wp_apply wp_String as %f15 -
  try wp_auto
  wp_apply wp_Bool as %f16 -
  try wp_auto
  wp_apply wp_Uint64 as %f17 -
  try wp_auto
  wp_apply wp_Uint as %f18 -
  try wp_auto
  wp_apply wp_Uint64 as %f19 -
  try wp_auto
  wp_apply wp_advPeer ec_ptr (DFrac.own 1) DFrac.discard c _ Hplain.advertisePeer $$ [$ec $Hap] as %o20 ⟨ec, -, -⟩
  try wp_auto
  wp_apply wp_Strings as %f20 -
  try wp_auto
  wp_apply wp_lisPeer ec_ptr (DFrac.own 1) DFrac.discard c _ Hplain.listenPeer $$ [$ec $Hlp] as %o21 ⟨ec, -, -⟩
  try wp_auto
  wp_apply wp_Strings as %f21 -
  try wp_auto
  wp_apply wp_advClient ec_ptr (DFrac.own 1) DFrac.discard c _ Hplain.advertiseClient $$ [$ec $Hac] as %o22 ⟨ec, -, -⟩
  try wp_auto
  wp_apply wp_Strings as %f22 -
  try wp_auto
  wp_apply wp_lisClient ec_ptr (DFrac.own 1) DFrac.discard c _ Hplain.listenClient $$ [$ec $Hlc] as %o23 ⟨ec, -, -⟩
  try wp_auto
  wp_apply wp_Strings as %f23 -
  try wp_auto
  wp_apply wp_metrics ec_ptr (DFrac.own 1) DFrac.discard c _ Hplain.listenMetrics $$ [$ec $Hlm] as %o24 ⟨ec, -, -⟩
  try wp_auto
  wp_apply wp_Strings as %f24 -
  try wp_auto
  wp_apply wp_String as %f25 -
  try wp_auto
  wp_apply wp_Strings as %f26 -
  try wp_auto
  wp_apply wp_Strings as %f27 -
  try wp_auto
  wp_bind (App (Val (sc.InitialPeerURLsMap' @!! _ @!! _)) _)
  iapply wp_wand (Φ := fun w => iprop(∃ s : GoString, ⌜w = #s⌝)) $$ []
  · iunfold embed.isInitialCluster at Hic
    cases im with
    | true =>
      simp only [↓reduceIte]
      icases Hic with ⟨%M, %urls, %hmap, #HM, #Hurls⟩
      wp_apply wp_MapString _ M urls (hfits M urls hmap).1 ?_ (hfits M urls hmap).2 $$ [] as %s -
      · intro k hk v hv
        obtain ⟨s, -, hp⟩ := (hmap.2 k hk).2 v hv
        exact parsed_plain hp
      · iframe HM Hurls; try iPkgInit
      iexists s; ipureintro; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hic with %hn
      rw [show sc.InitialPeerURLsMap' = map.nil from hn]
      wp_apply wp_MapNil
      iexists _; ipureintro; rfl
  iintro %wic ⟨%sic, %hw⟩
  subst hw
  try wp_auto
  wp_apply wp_String as %f28 -
  try wp_auto
  wp_apply wp_String as %f29 -
  try wp_auto
  wp_apply wp_String as %f30 -
  try wp_auto
  wp_apply wp_Int64 as %f31 -
  try wp_auto
  wp_apply wp_Uint as %f32 -
  try wp_auto
  wp_apply wp_Uint32 as %f33 -
  try wp_auto
  wp_apply wp_Bool as %f34 -
  try wp_auto
  rw [hgate]
  try wp_auto
  wp_apply wp_Gate g DFrac.discard K E hgl $$ [] as %lg1 -
  · iunfold featuregate.isGate at Hgate
    unfold featuregate.gateMaps
    iexact Hgate
  try wp_auto
  wp_apply wp_String as %f35 -
  try wp_auto
  wp_apply wp_Bool as %f36 -
  try wp_auto
  wp_apply wp_DurString
  try wp_auto
  wp_apply wp_String as %f37 -
  try wp_auto
  wp_apply wp_Duration as %f38 -
  try wp_auto
  wp_apply wp_String as %f39 -
  try wp_auto
  wp_apply wp_Duration as %f40 -
  try wp_auto
  wp_apply wp_DurString
  try wp_auto
  wp_apply wp_String as %f41 -
  try wp_auto
  wp_apply wp_String as %f42 -
  try wp_auto
  wp_apply wp_Join _ [] DFrac.discard go!"," $$ [] as -
  · iframe Hep
    ipureintro; decide
  try wp_auto
  wp_apply wp_String as %f43 -
  try wp_auto
  wp_apply wp_DurString
  try wp_auto
  wp_apply wp_String as %f44 -
  try wp_auto
  wp_apply wp_DurString
  try wp_auto
  wp_apply wp_String as %f45 -
  try wp_auto
  wp_apply wp_DurString
  try wp_auto
  wp_apply wp_String as %f46 -
  try wp_auto
  wp_apply wp_DurString
  try wp_auto
  wp_apply wp_String as %f47 -
  try wp_auto
  wp_apply wp_Bool as %f48 -
  try wp_auto
  wp_apply wp_Bool as %f49 -
  try wp_auto
  wp_apply wp_String as %f50 -
  try wp_auto
  wp_apply wp_String as %f51 -
  try wp_auto
  wp_apply wp_String as %f52 -
  try wp_auto
  wp_apply wp_String as %f53 -
  try wp_auto
  wp_apply wp_DurString
  try wp_auto
  wp_apply wp_String as %f54 -
  try wp_auto
  wp_apply wp_Int as %f55 -
  try wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %slf ⟨-, -⟩
  wp_auto
  wp_apply wp_Info lg _ _ $$ []
  · iframe Hlg
  try wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
