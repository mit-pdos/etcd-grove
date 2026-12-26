/-
The proof of `grpc.NewClient` (`Spec/google_golang_org/grpc/NewClient.lean`; #81 nc2, 2026-12-03: until
then a trust-boundary axiom, item 5, client construction). Lean-first (no Rocq counterpart).
-/
module

public import Spec.google_golang_org.grpc.NewClient
public import Spec.google_golang_org.grpc.defaultDialOptions
public import Spec.google_golang_org.grpc.ClientConn__initParsedTargetAndResolverBuilder
public import Spec.google_golang_org.grpc.chainUnaryClientInterceptors
public import Spec.google_golang_org.grpc.chainStreamClientInterceptors
public import Spec.google_golang_org.grpc.ClientConn__validateTransportCredentials
public import Spec.google_golang_org.grpc.ClientConn__initAuthority
public import Spec.google_golang_org.grpc.newConnectivityStateManager
public import Spec.google_golang_org.grpc.internal.resolver.passthrough.passthroughBuilder__Build
public import Proof.google_golang_org.grpc.InvNewClient
public import Proof.google_golang_org.grpc.ParseTargetDial
public import Perennial.Proof.context.Results

@[expose] public section

-- Build speed: the unused-variables linter cost 1.2s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]
variable [context_sem : context.Assumptions]

theorem grpc.NewClient.wp_proof
    (wp_defaultDialOptions : grpc.defaultDialOptions.spec (GF := GF) (hG := hG))
    (wp_initParsed : grpc.ClientConn.initParsedTargetAndResolverBuilder.spec (GF := GF) (hG := hG))
    (wp_chainUnary : grpc.chainUnaryClientInterceptors.spec (GF := GF) (hG := hG))
    (wp_chainStream : grpc.chainStreamClientInterceptors.spec (GF := GF) (hG := hG))
    (wp_validate : grpc.ClientConn.validateTransportCredentials.spec (GF := GF) (hG := hG))
    (wp_initAuthority : grpc.ClientConn.initAuthority.spec (GF := GF) (hG := hG))
    (wp_newCSM : grpc.newConnectivityStateManager.spec (GF := GF) (hG := hG))
    (wp_ptBuild : grpc.internal.resolver.passthrough.passthroughBuilder.Build.spec (GF := GF) (hG := hG)) :
    grpc.NewClient.spec (GF := GF) (hG := hG) := by
  intro target sl ds rb scheme addrs Ok Q
  wp_start as ⟨#Htracing, #Hds, %Hci, %Hsch, Htgt, Hcreds, #Hdir⟩
  ihave #Hi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcInit (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, #Hgdo, #Hgpt, -, -, -, -⟩
  iunfold dialOptsAt at Hds
  icases Hds with ⟨%os, #Hos, #Hosd⟩
  ihave %Hlen := (BigSepL2.bigSepL2_length (Φ := fun _ o d => grpcDialOptIs (GF := GF) o d)
    (l1 := os) (l2 := ds)) $$ Hosd
  ihave %Hsll := ownSlice_len _ _ _ $$ Hos
  ihave #Hctxp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hcci : context.isClosedchanInit (GF := GF) $$ []
  · iapply context.isClosedchanInit_of_init
    iexact Hctxp
  wp_auto
  wp_apply (wp_map_make1 (K := Loc) (V := Unit) _ _) as %smap Hsm
  wp_apply wp_defaultDialOptions as %d0 %Hd0
  irename «$r0» => Hcc
  generalize «$r0_ptr» = cc at *
  icases typedPointsto_not_null_dup _ _ _ $$ Hcc with ⟨Hcc, %Hccnn⟩
  iStructNamedPrefix Hcc "f"
  wp_apply context.wp_Background
  wp_apply (context.wp_WithCancel_Background iprop(True)) $$ [$Hctxp $Hcci]
    as %ctx' %γc %cancel ⟨#Hcancel, #Hctx, -, -⟩
  (try wp_auto)
  -- the options: none is `*disableGlobalDialOptions` (each is a `*funcDialOption`)
  ihave HL1 : (∃ (j : Nat) (ov : GoInterface), "i" ∷ i_ptr ↦ W64 (j : Int) ∗ "opt" ∷ opt_ptr ↦ ov ∗
      "disableGlobalOpts" ∷ disableGlobalOpts_ptr ↦ false ∗ "%Hj" ∷ ⌜j ≤ os.length⌝ : IProp GF)
      $$ [i opt disableGlobalOpts]
  · iexists 0, _; iframe; ipureintro; omega
  wp_for HL1
  by_cases hj : j < os.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    obtain ⟨o, ho⟩ : ∃ o, os[j]? = some o := ⟨_, List.getElem?_eq_getElem hj⟩
    obtain ⟨dd, hdd⟩ : ∃ dd, ds[j]? = some dd := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    wp_apply (wp_load_slice_index sl (sint.Z (W64 (j : Int))) os DFrac.discard o h0) $$ [] as -
    · iframe #; ipureintro; rw [hsj]; exact ho
    ihave #Hod := BigSepL2.bigSepL2_lookup (Φ := fun _ o d => grpcDialOptIs (GF := GF) o d) ho hdd $$ Hosd
    iunfold grpcDialOptIs at Hod
    icases Hod with ⟨%l, %f, %Hol, #Hl, #Hf⟩
    subst Hol
    wp_auto
    wp_for_post
    iframe
    iexists (j + 1), _
    rw [show W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) by word]
    iframe
    ipureintro; omega
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_for
    -- the options' closures, in order
    obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15, hd16, hd17, -⟩ :=
      id Hd0
    ihave HL2 : (∃ (j : Nat) (ov : GoInterface) (d : google_golang_org.grpc.dialOptions),
        "i" ∷ i_ptr ↦ W64 (j : Int) ∗ "opt" ∷ opt_ptr ↦ ov ∗
        "fdopts" ∷ structFieldRef google_golang_org.grpc.ClientConn go!"dopts" cc ↦ d ∗
        "Hrbs" ∷ d.resolvers' ↦* rbsOfDial (ds.take j) ∗
        "Hrbc" ∷ ownSliceCap GoInterface d.resolvers' (DFrac.own 1) ∗
        "Hpcs" ∷ d.copts'.PerRPCCredentials' ↦* credsOfDial (ds.take j) ∗
        "Hpcc" ∷ ownSliceCap GoInterface d.copts'.PerRPCCredentials' (DFrac.own 1) ∗
        "%Hj" ∷ ⌜j ≤ os.length ∧ dialOptsAfter (ds.take j) d⌝ ∗
        "%Hnp" ∷ ⌜dialNoProxyAfter (ds.take j) d⌝ : IProp GF) $$ [i opt fdopts]
    · iexists 0, _, d0
      simp only [List.take_zero, rbsOfDial, credsOfDial_nil, List.flatMap_nil]
      rw [hd11, hd17]
      iframe
      isplitl []
      · iapply ownSlice_nil
      isplitl []
      · iapply ownSliceCap_nil
      isplitl []
      · iapply ownSlice_nil
      isplitl []
      · iapply ownSliceCap_nil
      isplitl []
      · ipureintro; exact ⟨by omega, dialOptsAfter_nil d0 Hd0⟩
      ipureintro; intro h; cases h
    wp_for HL2
    by_cases hj : j < os.length
    · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
      simp only [decide_eq_true hc, ↓reduceIte]
      wp_auto
      have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
      simp only [h0, hc, and_self, ↓reduceIte]
      obtain ⟨o, ho⟩ : ∃ o, os[j]? = some o := ⟨_, List.getElem?_eq_getElem hj⟩
      obtain ⟨dd, hdd⟩ : ∃ dd, ds[j]? = some dd := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
      wp_apply (wp_load_slice_index sl (sint.Z (W64 (j : Int))) os DFrac.discard o h0) $$ [] as -
      · iframe #; ipureintro; rw [hsj]; exact ho
      ihave #Hod := BigSepL2.bigSepL2_lookup (Φ := fun _ o d => grpcDialOptIs (GF := GF) o d) ho hdd $$ Hosd
      iunfold grpcDialOptIs at Hod
      icases Hod with ⟨%l, %f, %Hol, #Hl, #Hf⟩
      subst Hol
      iStructNamed Hl
      (try wp_auto)
      wp_method_call
      wp_call
      (try wp_auto)
      wp_apply (dialOptFnOk_wp f dd _ d _ _) $$ [$Hf $fdopts $Hrbs $Hrbc $Hpcs $Hpcc]
        as %d' ⟨fdopts, Hrbs, Hrbc, Hpcs, Hpcc, %Hd'⟩
      wp_for_post
      iframe
      iexists (j + 1), _, d'
      have htk : ds.take (j + 1) = ds.take j ++ [dd] := by rw [List.take_add_one, hdd]; rfl
      rw [show W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) by word, htk, rbsOfDial_append,
        credsOfDial_append]
      have hrb : rbsOfDial [dd] = dd.rbsOf := by simp [rbsOfDial]
      have hcr : credsOfDial [dd] = dd.credsOf.toList := by simp
      rw [hrb, hcr]
      iframe
      isplitl []
      · ipureintro; exact ⟨by omega, dialOptsAfter_snoc _ dd d d' Hj.2 Hd'.1 Hd'.2⟩
      ipureintro; exact dialNoProxyAfter_snoc _ dd d d' Hnp Hd'.1 Hd'.2
    · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hjl : j = ds.length := by omega
      subst hjl
      rw [List.take_length] at Hj Hnp ⊢
      wp_auto
      ihave #Hptp : isPkgInit (PROP := IProp GF)
          pkg_id.google_golang_org.grpc.internal.resolver.passthrough $$ []
      · iPkgInit
      -- the target's resolver builder: the dial's, or grpc's `passthrough`
      iunfold dialTargetOk at Htgt
      icases Htgt with (⟨%Hok, HrbAt⟩ | %Hpt | %Hdp)
      all_goals first
      | (
          -- the dial's resolver `rb`
          obtain ⟨hdok, hth⟩ := Hok
          obtain ⟨hne, hall⟩ := rbsOfDial_dialOk ds rb hdok
          iunfold grpcResolverAt at HrbAt
          icases HrbAt with ⟨%S, %ii, %Hrb, HS, %Hnao, %Hsok, HschT, #Hbuild⟩
          wp_apply (wp_initParsed.1 cc target (DFrac.own 1) d (DFrac.own 1) (rbsOfDial ds) _ _ rb ii
              scheme S) $$ [$Hpkg $ftarget $fdopts $Hrbs $fparsedTarget $fresolverBuilder $HS HschT]
            as %err ⟨ftarget, fdopts, Hrbs, HS, ⟨%pt, fparsedTarget, %Hpt⟩, Hres⟩
          · iunfold builderSchemeOk
            iframe
            ipureintro; exact ⟨hne, hall, Hrb, Hsok, hth, dialOptsAfter_schemeOk ds d Hj.2 Hsch⟩
          icases Hres with (⟨%Herr, fresolverBuilder⟩ | ⟨%Herr, %rb', fresolverBuilder⟩)
          rotate_left
          · -- the target does not parse: an error
            obtain ⟨Herr, hparse⟩ := Herr
            obtain ⟨ie, rfl⟩ : ∃ i, err = GoInterface.ok i := by
              cases err with
              | nil => exact absurd rfl Herr
              | ok i => exact ⟨i, rfl⟩
            wp_auto
            iapply HΦ
            iright
            ipureintro
            refine ⟨Herr, ?_, ?_⟩
            rotate_left
            · rintro ⟨⟨r, hr⟩, -⟩
              rw [hparse] at hr
              cases hr
            rintro ⟨-, -, a, h | h⟩
            · exact h.1 [rb] hdok.2
            · exact h.1 [rb] hdok.2
          subst Herr
          ihave HArm : (∃ (pt : google_golang_org.grpc.resolver.Target) (rbv : GoInterface) (ii' : GoInterfaceOk) (S : IProp GF),
              "fparsedTarget" ∷ structFieldRef google_golang_org.grpc.ClientConn go!"parsedTarget" cc ↦ pt ∗
              "fresolverBuilder" ∷ structFieldRef google_golang_org.grpc.ClientConn go!"resolverBuilder" cc ↦ rbv ∗
              "HS" ∷ S ∗ "#Hbo" ∷ connBuilderOk rbv pt addrs S ∗
              "%Harm" ∷ ⌜rbv = GoInterface.ok ii' ∧
                go.typeSetContains ii'.ty google_golang_org.grpc.resolver.AuthorityOverrider.ty = false ∧
                (dialNoErr ds target → (∃ p : Loc, rbv = interface.mkOk (go.GoType.PointerType
                  google_golang_org.grpc.internal.resolver.passthrough.passthroughBuilder.ty) #p) ∧
                  targetEndpoint pt ≠ [] ∧ targetEndpoint pt ∈ addrs) ∧
                (dialLoopback target → netAddrLit (targetEndpoint pt) = true)⌝ : IProp GF) $$ [fparsedTarget fresolverBuilder HS]
          · iexists pt, rb, ii, S
            iframe
            isplitl []
            · iunfold connBuilderOk
              iexists ii
              isplitr
              · ipureintro; exact Hrb
              iintro !> %ccv %opts
              iapply Hbuild
            ipureintro
            refine ⟨Hrb, Hnao, ?_, ?_⟩
            rotate_left
            · intro hl
              obtain ⟨r, ul, hr, rfl⟩ := Hpt rfl
              obtain ⟨g, p, -, -, htg⟩ := hth
              exact dialLoopback_endpoint target hl (by rw [htg]; simp) r ul hr
            rintro ⟨-, -, a, h | h⟩
            · exact absurd hdok.2 (h.1 [rb])
            · exact absurd hdok.2 (h.1 [rb]))
      | (
          -- `passthrough:///a`
          obtain ⟨hnr, a, hane, hab, htg, had⟩ := Hpt
          rw [rbsOfDial_none ds hnr]
          wp_apply (wp_initParsed.2 cc _ (DFrac.own 1) d (DFrac.own 1) _ _ a)
              $$ [$Hpkg $ftarget $fdopts $Hrbs $fparsedTarget $fresolverBuilder]
            as %err ⟨%Herr, ftarget, fdopts, Hrbs, %p, %pt, fparsedTarget, fresolverBuilder, %Hep⟩
          · ipureintro; left; exact ⟨a, hane, hab, htg, rfl⟩
          subst Herr
          ihave HArm : (∃ (pt : google_golang_org.grpc.resolver.Target) (rbv : GoInterface) (ii' : GoInterfaceOk) (S : IProp GF),
              "fparsedTarget" ∷ structFieldRef google_golang_org.grpc.ClientConn go!"parsedTarget" cc ↦ pt ∗
              "fresolverBuilder" ∷ structFieldRef google_golang_org.grpc.ClientConn go!"resolverBuilder" cc ↦ rbv ∗
              "HS" ∷ S ∗ "#Hbo" ∷ connBuilderOk rbv pt addrs S ∗
              "%Harm" ∷ ⌜rbv = GoInterface.ok ii' ∧
                go.typeSetContains ii'.ty google_golang_org.grpc.resolver.AuthorityOverrider.ty = false ∧
                (dialNoErr ds target → (∃ p : Loc, rbv = interface.mkOk (go.GoType.PointerType
                  google_golang_org.grpc.internal.resolver.passthrough.passthroughBuilder.ty) #p) ∧
                  targetEndpoint pt ≠ [] ∧ targetEndpoint pt ∈ addrs) ∧
                (dialLoopback target → netAddrLit (targetEndpoint pt) = true)⌝ : IProp GF) $$ [fparsedTarget fresolverBuilder]
          · iexists pt, _, _, iprop(True)
            isplitl [fparsedTarget]
            · iexact fparsedTarget
            isplitl [fresolverBuilder]
            · iexact fresolverBuilder
            isplitl []
            · itrivial
            isplitl []
            · iapply (connBuilderOk_passthrough wp_ptBuild p pt addrs (by rw [Hep]; first | exact hane | exact htne)
                (by rw [had, Hep]; simp))
              iexact Hptp
            ipureintro
            refine ⟨rfl, by go_type_set, fun _ => ⟨⟨p, rfl⟩, by rw [Hep]; exact hane, by rw [had, Hep]; simp⟩, ?_⟩
            intro hl
            rw [Hep]
            exact dialLoopback_slash go!"passthrough://" a (by rw [htg] at hl; exact hl) hab)
      | (
          -- a digit-first target, by the default scheme `passthrough`
          obtain ⟨hnr, hlast, htb, hdig, had⟩ := Hdp
          rw [rbsOfDial_none ds hnr]
          have hdsch : d.defaultScheme' = go!"passthrough" := by rw [Hj.2.2.2.2.1, hlast]; rfl
          wp_apply (wp_initParsed.2 cc _ (DFrac.own 1) d (DFrac.own 1) _ _ target)
              $$ [$Hpkg $ftarget $fdopts $Hrbs $fparsedTarget $fresolverBuilder]
            as %err ⟨%Herr, ftarget, fdopts, Hrbs, %p, %pt, fparsedTarget, fresolverBuilder, %Hep⟩
          · ipureintro; right; exact ⟨hdsch, htb, hdig, rfl⟩
          subst Herr
          have htne : target ≠ [] := by obtain ⟨b, rest, rfl, -⟩ := hdig; simp
          ihave HArm : (∃ (pt : google_golang_org.grpc.resolver.Target) (rbv : GoInterface) (ii' : GoInterfaceOk) (S : IProp GF),
              "fparsedTarget" ∷ structFieldRef google_golang_org.grpc.ClientConn go!"parsedTarget" cc ↦ pt ∗
              "fresolverBuilder" ∷ structFieldRef google_golang_org.grpc.ClientConn go!"resolverBuilder" cc ↦ rbv ∗
              "HS" ∷ S ∗ "#Hbo" ∷ connBuilderOk rbv pt addrs S ∗
              "%Harm" ∷ ⌜rbv = GoInterface.ok ii' ∧
                go.typeSetContains ii'.ty google_golang_org.grpc.resolver.AuthorityOverrider.ty = false ∧
                (dialNoErr ds target → (∃ p : Loc, rbv = interface.mkOk (go.GoType.PointerType
                  google_golang_org.grpc.internal.resolver.passthrough.passthroughBuilder.ty) #p) ∧
                  targetEndpoint pt ≠ [] ∧ targetEndpoint pt ∈ addrs) ∧
                (dialLoopback target → netAddrLit (targetEndpoint pt) = true)⌝ : IProp GF) $$ [fparsedTarget fresolverBuilder]
          · iexists pt, _, _, iprop(True)
            isplitl [fparsedTarget]
            · iexact fparsedTarget
            isplitl [fresolverBuilder]
            · iexact fresolverBuilder
            isplitl []
            · itrivial
            isplitl []
            · iapply (connBuilderOk_passthrough wp_ptBuild p pt addrs (by rw [Hep]; first | exact hane | exact htne)
                (by rw [had, Hep]; simp))
              iexact Hptp
            ipureintro
            refine ⟨rfl, by go_type_set, fun _ => ⟨⟨p, rfl⟩, by rw [Hep]; exact htne, by rw [had, Hep]; simp⟩, ?_⟩
            intro hl
            rw [Hep]
            exact dialLoopback_noSlash target hl htb)
      all_goals (
        icases HArm with ⟨%pt, %rbv, %ii', %S, HArm⟩
        iNamed HArm
        obtain ⟨hda1, hda2, hda3, hda4, hda5, hda6, hda7, hda8, hda9, hda10, hda11, hda12, hda13, hda14,
          hda15, hda16, hda17⟩ := Hj.2
        (try wp_auto)
        wp_for
        iterate 3 (
          (try simp only [false_neq_true, decide_false, _root_.decide_true,
            Bool.false_eq_true, ↓reduceIte])
          (try wp_auto))
        wp_apply (wp_chainUnary cc d) $$ [$Hpkg $fdopts] as fdopts
        · ipureintro; exact hda5
        wp_apply (wp_chainStream cc d) $$ [$Hpkg $fdopts] as %sv ⟨fdopts, #Hsc⟩
        · ipureintro; exact hda6
        imod ownSlice_persist _ _ _ $$ Hpcs with #Hpcs
        icases Hcreds with #Hcreds
        ihave #Hrts : ([∗list] pc ∈ credsOfDial ds, pcRtsOk (GF := GF) pc) $$ []
        · iapply (BigSepL.bigSepL_mono (fun {_ _} _ => perRPCCredsOk_pcRtsOk _ Ok Q))
          iexact Hcreds
        wp_apply (wp_validate cc { d with streamInt' := sv } (credsOfDial ds)) $$ [$Hpkg $fdopts]
          as %verr ⟨fdopts, %Hv⟩
        · iframe #
          ipureintro; exact ⟨hda13, dialOptsAfter_creds ds d Hj.2 Hci⟩
        simp only at Hv
        by_cases hverr : verr = GoInterface.nil
        rotate_left
        · -- no transport credentials, or per-RPC credentials needing security: an error
          obtain ⟨ie, rfl⟩ : ∃ i, verr = GoInterface.ok i := by
            cases verr with
            | nil => exact absurd rfl hverr
            | ok i => exact ⟨i, rfl⟩
          wp_auto
          iapply HΦ
          iright
          ipureintro
          refine ⟨hverr, fun hn => hverr (Hv.2 (insecureCredsIs_ne_nil _
            (dialOptsAfter_insecure ds d Hj.2 hn.1)) hn.2.1), ?_⟩
          rintro ⟨-, hpcs, tc, hlast, htc⟩
          rw [hlast] at hda3
          simp only [credsAfter] at hda3
          exact hverr (Hv.2 (by rw [hda3]; exact insecureCredsIs_ne_nil tc htc) hpcs)
        subst hverr
        have htc : insecureCredsIs d.copts'.TransportCredentials' := by
          rcases dialOptsAfter_creds ds d Hj.2 Hci with h | h
          · exact absurd h (Hv.1 rfl)
          · exact h
        generalize hD : ({ d with streamInt' := sv } : google_golang_org.grpc.dialOptions) = D
        have hDu : D.unaryInt' = d.unaryInt' := by rw [← hD]
        have hDs : D.streamInt' = sv := by rw [← hD]
        have hDc : D.copts' = d.copts' := by rw [← hD]
        have hDraw : D.defaultServiceConfigRawJSON' = null := by rw [← hD]; exact hda12
        have hDcmp : D.compressorV0' = GoInterface.nil := by rw [← hD]; exact hda7
        have hDdc : D.dc' = GoInterface.nil := by rw [← hD]; exact hda8
        have hDblk : D.block' = false := by rw [← hD]; exact hda9
        have hDau : D.authority' = [] := by rw [← hD]; exact hda10
        have hDco : D.callOptions' = slice.nil := by rw [← hD]; exact hda11
        have hDst : D.copts'.StatsHandlers' = slice.nil := by rw [hDc]; exact hda15
        ipersist fdopts
        ihave fd2 := fdopts
        iStructNamedPrefix fd2 "o"
        ihave oc2 := ocopts
        iStructNamedPrefix oc2 "k"
        simp only [hDraw, hDcmp, hDdc, hDst]
        wp_auto
        wp_apply (wp_initAuthority cc D DFrac.discard pt (DFrac.own 1) rbv (DFrac.own 1) ii' [])
            $$ [$Hpkg $fdopts $fparsedTarget $fresolverBuilder $fauthority]
          as %aerr ⟨%Haerr, -, fparsedTarget, fresolverBuilder, %au, fauthority⟩
        · ipureintro; exact ⟨hDau, by rw [hDc]; exact htc, Harm.1, Harm.2.1⟩
        subst Haerr
        wp_auto
        iapply wp_fupd
        wp_apply (wp_newCSM (GoInterface.ok ctx')) $$ [$Hpkg] as %csm #Hcsm
        (try wp_auto)
        -- the connection: its names, pin, locks and read-only fields
        imod (dghostVar_alloc (GF := GF) ()) with ⟨%γf, Hfresh⟩
        imod (dghostVar_alloc (GF := GF) (null : Loc)) with ⟨%γw, Hwrap⟩
        have hhalf := (dghostVar_dfractional (GF := GF) γw (null : Loc)).dfractional
          (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)
        rw [DFrac.op_own, Qp.half_add_half] at hhalf
        icases hhalf.1 $$ Hwrap with ⟨Hw1, Hw2⟩
        imod saved_pred_alloc (fun c => Q (credsMdOf c)) DFrac.discard trivial with ⟨%γcr, #Hsp⟩
        icases strPointsto_quarter_split _ _ $$ ftarget with ⟨ftq, ft34⟩
        imod inv_alloc (grpcConnPinN ⟨γf, γcr, γw⟩) ⊤ iprop(∃ t : GoString,
            structFieldRef google_golang_org.grpc.ClientConn go!"target" cc ↦{DFrac.own Qp.threeQuarters} t)
          $$ [ft34] with #Hpin
        · inext; iexists _; iexact ft34
        imod sync.init_Mutex iprop(∃ e : GoInterface, structFieldRef google_golang_org.grpc.ClientConn go!"lastConnectionError" cc ↦ e) ⊤ _
          $$ flceMu [flastConnectionError] with #Hlce
        · inext; iexists _; iexact flastConnectionError
        imod sync.init_Mutex (connIdleInv cc ⟨γf, γcr, γw⟩ addrs S) ⊤ _ $$ fidleMu [Hw1 HS] with #Hidle
        · inext
          iunfold connIdleInv
          iexists null
          iframe Hw1
          ileft
          iframe HS
          ipureintro; rfl
        haveI : Fractional (fun q : Qp => iprop(structFieldRef google_golang_org.grpc.ClientConn go!"sc" cc
            ↦{DFrac.own q} (null : Loc))) := ⟨fun p q => typedPointsto_frac_add (GF := GF) (V := Loc) _ _ p q⟩
        imod (sync.init_RWMutex (fun q => iprop(structFieldRef google_golang_org.grpc.ClientConn go!"sc" cc ↦{DFrac.own q} null)) (E := ⊤)
            (structFieldRef google_golang_org.grpc.ClientConn go!"mu" cc)) $$ [fsc] fmu with Hslots
        · inext; iexact fsc
        icases sync.ownRWMutex_slots_guard _ _ $$ Hslots with ⟨Hslots, #Hg⟩
        imod inv_alloc (grpcConnRdN ⟨γf, γcr, γw⟩) ⊤ iprop(∃ n : Nat, [∗list] _x ∈ List.replicate n (),
            sync.ownRWMutex (structFieldRef google_golang_org.grpc.ClientConn go!"mu" cc)
              (fun q => iprop(structFieldRef google_golang_org.grpc.ClientConn go!"sc" cc ↦{DFrac.own q} null))) $$ [Hslots] with #Hrd
        · inext; iexists _; iexact Hslots
        icases ownMap_ne_null _ _ $$ Hsm with ⟨Hsm, %Hsnn⟩
        imod inv_alloc (grpcConnMuN ⟨γf, γcr, γw⟩) ⊤
            iprop(structFieldRef google_golang_org.grpc.ClientConn go!"sc" cc ↦{DFrac.own 1} null ∨ connMuW cc ⟨γf, γcr, γw⟩ addrs)
          $$ [fresolverWrapper fidle factiveCalls Hw2 fstreams Hsm] with #Hmu
        · inext
          iright
          iunfold connMuW
          iexists null, true, _
          iframe fresolverWrapper fidle factiveCalls Hw2
          isplitr
          · ipureintro; intro _; rfl
          isplitr
          · ileft; ipureintro; rfl
          ileft
          iexists smap, ∅
          iframe fstreams Hsm
          isplitr
          · ipureintro; exact Hsnn
          iapply BigSepM.bigSepM_empty.2
          itrivial
        ipersist ftq
        ipersist fparsedTarget
        ipersist fauthority
        ipersist fresolverBuilder
        ipersist fctx
        ipersist fcancel
        ipersist fcsMgr
        ipersist fkeepaliveParams
        ihave #Hco := ownSlice_nil (V := GoInterface) (GF := GF) DFrac.discard
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hg13, hg14, -⟩ := Hj.2
        have hfacts : (unaryIcsOf ds).length ≤ 1 ∧ D.unaryInt' = unaryIntOf (unaryIcsOf ds) ∧
            connDialFactsOk D := by
          obtain ⟨hu1, hu2⟩ := dialOptsAfter_unary ds d Hj.2
          refine ⟨hu1, by rw [hDu]; exact hu2, ?_⟩
          refine ⟨by rw [hDc]; exact htc, by rw [hDc]; exact hg13, by rw [hDc]; exact hg14,
            by rw [hDst]; rfl, hDcmp, hDdc, by rw [hDc]; exact hda16, by rw [hDc]; exact hda17⟩
        ihave #Hpcs' : D.copts'.PerRPCCredentials' ↦*□ credsOfDial ds $$ []
        · rw [hDc]; iexact Hpcs
        ihave #HcrD : (⌜credsOfDial ds = []⌝ ∨
            (∃ pc : GoInterface, ⌜credsOfDial ds = [pc]⌝ ∗
              savedPredOwn γcr DFrac.discard (fun c => Q (credsMdOf c))) ∨
            ⌜2 ≤ (credsOfDial ds).length⌝ : IProp GF) $$ []
        · rcases hcd : credsOfDial ds with _ | ⟨pc, _ | ⟨pc2, l⟩⟩
          · ileft; ipureintro; rfl
          · iright; ileft; iexists pc; iframe #; ipureintro; rfl
          · iright; iright; ipureintro; simp
        ihave #HpcD : ((⌜credsOfDial ds = []⌝ ∨
            (∃ (pc : GoInterface) (Q' : GrpcMd → IProp GF), ⌜credsOfDial ds = [pc]⌝ ∗ perRPCCredsOk pc Ok Q' ∗
              savedPredOwn γcr DFrac.discard (fun c => Q' (credsMdOf c))) ∨
            (⌜2 ≤ (credsOfDial ds).length⌝ ∗ ∃ Q' : GrpcMd → IProp GF,
              [∗list] pc ∈ credsOfDial ds, perRPCCredsOk pc Ok Q')) : IProp GF) $$ []
        · rcases hcd : credsOfDial ds with _ | ⟨pc, _ | ⟨pc2, l⟩⟩
          · ileft; ipureintro; rfl
          · iright; ileft
            ihave #Hpc := BigSepL.bigSepL_singleton.1 $$ Hcreds
            iexists pc, Q
            iframe #
            ipureintro; rfl
          · iright; iright
            isplitr
            · ipureintro; simp
            iexists Q
            iexact Hcreds
        ihave #HmuInv : connMuInv (GF := GF) cc ⟨γf, γcr, γw⟩ addrs $$ []
        · iunfold connMuInv
          iframe #
        ihave #Hctxok : connCtxOk (GF := GF) (GoInterface.ok ctx') cancel $$ []
        · iunfold connCtxOk
          iexists ctx', γc
          iframe #
          isplitr
          · ipureintro; rfl
          iunfold context.cancelSpec
          iexact Hcancel
        ihave #HpinD : grpcConnPin (GF := GF) cc ⟨γf, γcr, γw⟩ $$ []
        · iunfold grpcConnPin; iexact Hpin
        ihave #HdirC : grpcConnDirect (GF := GF) D pt $$ []
        · iunfold grpcDialDirect at Hdir
          iunfold grpcConnDirect
          icases Hdir with (%Hd | %Hd | #Hd)
          · ileft; ipureintro; rw [← hD]; exact Hnp Hd
          · iright; ileft; ipureintro; exact Harm.2.2.2 Hd
          · iright; iright; iexact Hd
        ihave #Hcore : grpcConnCore (GF := GF) cc ⟨γf, γcr, γw⟩ addrs (unaryIcsOf ds) [] Ok $$ []
        · iunfold grpcConnCore
          iexists target, pt, au, D, rbv, GoInterface.ok ctx', cancel, csm, D.copts'.KeepaliveParams',
            credsOfDial ds, S
          rw [hDco]
          iframe #
          ipureintro; exact hfacts
        ihave #Hsc' := streamChainIs_of_after ds d sv Hj.2 $$ Hsc
        rw [← hDs]
        imodintro
        iapply HΦ
        ileft
        isplitr
        · ipureintro; rfl
        isplitl [Hfresh]
        · iunfold grpcConnFresh
          iexists ⟨γf, γcr, γw⟩, unaryIcsOf ds, [], Ok
          iframe Hfresh
          iframe #
          iintro !> %Hne
          obtain ⟨⟨p, hp⟩, hne, hin⟩ := Harm.2.2.1 Hne
          iexists p, pt
          rw [← hp]
          iframe #
          ipureintro; exact ⟨hne, hin⟩
        isplitl []
        · iapply (grpcConn_release cc ⟨γf, γcr, γw⟩ addrs ds Ok Q (dialNoErr ds target) D)
          · iexact Hcore
          · iexact fdopts
          · ipureintro; exact ⟨hfacts.1, hfacts.2.1⟩
          · iexact Hpcs'
          · iexact Hsc'
          · iexact HcrD
        rw [hDblk]
        iexact oblock)
end proof

end EtcdGrove
end Perennial
