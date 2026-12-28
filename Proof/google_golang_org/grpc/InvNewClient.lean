/-
**`grpc.NewClient`'s proof: the dial options after the option closures** (#81 nc2, 2026-12-03; pure).
What `NewClient`'s loop `for _, opt := range opts { opt.apply(&cc.dopts) }` leaves in `cc.dopts` from
`defaultDialOptions()` (`dialOptsDefault`), option by option (`dialOptFnOk`: each closure sets what its
descriptor sets, `dialOptSets`, and keeps every other field, `dialOptsKeep`). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvDial
public import Spec.google_golang_org.grpc.internal.resolver.passthrough.passthroughBuilder__Build

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

section defs
variable [GooseExts] [go_gctx : GoGlobalContext]

/-- The resolvers a descriptor appends. -/
def GrpcDialOpt.rbsOf : GrpcDialOpt → List GoInterface
  | .resolvers rbs => rbs
  | _ => []

/-- **The resolvers of a dial with the options `ds`**, in order (each `WithResolvers` appends). -/
def rbsOfDial (ds : List GrpcDialOpt) : List GoInterface := ds.flatMap GrpcDialOpt.rbsOf

/-- **The transport credentials the last option setting them leaves** (`credsSetOf`): none (`nil`),
grpc's insecure ones, or `c`. -/
def credsAfter : Option (Option GoInterface) → GoInterface → Prop
  | none, tc => tc = GoInterface.nil
  | some none, tc => insecureCredsIs tc
  | some (some c), tc => tc = c

/-- **What `cc.dopts` holds after the closures of the options `ds`** (pure): the last interceptors,
transport credentials and default scheme the options set (or the defaults), and the defaults of the
fields no descriptor sets that `NewClient` and the connection read. -/
def dialOptsAfter (ds : List GrpcDialOpt) (d : google_golang_org.grpc.dialOptions) : Prop :=
  d.unaryInt' = ((ds.filterMap GrpcDialOpt.unaryOf).getLast?).getD (zero_val GoFunc) ∧
  d.streamInt' = ((ds.filterMap GrpcDialOpt.streamOf).getLast?).getD (zero_val GoFunc) ∧
  credsAfter (ds.filterMap GrpcDialOpt.credsSetOf).getLast? d.copts'.TransportCredentials' ∧
  d.defaultScheme' = ((ds.filterMap GrpcDialOpt.schemeOf).getLast?).getD go!"dns" ∧
  d.chainUnaryInts' = slice.nil ∧ d.chainStreamInts' = slice.nil ∧
  d.compressorV0' = GoInterface.nil ∧ d.dc' = GoInterface.nil ∧ d.block' = false ∧ d.authority' = [] ∧
  d.callOptions' = slice.nil ∧ d.defaultServiceConfigRawJSON' = null ∧
  d.copts'.CredsBundle' = GoInterface.nil ∧ d.copts'.Dialer' = zero_val GoFunc ∧
  d.copts'.StatsHandlers' = slice.nil ∧
  d.copts'.WriteBufferSize' = W64 32768 ∧ d.copts'.ReadBufferSize' = W64 32768

theorem dialOptsAfter_nil (d : google_golang_org.grpc.dialOptions) (h : dialOptsDefault d) :
    dialOptsAfter [] d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, h12, h13, h14, h15, h16, _, h18, h19⟩ := h
  exact ⟨h1, h2, h13, h12, h3, h4, h5, h6, h7, h8, h9, h10, h14, h15, h16, h18, h19⟩

/-- One more option's closure. -/
theorem dialOptsAfter_snoc (ds : List GrpcDialOpt) (x : GrpcDialOpt)
    (d d' : google_golang_org.grpc.dialOptions) (h : dialOptsAfter ds d)
    (hs : dialOptSets x d') (hk : dialOptsKeep x d d') : dialOptsAfter (ds ++ [x]) d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  unfold dialOptsKeep at hk
  cases x <;> rw [hk] <;> simp only [dialOptsFrom, dialOptSets] at hs ⊢ <;>
    simp [dialOptsAfter, List.filterMap_append, GrpcDialOpt.unaryOf, GrpcDialOpt.streamOf,
      GrpcDialOpt.credsSetOf, GrpcDialOpt.schemeOf, credsAfter, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h13, h14, h15, h16, h17, hs] <;>
    simpa [credsAfter] using h3

/-- `WithNoProxy()` among the options leaves `useProxy` `false`: no descriptor sets it back (#102, 2026-12-25). -/
def dialNoProxyAfter (ds : List GrpcDialOpt) (d : google_golang_org.grpc.dialOptions) : Prop :=
  GrpcDialOpt.noProxy ∈ ds → d.useProxy' = false

theorem dialNoProxyAfter_snoc (ds : List GrpcDialOpt) (x : GrpcDialOpt)
    (d d' : google_golang_org.grpc.dialOptions) (h : dialNoProxyAfter ds d)
    (hs : dialOptSets x d') (hk : dialOptsKeep x d d') : dialNoProxyAfter (ds ++ [x]) d' := by
  intro hm
  cases x
  case noProxy => exact hs
  all_goals
    unfold dialOptsKeep at hk
    rw [hk]
    exact h (by simpa using hm)

theorem rbsOfDial_append (ds ds' : List GrpcDialOpt) :
    rbsOfDial (ds ++ ds') = rbsOfDial ds ++ rbsOfDial ds' := by
  simp [rbsOfDial]

/-- A dial whose one resolver is `rb` has resolvers `rb`, one or more times. -/
theorem rbsOfDial_dialOk (ds : List GrpcDialOpt) (rb : GoInterface) (h : dialOk ds rb) :
    rbsOfDial ds ≠ [] ∧ ∀ r ∈ rbsOfDial ds, r = rb := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro he
    have : GrpcDialOpt.rbsOf (.resolvers [rb]) = [] := by
      unfold rbsOfDial at he
      exact List.flatMap_eq_nil_iff.1 he _ h2
    simp [GrpcDialOpt.rbsOf] at this
  · intro r hr
    unfold rbsOfDial at hr
    obtain ⟨x, hx, hrx⟩ := List.mem_flatMap.1 hr
    cases x with
    | resolvers rbs => rw [h1 rbs hx] at hrx; simpa [GrpcDialOpt.rbsOf] using hrx
    | _ => simp [GrpcDialOpt.rbsOf] at hrx

/-- A dial with no `WithResolvers` has none. -/
theorem rbsOfDial_none (ds : List GrpcDialOpt) (h : ∀ rbs, GrpcDialOpt.resolvers rbs ∉ ds) :
    rbsOfDial ds = [] := by
  unfold rbsOfDial
  rw [List.flatMap_eq_nil_iff]
  intro x hx
  cases x with
  | resolvers rbs => exact absurd hx (h rbs)
  | _ => rfl

/-- The default scheme after the options is a lower-case scheme, if every one they set is. -/
theorem dialOptsAfter_schemeOk (ds : List GrpcDialOpt) (d : google_golang_org.grpc.dialOptions)
    (h : dialOptsAfter ds d) (hs : ∀ s, GrpcDialOpt.defaultScheme s ∈ ds → grpcSchemeOk s) :
    grpcSchemeOk d.defaultScheme' := by
  rw [h.2.2.2.1]
  cases hl : (ds.filterMap GrpcDialOpt.schemeOf).getLast? with
  | none => unfold grpcSchemeOk; refine ⟨by simp, ?_, ?_⟩ <;> decide
  | some s =>
    simp only [Option.getD_some]
    apply hs
    have hm := List.mem_of_getLast? hl
    obtain ⟨x, hx, hxs⟩ := List.mem_filterMap.1 hm
    cases x <;> simp [GrpcDialOpt.schemeOf] at hxs
    subst hxs; exact hx

/-- The transport credentials after the options are none or grpc's insecure ones. -/
theorem dialOptsAfter_creds (ds : List GrpcDialOpt) (d : google_golang_org.grpc.dialOptions)
    (h : dialOptsAfter ds d) (hc : dialCredsInsecure ds) :
    d.copts'.TransportCredentials' = GoInterface.nil ∨ insecureCredsIs d.copts'.TransportCredentials' := by
  have h3 := h.2.2.1
  cases hl : (ds.filterMap GrpcDialOpt.credsSetOf).getLast? with
  | none => rw [hl] at h3; left; exact h3
  | some o =>
    rw [hl] at h3
    cases o with
    | none => right; exact h3
    | some c => right; simp only [credsAfter] at h3; rw [h3]; exact hc c hl

/-- With insecure credentials set (`dialInsecure`), they are grpc's insecure ones. -/
theorem dialOptsAfter_insecure (ds : List GrpcDialOpt) (d : google_golang_org.grpc.dialOptions)
    (h : dialOptsAfter ds d) (hc : dialInsecure ds) :
    insecureCredsIs d.copts'.TransportCredentials' := by
  have h3 := h.2.2.1
  unfold dialInsecure at hc
  rw [hc] at h3
  exact h3

/-- Insecure credentials are not `nil`. -/
theorem insecureCredsIs_ne_nil (c : GoInterface) (h : insecureCredsIs c) : c ≠ GoInterface.nil := by
  obtain ⟨v, -, rfl⟩ := h
  simp [interface.mkOk]

/-- The unary interceptor the options leave is `unaryIntOf (unaryIcsOf ds)`. -/
theorem dialOptsAfter_unary (ds : List GrpcDialOpt) (d : google_golang_org.grpc.dialOptions)
    (h : dialOptsAfter ds d) : (unaryIcsOf ds).length ≤ 1 ∧ d.unaryInt' = unaryIntOf (unaryIcsOf ds) := by
  rw [h.1]
  unfold unaryIcsOf
  cases (ds.filterMap GrpcDialOpt.unaryOf).getLast? <;> simp [unaryIntOf]

end defs

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section wp
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **One dial option's closure applied** (`opt.apply(&cc.dopts)`): the resolvers and the per-RPC
credentials grow by what the descriptor adds, and the options are those it sets
(`dialOptSets`, `dialOptsKeep`). -/
theorem dialOptFnOk_wp (f : GoFunc) (x : GrpcDialOpt) (p : Loc)
    (d : google_golang_org.grpc.dialOptions) (rs cs : List GoInterface) :
    {{ (dialOptFnOk (GF := GF) f x ∗ p ↦ d ∗ d.resolvers' ↦* rs ∗
        ownSliceCap GoInterface d.resolvers' (DFrac.own 1) ∗ d.copts'.PerRPCCredentials' ↦* cs ∗
        ownSliceCap GoInterface d.copts'.PerRPCCredentials' (DFrac.own 1) : IProp GF) }}
      (App (Val #f) (Val #p))
    {{ (d' : google_golang_org.grpc.dialOptions), RET #();
        p ↦ d' ∗ d'.resolvers' ↦* (rs ++ x.rbsOf) ∗
        ownSliceCap GoInterface d'.resolvers' (DFrac.own 1) ∗
        d'.copts'.PerRPCCredentials' ↦* (cs ++ x.credsOf.toList) ∗
        ownSliceCap GoInterface d'.copts'.PerRPCCredentials' (DFrac.own 1) ∗
        ⌜dialOptSets x d' ∧ dialOptsKeep x d d'⌝ }} := by
  cases x
  case resolvers rbs =>
    wp_start_folded as ⟨#Hf, Hp, Hr, Hrc, Hc, Hcc⟩
    iunfold dialOptFnOk at Hf
    iapply Hf $$ %p %d %rs %Φ Hp Hr Hrc
    inext
    iintro %d' Hp' Hr' Hrc' %Hk
    have hc : d'.copts'.PerRPCCredentials' = d.copts'.PerRPCCredentials' := by
      unfold dialOptsKeep at Hk; rw [Hk]; rfl
    iapply HΦ $$ %d'
    rw [hc]
    simp only [GrpcDialOpt.rbsOf, GrpcDialOpt.credsOf, Option.toList_none, List.append_nil]
    iframe
    ipureintro; exact ⟨trivial, Hk⟩
  case perRPCCreds pc =>
    wp_start_folded as ⟨#Hf, Hp, Hr, Hrc, Hc, Hcc⟩
    iunfold dialOptFnOk at Hf
    iapply Hf $$ %p %d %cs %Φ Hp Hc Hcc
    inext
    iintro %d' Hp' Hc' Hcc' %Hk
    have hr : d'.resolvers' = d.resolvers' := by
      unfold dialOptsKeep at Hk; rw [Hk]; rfl
    iapply HΦ $$ %d'
    rw [hr]
    simp only [GrpcDialOpt.rbsOf, GrpcDialOpt.credsOf, Option.toList_some, List.append_nil]
    iframe
    ipureintro; exact ⟨trivial, Hk⟩
  all_goals (
    wp_start_folded as ⟨#Hf, Hp, Hr, Hrc, Hc, Hcc⟩
    iunfold dialOptFnOk at Hf
    iapply Hf $$ %p %d %Φ Hp
    inext
    iintro %d' Hp' %Hk
    obtain ⟨hs, hk⟩ := Hk
    have hr : d'.resolvers' = d.resolvers' := by
      unfold dialOptsKeep at hk; rw [hk]; rfl
    have hc : d'.copts'.PerRPCCredentials' = d.copts'.PerRPCCredentials' := by
      unfold dialOptsKeep at hk; rw [hk]; rfl
    iapply HΦ $$ %d'
    rw [hr, hc]
    simp only [GrpcDialOpt.rbsOf, GrpcDialOpt.credsOf, Option.toList_none, List.append_nil]
    iframe
    ipureintro; exact ⟨hs, hk⟩)

/-- **grpc's `passthrough` builder builds, at a parsed target whose endpoint is not empty and among `addrs`, a resolver
of addresses among `addrs`** (`connBuilderOk`, with no builder state). -/
theorem connBuilderOk_passthrough
    (wp_ptBuild : grpc.internal.resolver.passthrough.passthroughBuilder.Build.spec (GF := GF) (hG := hG))
    (p : Loc) (pt : google_golang_org.grpc.resolver.Target) (addrs : List GoString)
    (hne : targetEndpoint pt ≠ []) (h : targetEndpoint pt ∈ addrs) :
    isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.resolver.passthrough ⊢
      connBuilderOk (interface.mkOk (go.GoType.PointerType
        google_golang_org.grpc.internal.resolver.passthrough.passthroughBuilder.ty) #p) pt addrs
        iprop(True) := by
  iintro #Hpt
  iunfold connBuilderOk
  iexists _
  isplitr
  · ipureintro; rfl
  iintro !> %ccv %opts %Φ !> ⟨-, #Hccv⟩ HΦ
  wp_apply (wp_ptBuild p pt ccv opts addrs) $$ [] as %res %err ⟨%Hnil, Hr⟩
  · iframe #; ipureintro; exact h
  iapply HΦ
  icases Hr with (⟨%He, HB⟩ | ⟨%e, %He, #Hs⟩)
  · isplitr
    · ipureintro; exact He
    iapply HB
    itrivial
  · exact absurd (He.symm.trans (Hnil hne)) (by simp)

/-- A string points-to in a quarter and three quarters (the pin's share and the read-only rest). -/
theorem strPointsto_quarter_split (l : Loc) (v : GoString) :
    typedPointsto (GF := GF) l v (DFrac.own 1) ⊢
      typedPointsto l v (DFrac.own Qp.quarter) ∗ typedPointsto l v (DFrac.own Qp.threeQuarters) := by
  have h := typedPointsto_frac_add (GF := GF) l v Qp.quarter Qp.threeQuarters
  rw [Qp.quarter_add_threeQuarters] at h
  exact h.1

/-- A map made by `make` is not `nil`. -/
theorem ownMap_ne_null (m : Loc) (M : GMap Loc Unit) :
    (m ↦$ M : IProp GF) ⊢ m ↦$ M ∗ ⌜m ≠ zero_val GoMap⌝ := by
  rw [ownMap_unseal]; unfold ownMapDef
  iintro ⟨%mv, %ps, Hown, %Hr⟩
  icases heapPointsto_non_null_dup _ _ _ $$ Hown with ⟨Hown, %Hnn⟩
  isplitl [Hown]
  · iexists mv, ps; iframe; ipureintro; exact Hr
  · ipureintro; exact Hnn

/-- A string points-to's fraction is at most one. -/
theorem strPointsto_frac_valid (l : Loc) (v : GoString) (q : Qp) :
    typedPointsto (GF := GF) l v (DFrac.own q) ⊢ ⌜q.val ≤ 1⌝ := by
  rw [typedPointsto_unseal]; unfold typedPointstoWrap
  have e : typedPointstoDef (GF := GF) l v (DFrac.own q) = heapPointsto l (DFrac.own q) #v := rfl
  rw [e]
  iintro ⟨H, -⟩
  iapply heapPointsto_frac_valid
  iexact H

/-- **Two pins of one connection are at the same names** (`grpcConnPin`: each holds three quarters of
the connection's `target` field, so the invariants of two pins at disjoint namespaces cannot both be
opened). -/
theorem grpcConnPin_agree (conn : Loc) (γ γ' : GrpcConnNames) :
    grpcConnPin (GF := GF) conn γ -∗ grpcConnPin conn γ' ={↑grpcConnN}=∗
      ⌜γ.fresh = γ'.fresh ∧ γ.creds = γ'.creds⌝ := by
  iintro #H1 #H2
  by_cases h : γ.fresh = γ'.fresh ∧ γ.creds = γ'.creds
  · imodintro; ipureintro; exact h
  have hdisj : (↑(grpcConnPinN γ) : CoPset) ## ↑(grpcConnPinN γ') := by
    unfold grpcConnPinN
    by_cases hf : γ.fresh = γ'.fresh
    · have hc : γ.creds ≠ γ'.creds := fun hc => h ⟨hf, hc⟩
      rw [hf]; exact ndot_ne_disjoint _ hc
    · exact ndot_preserve_disjoint_l _ (ndot_preserve_disjoint_r _ (ndot_ne_disjoint _ hf))
  have hs1 : (↑(grpcConnPinN γ) : CoPset) ⊆ ↑grpcConnN := by
    unfold grpcConnPinN
    exact nclose_subseteq' _ (nclose_subseteq' _ (nclose_subseteq _ _))
  have hs2 : (↑(grpcConnPinN γ') : CoPset) ⊆ ↑grpcConnN \ ↑(grpcConnPinN γ) := by
    intro p hp
    refine CoPset.in_diff.2 ⟨?_, fun h1 => hdisj p ⟨h1, hp⟩⟩
    have h3 : (↑(grpcConnPinN γ') : CoPset) ⊆ ↑grpcConnN := by
      unfold grpcConnPinN
      exact nclose_subseteq' _ (nclose_subseteq' _ (nclose_subseteq _ _))
    exact h3 p hp
  unfold grpcConnPin
  imod (inv_acc hs1) $$ H1 with ⟨Hb1, -⟩
  imod (inv_acc hs2) $$ H2 with ⟨Hb2, -⟩
  icases Hb1 with ⟨%t1, Ht1⟩
  icases Hb2 with ⟨%t2, Ht2⟩
  imod Ht1 with Ht1
  imod Ht2 with Ht2
  icombine Ht1 Ht2 gives %Heq
  subst Heq
  ihave Hs := (typedPointsto_frac_add (GF := GF) _ t1 Qp.threeQuarters Qp.threeQuarters).2 $$ [Ht1 Ht2]
  · isplitl [Ht1]
    · iexact Ht1
    · iexact Ht2
  ihave %hv := strPointsto_frac_valid _ _ _ $$ Hs
  exfalso
  simp only [Qp.val_add, Qp.val_threeQuarters] at hv
  grind

/-- The stream chain `chainStreamClientInterceptors` leaves, over the options' stream interceptor. -/
theorem streamChainIs_of_after (ds : List GrpcDialOpt) (d : google_golang_org.grpc.dialOptions)
    (sv : GoFunc) (h : dialOptsAfter ds d) :
    streamChainIs (GF := GF) sv (some d.streamInt') ⊢ streamChainIs sv (streamIcOf ds) := by
  unfold streamIcOf
  rw [h.2.1]
  cases hl : (ds.filterMap GrpcDialOpt.streamOf).getLast? with
  | none =>
    simp only [Option.getD_none]
    unfold streamChainIs
    iintro (⟨-, %H⟩ | ⟨%H, -⟩)
    · ipureintro; exact H
    · exact absurd rfl H
  | some si =>
    simp only [Option.getD_some]
    iintro H
    iexact H

/-- The pin of a connection's core. -/
theorem grpcConnCore_pin (conn : Loc) (γ : GrpcConnNames) (addrs : List GoString) (ics : List GoFunc)
    (dopts : List GoInterface) (Ok : IProp GF → Prop) :
    grpcConnCore (GF := GF) conn γ addrs ics dopts Ok ⊢ grpcConnPin conn γ := by
  iintro #Hc
  iunfold grpcConnCore at Hc
  icases Hc with ⟨%t, %pt, %au, %d, %rb, %ctx, %cancel, %csm, %kp, %pcs, %S, -, -, -, -, -, -, -, -, -,
    -, -, -, -, #Hpin, -⟩
  iexact Hpin

/-- **`NewClient`'s release** (the wand of its post): given back the token of the connection
(`grpcConnFresh`, at some names, which the pins show are its own), the connection (`grpcConn`, the
token discarded), what its per-RPC credentials return (`connCredsOk`: with one, its contract `Q`, saved
at the connection's names) and its options (`grpcConnOpts`). -/
theorem grpcConn_release (conn : Loc) (γ : GrpcConnNames) (addrs : List GoString)
    (ds : List GrpcDialOpt) (Ok : IProp GF → Prop) (Q : GrpcMd → IProp GF) (noErr : Prop)
    (d : google_golang_org.grpc.dialOptions) :
    grpcConnCore (GF := GF) conn γ addrs (unaryIcsOf ds) [] Ok -∗
    structFieldRef google_golang_org.grpc.ClientConn go!"dopts" conn ↦□ d -∗
    ⌜(unaryIcsOf ds).length ≤ 1 ∧ d.unaryInt' = unaryIntOf (unaryIcsOf ds)⌝ -∗
    d.copts'.PerRPCCredentials' ↦*□ credsOfDial ds -∗
    streamChainIs d.streamInt' (streamIcOf ds) -∗
    (⌜credsOfDial ds = []⌝ ∨
      (∃ pc : GoInterface, ⌜credsOfDial ds = [pc]⌝ ∗
        savedPredOwn γ.creds DFrac.discard (fun c => Q (credsMdOf c))) ∨
      ⌜2 ≤ (credsOfDial ds).length⌝) -∗
    (grpcConnFresh conn addrs noErr ={↑grpcConnN}=∗
      grpcConn conn addrs (unaryIcsOf ds) [] Ok ∗ connCredsOk conn (credsOfDial ds) Q ∗
        grpcConnOpts conn (connOptsOf ds)) := by
  iintro #Hcore #Hd %Hu #Hpcs #Hsc #Hcr Hfr
  ihave #Hpin := grpcConnCore_pin $$ Hcore
  iunfold grpcConnFresh at Hfr
  icases Hfr with ⟨%γ', %ics', %dopts', %Ok', #Hcore', Htok, -⟩
  ihave #Hpin' := grpcConnCore_pin $$ Hcore'
  imod grpcConnPin_agree conn γ γ' $$ Hpin Hpin' with %Hag
  obtain ⟨hf, hc⟩ := Hag
  imod dghostVar_persist γ'.fresh 1 () $$ Htok with #Htok
  rw [← hf]
  isplitl []
  · iunfold grpcConn
    iexists γ
    iframe #
  isplitl []
  · -- what the credentials return
    unfold connCredsOk
    split
    · rename_i hn
      iintro !> %cm !> #Hy
      iunfold credsYield at Hy
      iunfold credsYieldRaw at Hy
      icases Hy with ⟨%d', %pcs', #Hd', #Hpcs', Harm⟩
      icombine Hd Hd' gives %Heq
      subst Heq
      ihave %Hpe := ownSlice_agree _ _ _ _ _ $$ Hpcs Hpcs'
      rw [hn] at Hpe
      subst Hpe
      icases Harm with (%Ha | ⟨%Ha, -⟩ | %Ha)
      · ipureintro; exact Ha.2
      · simp at Ha
      · simp at Ha
    · rename_i pc hn
      iintro !> %cm !> #Hy
      iunfold credsYield at Hy
      iunfold credsYieldRaw at Hy
      icases Hy with ⟨%d', %pcs', #Hd', #Hpcs', Harm⟩
      icombine Hd Hd' gives %Heq
      subst Heq
      ihave %Hpe := ownSlice_agree _ _ _ _ _ $$ Hpcs Hpcs'
      rw [hn] at Hpe
      subst Hpe
      icases Harm with (%Ha | ⟨-, %γ'', %c, %Q'', %Hcm, #Hpin'', #Hsp'', #HQ''⟩ | %Ha)
      · simp at Ha
      · imod grpcConnPin_agree conn γ γ'' $$ Hpin Hpin'' with %Hag'
        obtain ⟨-, hc'⟩ := Hag'
        icases Hcr with (%Hn | ⟨%pc', %Hn, #Hsp⟩ | %Hn)
        · rw [hn] at Hn; simp at Hn
        · rw [hc']
          ihave #Heq := saved_pred_agree γ''.creds DFrac.discard DFrac.discard Q''
            (fun c => Q (credsMdOf c)) c $$ Hsp'' Hsp
          imodintro
          inext
          iintro !>
          ihave Hiff := internalEq_iff _ _ $$ Heq
          icases Hiff with ⟨Hiff, -⟩
          rw [Hcm]
          iapply Hiff
          iexact HQ''
        · rw [hn] at Hn; simp at Hn
      · simp at Ha
    · itrivial
  · iunfold grpcConnOpts
    iintro !>
    iunfold grpcConnOptsRaw
    iexists d
    simp only [connOptsOf]
    iframe #
    ipureintro; exact Hu

end wp

end EtcdGrove
end Perennial
