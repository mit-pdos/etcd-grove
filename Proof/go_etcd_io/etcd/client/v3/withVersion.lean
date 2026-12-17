/-
Proof of `Spec/go_etcd_io/etcd/client/v3/withVersion.lean` over the translated body (`client/v3/ctx.go:41-51`;
pinEr, 2026-12-16: until then from the trust-boundary axiom `withVersion.implOk`, etcd-grove#94 N6):
`FromOutgoingContext(ctx)`; with none, `Pairs(MetadataClientAPIVersionKey, APIVersion)`, else `md.Copy()` and
`copied.Set(MetadataClientAPIVersionKey, APIVersion)`; then `NewOutgoingContext(ctx, …)`, a `*valueCtx` over
`ctx` at grpc's `mdOutgoingKey{}` (`ctxOk_valueCtx`), whose `rawMD` holds the map frozen read-only
(`metadata.builtRawMD_of_map`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.withVersion
public import Spec.google_golang_org.grpc.metadata.FromOutgoingContext
public import Spec.google_golang_org.grpc.metadata.MD__Set
public import Spec.google_golang_org.grpc.metadata.Pairs
public import Spec.google_golang_org.grpc.metadata.NewOutgoingContext
public import Proof.google_golang_org.grpc.metadata.CopyPtr
public import Proof.go_etcd_io.etcd.client.v3.CtxOkValueCtx

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.cache.v3 (statusErrOk)

/-- The API version's key is lower case. -/
theorem lowerKey_clientAPIVersion : metadata.lowerKey go!"client-api-version" := by
  unfold metadata.lowerKey; decide

/-- `Pairs(k, v)`'s view is `mdSet none k [v]`. -/
theorem view_pairs (k v : GoString) (s : GoSlice) :
    some (fun k' => ((<[k := s]> (∅ : GMap GoString GoSlice)) !! k').map fun _ => [v]) =
      metadata.mdSet none k [v] := by
  unfold metadata.mdSet
  congr 1
  funext k'
  by_cases h : k' = k
  · subst h; simp
  · rw [GMap.lookup_insert_ne _ _ (Ne.symm h)]; simp [h]

/-- `copied.Set(k, [v])`'s view, `copied` a copy of the map `FromOutgoingContext` returned. -/
theorem view_set (m m' : GMap GoString GoSlice) (V : GoString → List GoString) (k v : GoString)
    (s : GoSlice) (hdom : ∀ k, (m' !! k).isSome = (m !! k).isSome) :
    some (fun k' => ((<[k := s]> m') !! k').map fun _ => if k' = k then [v] else V k') =
      metadata.mdSet (some fun k => (m !! k).map fun _ => V k) k [v] := by
  unfold metadata.mdSet
  congr 1
  funext k'
  by_cases h : k' = k
  · subst h; simp
  · rw [GMap.lookup_insert_ne _ _ (Ne.symm h)]
    simp only [h, ↓reduceIte, Option.bind_some]
    have := hdom k'
    cases h1 : m' !! k' <;> cases h2 : m !! k' <;> simp_all

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

set_option maxHeartbeats 1000000 in
theorem withVersion.wp_proof [_root_.Perennial.context.Assumptions]
    (wp_FromOutgoing : metadata.FromOutgoingContext.spec (GF := GF) (hG := hG))
    (wp_Copy : metadata.MD.Copy.spec (GF := GF) (hG := hG))
    (wp_Set : metadata.MD.Set.spec (GF := GF) (hG := hG))
    (wp_Pairs : metadata.Pairs.spec (GF := GF) (hG := hG))
    (wp_NewOut : metadata.NewOutgoingContext.spec (GF := GF) (hG := hG)) :
    withVersion.spec (GF := GF) (hG := hG) := by
  intro ctx cd md
  wp_start as ⟨#Hok, #Hom⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pmd : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.metadata $$ []
  · iPkgInit
  ihave #Prp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave #Pver : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version $$ []
  · iPkgInit
  ihave ⟨#Hkey, -, -, %av, #Hav⟩ := clientMdKeys_of_init $$ [$Prp $Pver]
  ihave #Hom' := Hom
  iunfold metadata.outMD at Hom'
  icases Hom' with ⟨%v, #Hcv, #Hheld⟩
  ihave #Hva := context.valueAt_of_ctxValue ctx _ _ $$ [$Pctx $Hcv]
  -- the result: a `*valueCtx` over `ctx` holding a `rawMD` grpc made with the view `f`
  ihave HΦ' : iprop(∀ (q : Loc) (val : GoInterface) (f : GoString → Option (List GoString)),
      _root_.Perennial.context.vctxField q ↦□ (GoInterface.ok ctx) -∗
      structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□ metadata.mdOutgoingKeyAny -∗
      structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ val -∗
      metadata.outMD (vctxVal q) (some f) -∗
      ⌜some f = metadata.mdSet md go!"client-api-version" [av]⌝ -∗
      Φ #(GoInterface.ok (vctxVal q))) $$ [HΦ]
  · iintro %q %val %f #Hf #Hk #Hv #Ho %hf
    iapply HΦ
    iexists vctxVal q, cd.Values
    isplitl []; · ipureintro; rfl
    isplitl []; · ipureintro; rfl
    isplitl []
    · iapply ctxOk_valueCtx q ctx metadata.mdOutgoingKeyAny val cd metadata.mdOutgoingKey_notIntPtr
      iframe #
      iapply metadata.outgoingCtxOkC_of_outMD; iexact Ho
    iexists av
    rw [← hf]
    iexact Ho
  wp_auto
  wp_apply wp_FromOutgoing ctx v md $$ [$Pmd $Hva $Hheld] as %out %ok Hres
  icases Hres with (⟨%Hok', %Hmd⟩ | ⟨%m, %V, %Hp, Hm, Hvs⟩)
  · -- no outgoing metadata: `Pairs(k, APIVersion)`
    subst Hok' Hmd
    wp_auto
    wp_apply wp_slice_literal (V := GoString) [go!"client-api-version", av]
    isplitr
    · ipureintro; rfl
    iintro %ksl ⟨Hksl, -⟩
    wp_auto
    wp_apply (wp_Pairs _ _ go!"client-api-version" av lowerKey_clientAPIVersion) $$ [$Pmd $Hksl]
      as %mp ⟨%s, -, Hmp, Hs, -⟩
    try wp_auto
    imod (ownMap_persist mp _ _) $$ Hmp with #Hmp
    imod (ownSlice_persist s _ _) $$ Hs with #Hs
    ihave #Hb := metadata.builtRawMD_of_map mp (<[go!"client-api-version" := s]> ∅)
        (fun _ => [av]) (by
          intro k hk
          by_cases h : k = go!"client-api-version"
          · subst h; exact lowerKey_clientAPIVersion
          · rw [GMap.lookup_insert_ne _ _ (Ne.symm h)] at hk; simp at hk) $$ [$Hmp]
    · iapply metadata.bigSepM_set ∅ go!"client-api-version" s (fun _ => [av]) (fun _ => [av])
        (fun _ _ => rfl)
      iframe Hs
      iapply BigSepM.bigSepM_empty.2; iempintro
    wp_apply wp_NewOut ctx mp _ $$ [$Pmd $Hb] as %q ⟨#Hf, #Hk, #Hv, #Ho⟩
    try wp_auto
    iapply HΦ' $$ %q %_ %_ Hf Hk Hv Ho
    ipureintro; exact view_pairs _ _ s
  · -- `md.Copy()`, `Set(k, APIVersion)`
    obtain ⟨rfl, rfl, Hlow⟩ := Hp
    wp_auto
    wp_apply (metadata.MD.Copy.wp_ptr wp_Copy md_ptr _ out m (DFrac.own 1) V (DFrac.own 1))
      $$ [$Pmd $md $Hm $Hvs] as %cp ⟨md, -, -, %m', Hcp, %Hdom, Hvs'⟩
    try wp_auto
    wp_apply wp_slice_literal (V := GoString) [av]
    isplitr
    · ipureintro; rfl
    iintro %vsl ⟨Hvsl, -⟩
    wp_auto
    wp_apply (wp_Set copied_ptr _ cp m' go!"client-api-version" _ _ [av] lowerKey_clientAPIVersion
      (by simp)) $$ [$Pmd $copied $Hcp $Hvsl] as ⟨copied, Hcp, Hvsl⟩
    try wp_auto
    imod (ownMap_persist cp _ _) $$ Hcp with #Hcp
    imod (ownSlice_persist _ _ _) $$ Hvsl with #Hvsl
    imod (metadata.bigSepM_persist m' V) $$ Hvs' with #Hvs'
    ihave #Hb := metadata.builtRawMD_of_map cp (<[go!"client-api-version" := _]> m')
        (fun k => if k = go!"client-api-version" then [av] else V k) (by
          intro k hk
          by_cases h : k = go!"client-api-version"
          · subst h; exact lowerKey_clientAPIVersion
          · rw [GMap.lookup_insert_ne _ _ (Ne.symm h), Hdom k] at hk; exact Hlow k hk) $$ [$Hcp]
    · iapply metadata.bigSepM_set m' go!"client-api-version" _ V
        (fun k => if k = go!"client-api-version" then [av] else V k)
        (fun k hk => by simp [hk])
      iframe Hvs'
      simp only [↓reduceIte]
      iexact Hvsl
    wp_apply wp_NewOut ctx cp _ $$ [$Pmd $Hb] as %q ⟨#Hf, #Hk, #Hv, #Ho⟩
    try wp_auto
    iapply HΦ' $$ %q %_ %_ Hf Hk Hv Ho
    ipureintro; exact view_set m m' V _ av _ Hdom

end proof

end EtcdGrove
end Perennial
