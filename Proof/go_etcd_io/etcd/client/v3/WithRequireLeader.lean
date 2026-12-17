/-
Proof of `Spec/go_etcd_io/etcd/client/v3/WithRequireLeader.lean` over the translated body
(`client/v3/ctx.go:28-38`; pinEr, 2026-12-16: until then from the trust-boundary axiom
`WithRequireLeader.implOk`, etcd-grove#94 N6): `FromOutgoingContext(ctx)`; with none,
`Pairs(MetadataRequireLeaderKey, MetadataHasLeader)`, else `md.Copy()` and
`copied.Set(MetadataRequireLeaderKey, MetadataHasLeader)`; then `NewOutgoingContext(ctx, …)`, a `*valueCtx`
over `ctx` at grpc's `mdOutgoingKey{}`, whose `rawMD` holds the map frozen read-only
(`metadata.builtRawMD_of_map`): `Done()`, `Err()`, `Deadline()` promoted (`wp_valueCtx_*`), the other keys
the parent's (`ctxValue_valueCtx`), a context over a context (`isContext_valueCtx_notIntPtr`), and over
`Background()` a parent `WithCancel` takes as never done (`wp_WithCancel_ctxBg`). Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.WithRequireLeader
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

open Iris Iris.BI Iris.ProofMode

/-- The require-leader key is lower case. -/
theorem lowerKey_hasleader : metadata.lowerKey go!"hasleader" := by
  unfold metadata.lowerKey; decide

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **What the result of `NewOutgoingContext(ctx, md)` is**: the post of `WithRequireLeader.spec`, of the
`*valueCtx` at `q` over `ctx` at grpc's key, with some outgoing metadata. -/
theorem WithRequireLeader.post_of_valueCtx [_root_.Perennial.context.Assumptions] (ctx : GoInterfaceOk)
    (q : Loc) (vv : GoInterface) (f : GoString → Option (List GoString)) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      _root_.Perennial.context.vctxField q ↦□ (GoInterface.ok ctx) ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□ metadata.mdOutgoingKeyAny ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ vv ∗
      metadata.outMD (vctxVal q) (some f) ⊢
      □ (∀ Φ : val → IProp GF,
          WP (App (Val #(methods ctx.ty go!"Done" ctx.v)) (Val #())) {{ Φ }} -∗
          WP (App (Val #(methods (vctxVal q).ty go!"Done" (vctxVal q).v)) (Val #())) {{ Φ }}) ∗
      □ (∀ Φ : val → IProp GF,
          WP (App (Val #(methods ctx.ty go!"Err" ctx.v)) (Val #())) {{ Φ }} -∗
          WP (App (Val #(methods (vctxVal q).ty go!"Err" (vctxVal q).v)) (Val #())) {{ Φ }}) ∗
      metadata.outgoingCtxOkC (vctxVal q) ∗
      □ (∀ (k : GoInterface) (R : GoInterface → Prop),
          ⌜∀ k' : GoInterfaceOk, k = GoInterface.ok k' →
            k'.ty ≠ google_golang_org.grpc.metadata.mdOutgoingKey.ty⌝ -∗
          _root_.Perennial.context.ctxValue ctx k R -∗
          _root_.Perennial.context.ctxValue (vctxVal q) k R) ∗
      □ (∀ cd : _root_.Perennial.context.ContextDesc (IProp GF),
          _root_.Perennial.context.isContext ctx cd -∗
          _root_.Perennial.context.isContext (vctxVal q) cd) ∗
      □ (∀ Φ : val → IProp GF,
          WP (App (Val #(methods ctx.ty go!"Deadline" ctx.v)) (Val #())) {{ Φ }} -∗
          WP (App (Val #(methods (vctxVal q).ty go!"Deadline" (vctxVal q).v)) (Val #())) {{ Φ }}) := by
  iintro ⟨#Pctx, #Hf, #Hk, #Hv, #Ho⟩
  isplitl []
  · iintro !> %Φ H
    iapply _root_.Perennial.context.wp_valueCtx_Done q ctx $$ Hf
    iexact H
  isplitl []
  · iintro !> %Φ H
    iapply _root_.Perennial.context.wp_valueCtx_Err q ctx $$ Hf
    iexact H
  isplitl []
  · iapply metadata.outgoingCtxOkC_of_outMD; iexact Ho
  isplitl []
  · iintro !> %k %R %hk Hc
    iapply _root_.Perennial.context.ctxValue_valueCtx q ctx metadata.mdOutgoingKeyAny vv k R
    iframe Hf Hk Hv
    isplitl []
    · iapply _root_.Perennial.context.keyEqOk_of_ty_ne
      intro ki kk h1 h2
      rw [h1] at hk
      simp only [metadata.mdOutgoingKeyAny, interface.mkOk, GoInterface.ok.injEq] at h2
      subst h2
      exact hk ki rfl
    have hne : k ≠ metadata.mdOutgoingKeyAny := by
      intro h
      exact hk _ h rfl
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
    iexact Hc
  isplitl []
  · iintro !> %cd #Hc
    iapply _root_.Perennial.context.isContext_valueCtx_notIntPtr q ctx metadata.mdOutgoingKeyAny vv cd
      metadata.mdOutgoingKey_notIntPtr
    iframe #
  · iintro !> %Φ H
    iapply _root_.Perennial.context.wp_valueCtx_Deadline q ctx $$ Hf
    iexact H

set_option maxHeartbeats 1000000 in
theorem WithRequireLeader.wp_proof [_root_.Perennial.context.Assumptions]
    (wp_FromOutgoing : metadata.FromOutgoingContext.spec (GF := GF) (hG := hG))
    (wp_Copy : metadata.MD.Copy.spec (GF := GF) (hG := hG))
    (wp_Set : metadata.MD.Set.spec (GF := GF) (hG := hG))
    (wp_Pairs : metadata.Pairs.spec (GF := GF) (hG := hG))
    (wp_NewOut : metadata.NewOutgoingContext.spec (GF := GF) (hG := hG)) :
    WithRequireLeader.spec (GF := GF) (hG := hG) := by
  intro ctx s
  wp_start as #Hpre
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pmd : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.metadata $$ []
  · iPkgInit
  ihave #Prp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave #Pver : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version $$ []
  · iPkgInit
  ihave ⟨-, #Hkey, #Hval, -⟩ := clientMdKeys_of_init $$ [$Prp $Pver]
  ihave #Hom : (∃ md, metadata.outMD ctx md) $$ []
  · icases Hpre with (#Hw | %Hbg)
    · iapply context.watchCtx_outMD ctx s $$ Hw
    · subst Hbg
      iexists none
      iapply metadata.outMD_background
  icases Hom with ⟨%md, #Hom⟩
  iunfold metadata.outMD at Hom
  icases Hom with ⟨%v, #Hcv, #Hheld⟩
  ihave #Hva := context.valueAt_of_ctxValue ctx _ _ $$ [$Pctx $Hcv]
  -- the result: a `*valueCtx` over `ctx` holding a `rawMD` grpc made
  ihave HΦ' : iprop(∀ (q : Loc) (val : GoInterface) (f : GoString → Option (List GoString)),
      _root_.Perennial.context.vctxField q ↦□ (GoInterface.ok ctx) -∗
      structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□ metadata.mdOutgoingKeyAny -∗
      structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ val -∗
      metadata.outMD (vctxVal q) (some f) -∗
      Φ #(GoInterface.ok (vctxVal q))) $$ [HΦ]
  · iintro %q %val %f #Hf #Hk #Hv #Ho
    ihave ⟨#HD, #HE, #HO, #HCh, #HIc, #HDl⟩ :=
      WithRequireLeader.post_of_valueCtx ctx q val f $$ [$Pctx $Hf $Hk $Hv $Ho]
    iapply HΦ
    iframe HD HE HO HCh HIc HDl
    isplitl []; · ipureintro; rfl
    isplitl []; · ipureintro; exact _root_.Perennial.context.ptrValueCtx_ne_stopCtx
    iintro %hbg
    subst hbg
    iintro !> %Φ2 !> #Pc2 HΦ2
    wp_apply (_root_.Perennial.context.wp_WithCancel_ctxBg (vctxVal q) iprop(True)) $$ []
      as %ctx' %γ' %cancel ⟨#Hcs, #Hic, #Hicc, #Hfrom⟩
    · (try iframe Pc2)
      unfold _root_.Perennial.context.ctxBg
      iexists 1
      unfold _root_.Perennial.context.ctxBgN
      iright
      iexists q, _root_.Perennial.context.backgroundCtxVal,
        ⟨google_golang_org.grpc.metadata.mdOutgoingKey.ty,
          #(zero_val google_golang_org.grpc.metadata.mdOutgoingKey)⟩, val
      isplitl []; · ipureintro; rfl
      iframe Hf Hk Hv
      unfold _root_.Perennial.context.ctxBgN
      ipureintro; left; rfl
    iapply HΦ2
    iunfold _root_.Perennial.context.isCancelCtxCtx at Hicc
    icases Hicc with ⟨%pc, %hpc, -⟩
    isplitl []; · ipureintro; rw [hpc]
    iframe Hcs Hic
    ihave #HL : context.libCtxOkC (vctxVal q) $$ []
    · iapply context.libCtxOkC_of_bgOther
      iframe HCh HO
    ihave #HL' := context.libCtxOkC_from (vctxVal q) ctx' $$ [$Hfrom $HL]
    isplitl []
    · iapply context.libCtxOk_of_libCtxOkC; iframe #
    · iapply metadata.outgoingCtxOkC_from; iframe #
  wp_auto
  wp_apply wp_FromOutgoing ctx v md $$ [$Pmd $Hva $Hheld] as %out %ok Hres
  icases Hres with (⟨%Hok', %Hmd⟩ | ⟨%m, %V, %Hp, Hm, Hvs⟩)
  · -- no outgoing metadata: `Pairs(hasleader, true)`
    subst Hok' Hmd
    try wp_auto
    wp_apply wp_slice_literal (V := GoString) [go!"hasleader", go!"true"]
    isplitr
    · ipureintro; rfl
    iintro %ksl ⟨Hksl, -⟩
    try wp_auto
    wp_apply (wp_Pairs _ _ go!"hasleader" go!"true" lowerKey_hasleader) $$ [$Pmd $Hksl]
      as %mp ⟨%s, -, Hmp, Hs, -⟩
    try wp_auto
    imod (ownMap_persist mp _ _) $$ Hmp with #Hmp
    imod (ownSlice_persist s _ _) $$ Hs with #Hs
    ihave #Hb := metadata.builtRawMD_of_map mp (<[go!"hasleader" := s]> ∅)
        (fun _ => [go!"true"]) (by
          intro k hk
          by_cases h : k = go!"hasleader"
          · subst h; exact lowerKey_hasleader
          · rw [GMap.lookup_insert_ne _ _ (Ne.symm h)] at hk; simp at hk) $$ [$Hmp]
    · iapply metadata.bigSepM_set ∅ go!"hasleader" s (fun _ => [go!"true"]) (fun _ => [go!"true"])
        (fun _ _ => rfl)
      iframe Hs
      iapply BigSepM.bigSepM_empty.2; iempintro
    wp_apply wp_NewOut ctx mp _ $$ [$Pmd $Hb] as %q ⟨#Hf, #Hk, #Hv, #Ho⟩
    try wp_auto
    iapply HΦ' $$ %q %_ %_ Hf Hk Hv Ho
  · -- `md.Copy()`, `Set(hasleader, true)`
    obtain ⟨rfl, rfl, Hlow⟩ := Hp
    try wp_auto
    wp_apply (metadata.MD.Copy.wp_ptr wp_Copy md_ptr _ out m (DFrac.own 1) V (DFrac.own 1))
      $$ [$Pmd $md $Hm $Hvs] as %cp ⟨md, -, -, %m', Hcp, %Hdom, Hvs'⟩
    try wp_auto
    wp_apply wp_slice_literal (V := GoString) [go!"true"]
    isplitr
    · ipureintro; rfl
    iintro %vsl ⟨Hvsl, -⟩
    try wp_auto
    wp_apply (wp_Set copied_ptr _ cp m' go!"hasleader" _ _ [go!"true"] lowerKey_hasleader
      (by simp)) $$ [$Pmd $copied $Hcp $Hvsl] as ⟨copied, Hcp, Hvsl⟩
    try wp_auto
    imod (ownMap_persist cp _ _) $$ Hcp with #Hcp
    imod (ownSlice_persist _ _ _) $$ Hvsl with #Hvsl
    imod (metadata.bigSepM_persist m' V) $$ Hvs' with #Hvs'
    ihave #Hb := metadata.builtRawMD_of_map cp (<[go!"hasleader" := _]> m')
        (fun k => if k = go!"hasleader" then [go!"true"] else V k) (by
          intro k hk
          by_cases h : k = go!"hasleader"
          · subst h; exact lowerKey_hasleader
          · rw [GMap.lookup_insert_ne _ _ (Ne.symm h), Hdom k] at hk; exact Hlow k hk) $$ [$Hcp]
    · iapply metadata.bigSepM_set m' go!"hasleader" _ V
        (fun k => if k = go!"hasleader" then [go!"true"] else V k)
        (fun k hk => by simp [hk])
      iframe Hvs'
      simp only [↓reduceIte]
      iexact Hvsl
    wp_apply wp_NewOut ctx cp _ $$ [$Pmd $Hb] as %q ⟨#Hf, #Hk, #Hv, #Ho⟩
    try wp_auto
    iapply HΦ' $$ %q %_ %_ Hf Hk Hv Ho

end proof

end EtcdGrove
end Perennial
