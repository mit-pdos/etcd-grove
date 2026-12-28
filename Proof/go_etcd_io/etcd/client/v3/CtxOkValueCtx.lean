/-
**What `withVersion` and `WithRequireLeader` need of the `*valueCtx` grpc's `NewOutgoingContext` returns**
(pinEr, 2026-12-16; `client/v3/ctx.go:28-51`, both over their translated bodies):

* `ctxOk_valueCtx`: a `*valueCtx` at a key that is no `*int` over a `ctxOk` parent is `ctxOk` at the
  parent's descriptor, each of `ctxOk`'s three cases carried by its own law (Perennial's
  `isContext_valueCtx_notIntPtr`, which needs no `innerCancelCtx` since perennial#756; `Done()`, `Err()`
  and `Deadline()` promoted from the embedded parent, `wp_valueCtx_*`; `Value(&cancelCtxKey)` in the chain
  form, `ctxValue_valueCtx`);
* `metadata.builtRawMD_of_map`: the `rawMD{md: md}` of a map frozen read-only, with its keys lower case,
  is a `rawMD` grpc made, whose view is the map's;
* `metadata.bigSepM_set`: the slices of `MD.Set(k, vals)` on a copy, frozen read-only;
* `clientMdKeys_of_init`: `rpctypes`' metadata keys (`api/v3/v3rpc/rpctypes/metadata.go:17-20`) and
  `version.APIVersion` (`api/version/version.go`), from the packages' facts.
Lean-first.
-/
module

public import Proof.google_golang_org.grpc.InvGrpc
public import Proof.context.LibKeysChain
public import Proof.go_etcd_io.etcd.api.v3.version.PkgInit
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Perennial.Proof.context

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section vctx
variable [GooseExts] [go_gctx : GoGlobalContext]

/-- The `*valueCtx` at `q`, as a `context.Context`. -/
abbrev vctxVal (q : Loc) : GoInterfaceOk :=
  interface.mk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q

end vctx

namespace metadata

/-- **The view of a map of slices** whose values at the key `k` are `W k`: the map `rawMDAt` takes. -/
def viewMap (ms : GMap GoString GoSlice) (W : GoString → List GoString) :
    GMap GoString (List GoString) :=
  ⟨fun k => (ms !! k).map fun _ => W k, by
    obtain ⟨l, hl⟩ := ms.finite
    exact ⟨l, fun k h => hl k (by simpa using h)⟩⟩

theorem viewMap_lookup (ms : GMap GoString GoSlice) (W : GoString → List GoString) (k : GoString) :
    viewMap ms W !! k = (ms !! k).map fun _ => W k := rfl

end metadata

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]

theorem ctxDeadline_valueCtx (q : Loc) (p : GoInterfaceOk) :
    _root_.Perennial.context.vctxField q ↦□ (GoInterface.ok p) ∗ ctxDeadline (GF := GF) p ⊢
      ctxDeadline (vctxVal q) := by
  iintro ⟨#Hf, #H⟩
  iunfold ctxDeadline at H
  unfold ctxDeadline
  iintro !> %Φ HΦ
  iapply _root_.Perennial.context.wp_valueCtx_Deadline q p $$ Hf
  iapply H $$ HΦ

theorem ctxDone_valueCtx (q : Loc) (p : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    _root_.Perennial.context.vctxField q ↦□ (GoInterface.ok p) ∗ ctxDone (GF := GF) p cd ⊢
      ctxDone (vctxVal q) cd := by
  iintro ⟨#Hf, #H⟩
  iunfold ctxDone at H
  unfold ctxDone
  iintro !> %Φ HΦ
  iapply _root_.Perennial.context.wp_valueCtx_Done q p $$ Hf
  iapply H $$ HΦ

theorem ctxErrsErr_valueCtx (q : Loc) (p : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    _root_.Perennial.context.vctxField q ↦□ (GoInterface.ok p) ∗ ctxErrsErr (GF := GF) p cd ⊢
      ctxErrsErr (vctxVal q) cd := by
  iintro ⟨#Hf, #H⟩
  iunfold ctxErrsErr at H
  unfold ctxErrsErr
  iintro !> %cl %Φ Hpre HΦ
  iapply _root_.Perennial.context.wp_valueCtx_Err q p $$ Hf
  iapply H $$ Hpre HΦ

theorem ctxWithCancelOk_valueCtx (q : Loc) (p : GoInterfaceOk) (key val : GoInterface)
    (hk : _root_.Perennial.context.notIntPtrKey key) :
    _root_.Perennial.context.vctxField q ↦□ (GoInterface.ok p) ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□ key ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ val ∗
      ctxWithCancelOk (GF := GF) p ⊢
      ctxWithCancelOk (vctxVal q) := by
  iintro ⟨#Hf, #Hk, #Hv, #H⟩
  iunfold ctxWithCancelOk at H
  icases H with ⟨#Hc, -⟩
  unfold ctxWithCancelOk
  obtain ⟨hne, hEq⟩ := _root_.Perennial.context.keyEqOk_cancelCtxKey_of_notIntPtr (GF := GF) key hk
  ihave Heq := hEq
  isplitl [Heq]
  · iapply _root_.Perennial.context.ctxValue_valueCtx q p key val
    iframe Hf Hk Hv
    isplitl [Heq]
    · iexact Heq
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hne h.symm))]
    iexact Hc
  · ipureintro
    show go.typeSetContains (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty)
      _root_.Perennial.context.afterFuncer.ty = false
    go_type_set

/-- **A `*valueCtx` over a `ctxOk` context is one** (at a key that is no `*int`, with its outgoing
metadata), at the parent's descriptor. -/
theorem ctxOk_valueCtx (q : Loc) (p : GoInterfaceOk) (key val : GoInterface)
    (cd : context.ContextDesc (IProp GF)) (hk : _root_.Perennial.context.notIntPtrKey key) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      _root_.Perennial.context.vctxField q ↦□ (GoInterface.ok p) ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□ key ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ val ∗
      ctxOk p cd ∗ metadata.outgoingCtxOkC (vctxVal q) ⊢
      ctxOk (vctxVal q) cd := by
  iintro ⟨#Hpkg, #Hf, #Hk, #Hv, #Hok, #Ho⟩
  unfold ctxOk
  icases Hok with ⟨#Hcase, -⟩
  isplitl []
  · icases Hcase with (#Hc | #Hq | #He)
    · ileft
      iapply _root_.Perennial.context.isContext_valueCtx_notIntPtr q p key val cd hk
      iframe #
    · iright; ileft
      iunfold ctxQuiet at Hq
      icases Hq with ⟨#HD, #HE, #HDl⟩
      unfold ctxQuiet
      isplitl []
      · iintro !> %Φ HΦ
        iapply _root_.Perennial.context.wp_valueCtx_Done q p $$ Hf
        iapply HD $$ HΦ
      isplitl []
      · iintro !> %Φ HΦ
        iapply _root_.Perennial.context.wp_valueCtx_Err q p $$ Hf
        iapply HE $$ HΦ
      · iapply ctxDeadline_valueCtx q p
        iframe #
    · iright; iright
      iunfold ctxErrs at He
      icases He with ⟨#HD, #HE, #HDl, #HW⟩
      unfold ctxErrs
      isplitl []
      · iapply ctxDone_valueCtx q p cd; iframe #
      isplitl []
      · iapply ctxErrsErr_valueCtx q p cd; iframe #
      isplitl []
      · iapply ctxDeadline_valueCtx q p; iframe #
      · iapply ctxWithCancelOk_valueCtx q p key val hk; iframe #
  · iexact Ho

/-- **The library keys of a context answering the keys other than grpc's outgoing one as `Background()`
does**, with grpc's outgoing metadata (`WithRequireLeader(Background())`): `Background()`'s `nil` at the
incoming-metadata, peer and span keys. -/
theorem context.libCtxOk_of_bgOther (c : GoInterfaceOk) :
    (□ ∀ (k : GoInterface) (R : GoInterface → Prop),
        ⌜∀ k' : GoInterfaceOk, k = GoInterface.ok k' →
          k'.ty ≠ google_golang_org.grpc.metadata.mdOutgoingKey.ty⌝ -∗
        _root_.Perennial.context.ctxValue _root_.Perennial.context.backgroundCtxVal k R -∗
        _root_.Perennial.context.ctxValue c k R) ∗
      metadata.outgoingCtxOkC c ⊢ context.libCtxOk (GF := GF) c := by
  iintro ⟨#HCh, #Ho⟩
  unfold context.libCtxOk
  isplitl []
  · unfold metadata.incomingCtxOk metadata.ctxInMD
    iexists none, GoInterface.nil
    isplitl []
    · iapply HCh
      · ipureintro
        intro k' h
        simp only [metadata.mdIncomingKeyAny, interface.mkOk, GoInterface.ok.injEq] at h
        subst h
        simp [google_golang_org.grpc.metadata.mdIncomingKey.ty,
          google_golang_org.grpc.metadata.mdOutgoingKey.ty]
      iapply _root_.Perennial.context.ctxValue_background
    iapply metadata.incomingHeld_nil
  isplitl []
  · iexact Ho
  isplitl []
  · unfold peer.peerCtxOk
    iexists GoInterface.nil
    isplitl []
    · iapply HCh
      · ipureintro
        intro k' h
        simp only [peer.peerKeyAny, interface.mkOk, GoInterface.ok.injEq] at h
        subst h
        simp [google_golang_org.grpc.peer.peerKey.ty, google_golang_org.grpc.metadata.mdOutgoingKey.ty]
      iapply _root_.Perennial.context.ctxValue_background
    iapply peer.peerHeld_nil
  · unfold trace.spanValOk
    iapply HCh
    · ipureintro
      intro k' h
      simp only [trace.spanKeyVal, interface.mkOk, GoInterface.ok.injEq] at h
      subst h
      simp [go_opentelemetry_io.otel.trace.traceContextKeyType.ty,
        google_golang_org.grpc.metadata.mdOutgoingKey.ty]
    iapply _root_.Perennial.context.ctxValue_mono _ _ (· = GoInterface.nil) trace.spanRes
      (fun v h => Or.inl h)
    iapply _root_.Perennial.context.ctxValue_background

end laws

section metadataLaws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- Freezing a map's slices read-only. -/
theorem metadata.bigSepM_persist (m : GMap GoString GoSlice) (V : GoString → List GoString) :
    ([∗map] k ↦ sl ∈ m, sl ↦* V k) ⊢ |==> ([∗map] k ↦ sl ∈ m, (sl ↦*□ V k : IProp GF)) := by
  iintro H
  iapply BigSepM.bigSepM_bupd
  iapply (BigSepM.bigSepM_mono (fun {k sl} _ => ownSlice_persist sl (DFrac.own 1) (V k))) $$ H

/-- **The slices of `MD.Set(k, vals)`** on a map whose other slices hold `V`: the map with `k` set holds
`W` (`V` but at `k`). -/
theorem metadata.bigSepM_set (m : GMap GoString GoSlice) (key : GoString) (vals : GoSlice)
    (V W : GoString → List GoString) (hW : ∀ k, k ≠ key → W k = V k) :
    ([∗map] k ↦ sl ∈ m, (sl ↦*□ V k : IProp GF)) ∗ vals ↦*□ W key ⊢
      [∗map] k ↦ sl ∈ <[key := vals]> m, (sl ↦*□ W k : IProp GF) := by
  iintro ⟨Hm, Hv⟩
  ihave Hd : ([∗map] k ↦ sl ∈ GMap.delete key m, (sl ↦*□ V k : IProp GF)) $$ [Hm]
  · rcases hm : m !! key with _ | x
    · have : GMap.delete key m = m := GMap.map_eq fun k' => by
        by_cases h : k' = key
        · subst h; rw [GMap.lookup_delete, hm]
        · rw [GMap.lookup_delete_ne _ (Ne.symm h)]
      rw [this]; iexact Hm
    · icases (BigSepM.bigSepM_delete (Φ := fun k (sl : GoSlice) => (sl ↦*□ V k : IProp GF))
        (m := m) (i := key) (x := x) hm).1 $$ Hm with ⟨-, Hm⟩
      iexact Hm
  ihave Hd' : ([∗map] k ↦ sl ∈ GMap.delete key m, (sl ↦*□ W k : IProp GF)) $$ [Hd]
  · iapply (BigSepM.bigSepM_mono (Φ := fun k (sl : GoSlice) => (sl ↦*□ V k : IProp GF))
      (Ψ := fun k (sl : GoSlice) => (sl ↦*□ W k : IProp GF)) (m := GMap.delete key m)
      (fun {k sl} h => by
        have hne : k ≠ key := by
          intro he; subst he
          have : (GMap.delete k m) !! k = none := GMap.lookup_delete m k
          exact absurd (h.symm.trans this) (by simp)
        rw [hW k hne])) $$ Hd
  rw [← GMap.insert_delete m key vals]
  iapply (BigSepM.bigSepM_insert (Φ := fun k (sl : GoSlice) => (sl ↦*□ W k : IProp GF))
    (m := GMap.delete key m) (i := key) (x := vals) (GMap.lookup_delete m key)).2
  iframe

/-- **`rawMD{md: md}` of a frozen map is a `rawMD` grpc made** (`NewOutgoingContext(ctx, md)`, `md` built
by `Pairs` or `MD.Copy` and `MD.Set`): its view is the map's, `k` to `W k` at each key `k` of the map. -/
theorem metadata.builtRawMD_of_map (md : GoMap) (ms : GMap GoString GoSlice) (W : GoString → List GoString)
    (hlow : ∀ k, (ms !! k).isSome → metadata.rawKeyLower k) :
    ownMap md DFrac.discard ms ∗ ([∗map] k ↦ sl ∈ ms, (sl ↦*□ W k : IProp GF)) ⊢
      metadata.builtRawMDRaw (interface.mkOk google_golang_org.grpc.metadata.rawMD.ty
        #({ md' := md, added' := slice.nil } : google_golang_org.grpc.metadata.rawMD))
        (fun k => (ms !! k).map fun _ => W k) := by
  iintro ⟨#Hm, #Hs⟩
  ihave #Hnil : (slice.nil : GoSlice) ↦*□ ([] : List GoSlice) $$ []
  · iapply ownSlice_nil
  unfold metadata.builtRawMDRaw
  iexists metadata.viewMap ms W, []
  isplitl []
  · unfold metadata.rawMDAt
    imodintro
    iexists ({ md' := md, added' := slice.nil } : google_golang_org.grpc.metadata.rawMD), ms, []
    isplitl []; · ipureintro; rfl
    isplitl []; · iright; iexact Hm
    isplitl []
    · ipureintro; intro k
      rw [metadata.viewMap_lookup]
      cases ms !! k <;> rfl
    isplitl []
    · iapply (BigSepM.bigSepM_mono (Φ := fun k (sl : GoSlice) => (sl ↦*□ W k : IProp GF))
        (fun {k sl} h => by
          have h' : ms !! k = some sl := h
          rw [metadata.viewMap_lookup, h']
          exact .rfl)) $$ Hs
    isplitl []; · iexact Hnil
    isplitl []; · ipureintro; rfl
    isplitl []; · iapply BigSepL.bigSepL_nil.2; iempintro
    isplitl []
    · ipureintro
      refine ⟨fun k h => hlow k ?_, by simp⟩
      rw [metadata.viewMap_lookup] at h
      cases hk : ms !! k <;> simp_all
    · ipureintro; simp [maxAddr]
  · ipureintro
    funext k
    simp only [metadata.rawView, metadata.viewMap_lookup, metadata.rowsVals, List.flatMap_nil,
      List.filterMap_nil, List.map_nil, List.not_mem_nil, or_false, List.append_nil]
    cases ms !! k <;> rfl

end metadataLaws

section keys
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`rpctypes`' metadata keys and `version.APIVersion`**, from the packages' facts (proved by their
generated initializer proofs): `MetadataClientAPIVersionKey = "client-api-version"`,
`MetadataRequireLeaderKey = "hasleader"`, `MetadataHasLeader = "true"`
(`api/v3/v3rpc/rpctypes/metadata.go:17-20`), and `APIVersion` some string (`api/version/version.go`: set
by its `init` from `Version`). -/
theorem clientMdKeys_of_init :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version ⊢
      globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.MetadataClientAPIVersionKey ↦□ go!"client-api-version" ∗
      globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.MetadataRequireLeaderKey ↦□ go!"hasleader" ∗
      globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.MetadataHasLeader ↦□ go!"true" ∗
      (∃ av : GoString, globalAddr go_etcd_io.etcd.api.v3.version.APIVersion ↦□ av) := by
  iintro ⟨#Hp, #Hv⟩
  ihave Hi : (go_etcd_io.etcd.cache.v3.rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hp
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hcv, #Hkl, #Hhl, -⟩
  ihave #Hvi : iprop(globalAddr go_etcd_io.etcd.api.v3.version.Version ↦□ go!"3.8.0-alpha.0" ∗
      (∃ o6 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_6 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 6) o6) ∗
      globalAddr go_etcd_io.etcd.api.v3.version.MinClusterVersion ↦□ go!"3.0.0" ∗
      (∃ o7 o8 : GoString,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_7 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 7) o7 ∗ globalAddr go_etcd_io.etcd.api.v3.version.V3_8 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 8) o8) ∗
      (∃ o5 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_5 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 5) o5) ∗
      (∃ av : GoString, globalAddr go_etcd_io.etcd.api.v3.version.APIVersion ↦□ av) ∗
      (∃ gs : GoString, globalAddr go_etcd_io.etcd.api.v3.version.GitSHA ↦□ gs)) $$ []
  · iapply isPkgInit_access $$ Hv
  icases Hvi with ⟨-, -, -, -, -, #Hav, -⟩
  iframe #

end keys

end EtcdGrove
end Perennial
