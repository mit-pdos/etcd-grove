/-
Proof of `Spec/go_etcd_io/etcd/client/v3/streamKeyFromCtx.lean` (`client/v3/watch.go:1102-1107`; 2026-12-28, until then
the trust-boundary axiom `streamKeyFromCtx.implOk` on an `opaque` body). Lean-first.

`metadata.FromOutgoingContext`'s map, printed by Perennial's `fmt.Sprintf` (`holds_mapStringSlice`: the entries in the
order of the keys), is `streamKeyOf` of its view (`streamKeyOf_text`, `StreamKeyFmt.lean`).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.streamKeyFromCtx
public import Spec.google_golang_org.grpc.metadata.FromOutgoingContext
public import Proof.go_etcd_io.etcd.client.v3.StreamKeyFmt
public import Proof.go_etcd_io.etcd.client.v3.CtxOkValueCtx
public import Perennial.Proof.fmt.SprintfTree
public import Perennial.Golang.Theory.TypeSet

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 client
open _root_.Perennial.fmt (Tree NoMethodType SwitchType)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

local notation "mdTy" => go.GoType.MapType go.string (go.GoType.SliceType go.string)

/-- What a map's keys own, listed. -/
private theorem bigSepM_keys (Φ : GoString → GoSlice → IProp GF) (ks : List GoString)
    (m : GMap GoString GoSlice) (hnd : ks.Nodup) (hd : ∀ k ∈ ks, (m !! k).isSome) :
    ([∗map] k ↦ s ∈ m, Φ k s) ⊢ [∗list] k ∈ ks, Φ k ((m !! k).getD slice.nil) := by
  induction ks generalizing m with
  | nil => iintro -; iapply BigSepL.bigSepL_nil.2; itrivial
  | cons k ks ih =>
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (hd k (List.mem_cons_self ..))
    obtain ⟨hk, hnd'⟩ := List.nodup_cons.1 hnd
    have hne : ∀ k' ∈ ks, (GMap.delete k m) !! k' = m !! k' := fun k' h' =>
      GMap.lookup_delete_ne _ (fun e => hk (e ▸ h'))
    iintro H
    icases (BigSepM.bigSepM_delete (PROP := IProp GF) (Φ := Φ) hs).1 $$ H with ⟨Hk, H⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hk]
    · rw [hs, Option.getD_some]; iexact Hk
    ihave H := ih (GMap.delete k m) hnd' (fun k' h' => by
      rw [hne k' h']; exact hd k' (List.mem_cons_of_mem _ h')) $$ H
    iapply (BigSepL.bigSepL_mono (fun {i k'} hi => by
      rw [hne k' (List.mem_of_getElem? hi)])) $$ H

private theorem mdTy_noMethod : NoMethodType mdTy := by
  refine ⟨by unfold SwitchType _root_.Perennial.reflect.Value.ty; simp [go.bool, go.float32, go.float64,
    go.complex64, go.complex128, go.int, go.int8, go.int16, go.int32, go.int64, go.uint, go.uint8,
    go.uint16, go.uint32, go.uint64, go.uintptr, go.string], rfl, ?_, ?_, ?_⟩
  all_goals go_type_set

theorem streamKeyFromCtx.wp_proof [_root_.Perennial.context.Assumptions]
    (wp_FromOutgoing : metadata.FromOutgoingContext.spec (GF := GF) (hG := hG))
    (wp_Sprintf : fmt.Sprintf.spec (GF := GF) (hG := hG)) :
    streamKeyFromCtx.spec (GF := GF) (hG := hG) := by
  intro ctx cd md
  wp_start as ⟨-, #Hom⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pmd : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.metadata $$ []
  · iPkgInit
  ihave #Pfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  iunfold metadata.outMD at Hom
  icases Hom with ⟨%v, #Hcv, #Hheld⟩
  ihave #Hva := context.valueAt_of_ctxValue ctx _ _ $$ [$Pctx $Hcv]
  wp_auto
  wp_apply (wp_FromOutgoing ctx v md) $$ [$Pmd $Hva $Hheld] as %out %ok Hout
  icases Hout with (%hn | ⟨%m, %V, %hm, Hm, Hs⟩)
  · obtain ⟨rfl, hmd⟩ := hn
    rw [show streamKeyOf md = go!"" by rw [hmd]; rfl]
    wp_auto
    iapply HΦ
    itrivial
  obtain ⟨rfl, rfl, -⟩ := hm
  wp_auto
  have hfin : ∃ l : List GoString, ∀ k, ((m !! k).map fun _ => V k).isSome → k ∈ l :=
    ⟨(GMap.toList m).map (·.1), fun k hk => by
      rw [Option.isSome_map] at hk
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hk
      exact List.mem_map.2 ⟨(k, s), (GMap.mem_toList _ _ _).2 hs, rfl⟩⟩
  obtain ⟨ks, hks, hkm, hkp⟩ := mdSortedKeys_spec _ hfin
  have hkm' : ∀ k, k ∈ ks ↔ (m !! k).isSome := fun k => by rw [hkm k, Option.isSome_map]
  have hnd : ks.Nodup := by
    refine List.Pairwise.imp (R := go.GoStringLt) (fun {a b} h e => ?_) hkp
    subst e; exact go.goStringLt_irrefl _ h
  haveI : go.NotLayoutModelled mdTy := ⟨rfl⟩
  have hT := mdTy_noMethod (GF := GF)
  obtain ⟨R, hR, h⟩ := _root_.Perennial.fmt.holds_mapStringSlice (GF := GF) (M := mdTy) hT.2.2 out
    (DFrac.own 1) (DFrac.own 1) m (ks.map fun k => (k, (m !! k).getD slice.nil, V k))
    (by
      intro k s
      constructor
      · rintro ⟨e, he, rfl, rfl⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 ((hkm' k).1 hk)
        simp only [hs, Option.getD_some]
      · intro hs
        exact ⟨_, List.mem_map_of_mem ((hkm' k).2 (by rw [hs]; rfl)), rfl, by simp only [hs, Option.getD_some]⟩)
    (by rw [List.pairwise_map]; exact hkp)
  wp_apply (wp_slice_literal (V := GoInterface) [interface.mkOk mdTy #out])
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply (_root_.Perennial.fmt.Sprintf_tree_of wp_Sprintf true [] go!"%+v" (by simp) rfl (T := mdTy)
    ⟨Loc, out⟩ _ R _ (DFrac.own 1) hT
    (by rw [show _root_.Perennial.underlying mdTy = mdTy from go.is_underlying]; rfl)
    (by simp [Tree.At, Tree.AtEntries_iff, Tree.AtAll_iff]) h) $$ [Hsl Hm Hs] as -
  · isplitl [Hsl]
    · iexact Hsl
    iapply hR.2
    isplitl [Hm]
    · unfold reflect.ownMapOrNil
      ileft
      iexact Hm
    rw [BigSepL.bigSepL_map]
    iapply bigSepM_keys (fun k s => iprop(s ↦* V k)) ks m hnd (fun k hk => (hkm' k).1 hk) $$ Hs
  have htxt : ([] : GoString) ++ Tree.textV true (.map ((ks.map fun k => (k, (m !! k).getD slice.nil, V k)).map
      fun e => (.str e.1, .slice (e.2.2.map .str)))) =
      streamKeyOf (some fun k => (m !! k).map fun _ => V k) := by
    rw [← streamKeyOf_text _ ks hks, List.map_map, List.nil_append]
    refine congrArg (fun l => Tree.textV true (.map l)) (List.map_congr_left fun k hk => ?_)
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 ((hkm' k).1 hk)
    simp only [Function.comp_apply, hs, Option.map_some, Option.getD_some]
  rw [htxt]
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
