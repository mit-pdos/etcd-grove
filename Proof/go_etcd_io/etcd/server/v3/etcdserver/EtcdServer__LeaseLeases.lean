/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__LeaseLeases.lean`. Lean-first
(no Rocq counterpart); the lease-read plan (2026-10-31).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseLeases
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__checkLeaseLeases
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__newHeader
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Leases
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseCheckLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeCtx

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `leaseCheckFrom` is monotone in its keys' verdict `K`. -/
theorem leaseCheckFrom_mono (s : Loc) (E : apply.AEnv GF) (tok : Option GoString) (n : Nat)
    (K K' : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF) (h : ∀ info, K info ⊢ K' info) :
    leaseCheckFrom (srvTLSId s) E tok n K ⊢ leaseCheckFrom (srvTLSId s) E tok n K' := by
  unfold leaseCheckFrom
  iintro (H | ⟨%info, Hb, (Ha | Hk)⟩)
  · ileft; iexact H
  · iright; iexists info; iframe Hb; ileft; iexact Ha
  · iright; iexists info; iframe Hb; iright; iapply (h info); iexact Hk

set_option maxHeartbeats 4000000 in
theorem EtcdServer.LeaseLeases.wp_proof [EtcdGrove.ErrorStringLeaf]
    (hLs : lease.lessor.Leases.spec (GF := GF) (hG := hG))
    (hChk : EtcdServer.checkLeaseLeases.spec (GF := GF) (hG := hG))
    (hHdr : EtcdServer.newHeader.spec (GF := GF) (hG := hG)) :
    EtcdServer.LeaseLeases.spec (GF := GF) (hG := hG) := by
  intro s E γr γl ctx cd tok r mid cid n m
  wp_start as ⟨#Hsr, #Hhf, Hst, Hrk, #Hau, #Hlb, #Hlr, #Hpub, #Hmlb, #Hctx, #Hlib, #HtokC, HRD, #Hpool, %Hb1, %Hb2⟩
  ihave #Hdis := isServerReadM_disabledGate γr.kv.au s E γr $$ Hsr
  ihave #Htx : mvcc.txnCtx (GF := GF) ctx cd $$ []
  · iunfold mvcc.txnCtx; iright; iexact Hctx
  ihave #Hlr' := Hlr
  iunfold srvLessorRd at Hlr'
  icases Hlr' with ⟨%lp, #Hlf, #Hinv⟩
  ihave #Hlp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply (hLs lp γl m) $$ [$Hst] as %sl %ls ⟨Hst, Hsl, ⟨%li, %Hmi, #Hmap⟩, #Hls⟩
  · iframe Hinv Hpool Hmlb; ipureintro; exact ⟨Hb1, Hb2⟩
  ihave #Hlive := lease.leaseMapAt_live γl li ls $$ Hmap
  ihave ⟨#Hobj, #Hid⟩ := BigSepL.bigSepL_sep_eqv.1 $$ Hls
  (try wp_auto)
  -- `if err := s.checkLeaseLeases(ctx, ls); err != nil { return nil, err }`
  wp_apply (hChk s E γl ctx cd tok γr.kv.au sl ls (DFrac.own 1) n li) $$ [$HRD $Hst $Hsl]
      as %err ⟨HRD, Hst, Hsl, #Hoff, #Herr, Hok⟩
  · iframe #
    isplitr
    · ipureintro; exact Hb1
    iapply BigSepL.bigSepL_sep_eqv.2
    iframe Hobj Hlive
  (try wp_auto)
  rcases err with ei | _
  · -- (no-mode N3 m5a) an error means the store answered enabled; at `au = false` it never does
    have hne : (GoInterface.ok ei : GoInterface) ≠ GoInterface.nil := by intro h; cases h
    ihave #Hen := Hoff $$ %hne
    rcases Bool.eq_false_or_eq_true γr.kv.au with hau | hon
    rotate_left
    · ihave Hf := isServerReadM_enabledFrom_true _ s E γr n hon $$ [$Hsr $Hen]
      imod Hf with %hf
      exact hf.elim
    (try wp_auto)
    iapply HΦ
    iframe HRD Hst Hrk
    iright
    ihave #Herra := apply.authChkErrIs_apply _ _ $$ Herr
    iframe Herra
    isplitr
    · ipureintro
      exact ⟨rfl, (by intro h; cases h), hau⟩
    ihave #Hap : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
    · iPkgInit
    iapply authChkErrIs_leaseNotFound_absurd $$ [$Hap $Hlp $Herr]
  ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
  (try wp_auto)
  wp_apply (wp_slice_make2 (V := Loc) sl.len) as %lsl ⟨Hlsl, -⟩
  · ipureintro; have := Hsll.2; word
  (try wp_auto)
  ihave %Hlsll := ownSlice_len _ _ _ $$ Hlsl
  simp only [List.length_replicate, List.length_map] at Hsll Hlsll
  rename_i gptr
  irename : (gptr ↦ zero_val w64 : IProp GF) => gi
  ihave IH : iprop(∃ (j : w64) (g : w64) (ps : List Loc),
      "i" ∷ i_ptr ↦ j ∗ "gi" ∷ gptr ↦ g ∗ "Hlsl" ∷ lsl ↦* ps ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len ∧ ps.length = ls.length⌝ ∗
      "Hps" ∷ [∗list] k ↦ p ∈ ps.take (sint.nat j), ∃ (st : etcdserverpb.LeaseStatus) (id : w64),
        ⌜(ls.map Prod.snd)[k]? = some id ∧ st.ID' = id ∧ st.unknownFields' = slice.nil⌝ ∗ p ↦ st) $$ [i gi Hlsl]
  · iexists W64 0, _, _
    iframe i gi Hlsl
    isplitl []
    · ipureintro
      refine ⟨by decide, by word, ?_⟩
      simp only [List.length_replicate]; omega
    · rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero]
      iapply BigSepL.bigSepL_nil.2; itrivial
  wp_for IH
  wp_if_destruct
  · have Hif' : sint.Z j < sint.Z sl.len := by first | exact Hif | simpa using Hif
    have hjl : (sint.Z j).toNat < ls.length := by unfold sint.nat at Hsll; word
    obtain ⟨x, Hx⟩ : ∃ x, ls[(sint.Z j).toNat]? = some x := ⟨_, List.getElem?_eq_getElem hjl⟩
    have Hbnd : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len := ⟨Hj.1, Hif'⟩
    simp only [Hbnd, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z j) _ _ x.1 Hj.1 $$ [Hsl] as Hsl
    · iframe; ipureintro; simp only [List.getElem?_map, Hx, Option.map_some]
    (try wp_auto)
    simp only [Hbnd, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z j) _ _ x.1 Hj.1 $$ [Hsl] as Hsl
    · iframe; ipureintro; simp only [List.getElem?_map, Hx, Option.map_some]
    ihave #HidX := BigSepL.bigSepL_lookup Hx $$ Hid
    (try wp_auto)
    have Hbl : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z lsl.len := ⟨Hj.1, by unfold sint.nat at Hlsll; word⟩
    simp only [Hbl, _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index lsl (sint.Z j) ps _ $$ [Hlsl] as Hlsl
    · iframe; ipureintro; refine ⟨Hj.1, ?_⟩; rw [Hj.2.2]; unfold sint.nat at Hsll; word
    wp_for_post
    iframe
    iexists j + W64 1, j, ps.set (sint.Z j).toNat _
    iframe
    isplitl []
    · ipureintro; refine ⟨by word, by word, by rw [List.length_set]; exact Hj.2.2⟩
    have hsn : sint.nat (j + W64 1) = (sint.Z j).toNat + 1 := by unfold sint.nat; word
    have hjp : (sint.Z j).toNat < ps.length := by rw [Hj.2.2]; exact hjl
    rw [hsn, List.take_add_one, List.take_set_of_le (Nat.le_refl _),
      List.getElem?_set_self hjp, Option.toList_some]
    iapply BigSepL.bigSepL_snoc.2
    unfold sint.nat
    iframe Hps
    iexists _, x.2
    iframe
    ipureintro
    simp only [List.length_take, List.getElem?_map, _root_.and_true]
    rw [Nat.min_eq_left (Nat.le_of_lt hjp), Hx]; rfl
  have Hif' : ¬ sint.Z j < sint.Z sl.len := by first | exact Hif | simpa using Hif
  have hall : ps.take (sint.nat j) = ps := by
    apply List.take_of_length_le; rw [Hj.2.2]; unfold sint.nat at *; word
  rw [hall] at *
  ihave #Hhf' := Hhf
  iunfold srvHeaderFacts at Hhf'
  icases Hhf' with ⟨%cl, #Hcl, #Hcid, #Hmid, #Hlead⟩
  (try wp_auto)
  wp_apply (hHdr γr.kv.au s E γr cl mid cid true) $$ [Hrk Hst] as %h ⟨Hrk, Hh⟩
  · iframe #
    unfold mvcc.api.revRd; simp only [↓reduceIte]; iframe Hrk; iexact Hst
  ihave ⟨Hrk, Hst⟩ : iprop(mvcc.api.mvccRevSlots E.γ 1 ∗ levelTok lease.lessorLvl) $$ [Hrk]
  · unfold mvcc.api.revRd; simp only [↓reduceIte]; iexact Hrk
  (try wp_auto)
  ihave #Hc := Hok $$ %rfl
  iapply HΦ
  iframe HRD Hst Hrk
  ileft
  isplitr
  · ipureintro; rfl
  iexists li, ls.map Prod.snd
  isplitr
  · ipureintro; exact Hmi
  isplitr
  · iapply lease.leaseMapAt_ids; iexact Hmap
  isplitr [Hc]
  · iunfold leasesRespIs
    iexists _
    iframe
    isplitl [Hh]
    · iunfold srvHeaderAt; iexact Hh
    isplitl
    · iunfold leasesListIs
      iexists ps
      iframe
      ipureintro; rw [List.length_map]; exact Hj.2.2
    · ipureintro; rfl
  iapply leaseCheckFrom_mono _ _ _ _ _ _ ?_
  rotate_left
  · iexact Hc
  intro info
  rw [BigSepL.bigSepL_map]
  apply BigSepL.bigSepL_mono
  intro k x _
  unfold leaseKeysVerdictFrom
  iintro H
  iright; iexists x.1; iexact H

end proof

end EtcdGrove
end Perennial
