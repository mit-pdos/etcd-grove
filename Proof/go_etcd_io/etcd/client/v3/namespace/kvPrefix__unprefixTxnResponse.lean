/-
Proof of `Spec/go_etcd_io/etcd/client/v3/namespace/kvPrefix__unprefixTxnResponse.lean`. Lean-first.
The recursion (a nested transaction's response) is by induction on the responses' size (`OpRespM.sizeL`).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__unprefixTxnResponse
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__unprefixGetResponse
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__unprefixPutResponse
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__unprefixDeleteResponse
public import Proof.go_etcd_io.etcd.client.v3.namespace.RangeLoop

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.«namespace».Assumptions]

attribute [-instance] pure_wp_slice_for_range

theorem unprefixTxnResponse_wp_size
    (wp_G : kvPrefix.unprefixGetResponse.spec (GF := GF) (hG := hG))
    (wp_P : kvPrefix.unprefixPutResponse.spec (GF := GF) (hG := hG))
    (wp_D : kvPrefix.unprefixDeleteResponse.spec (GF := GF) (hG := hG)) :
    ∀ (N : Nat) (rs : List OpRespM), OpRespM.sizeL rs < N →
    ∀ (kv resp : Loc) (q : GoString) (sl : GoSlice) (ps : List Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» ∗
      structFieldRef go_etcd_io.etcd.client.v3.«namespace».kvPrefix go!"pfx" kv ↦□ q ∗
      structFieldRef etcdserverpb.TxnResponse go!"Responses" resp ↦□ sl ∗ sl ↦*□ ps ∗ opRespsMsgK ps rs ∗
      ⌜OpRespM.keysGeL q.length rs⌝ }}
    (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.«namespace».kvPrefix.ty @!!
      go!"unprefixTxnResponse")) (Val #resp))
  {{ RET #(); opRespsMsgK ps (OpRespM.unpfxL q.length rs) }} := by
  intro N
  induction N with
  | zero => intro rs h; omega
  | succ N IH =>
  intro rs hrs kv resp q sl ps
  wp_start as ⟨#Hq, #Hresp, #Hsl, Hps, %hk⟩
  ihave Hps := (opRespsMsgK_bigSep ps rs).1 $$ Hps
  ihave %Hpl := BigSepL2.bigSepL2_length $$ Hps
  have hk' := (OpRespM.keysGeL_iff _ _).1 hk
  try wp_auto
  wp_apply (nsWp_slice_range_ro (V := Loc) _ sl ps DFrac.discard _
    (fun j => iprop(∃ x : Loc, r_ptr ↦ x ∗ kv_ptr ↦ kv ∗
      [∗list] p;m ∈ ps;mapUpTo (OpRespM.unpfx q.length) j rs, opRespMsgK p m)))
    $$ Hsl [r kv Hps]
  · iexists _
    iframe
  · imodintro
    iintro %j %p %hp ⟨%x, Hr, Hkv, Hps⟩ Hsl
    have hj : j < ps.length := (List.getElem?_eq_some_iff.1 hp).1
    obtain ⟨m, hm⟩ : ∃ m, rs[j]? = some m := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hm' : (mapUpTo (OpRespM.unpfx q.length) j rs)[j]? = some m := by
      rw [mapUpTo_get _ _ _ (by omega)]; exact hm
    have hmem : m ∈ rs := List.mem_of_getElem? hm
    have hkm : OpRespM.keysGe q.length m := hk' m hmem
    have hsz : OpRespM.size m ≤ OpRespM.sizeL rs := OpRespM.size_le_sizeL rs m hmem
    icases (BigSepL2.bigSepL2_insert_acc hp hm') $$ Hps with ⟨Hm, Hback⟩
    have hset : ps.set j p = ps := by
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hp
      rw [← h2]; exact List.set_getElem_self h1
    cases m with
    | range rev kvs more count =>
      iunfold opRespMsgK at Hm
      icases Hm with ⟨%Hpn, %w, %r, %h, %sl', %ps', #HR, #HW, %Hrn, HH, %Hhn, #HV, HK, Hsl', Hcap, Hkvs, HM, HC⟩
      wp_auto
      simp only [Hrn, decide_false, Bool.not_false]
      wp_auto
      wp_apply (kvPrefix.unprefixGetResponse.of_kvsIsO wp_G kv r q sl' ps' kvs) $$ [HK Hsl' Hkvs] as ⟨HK, Hsl', Hkvs⟩
      · iframe
        iframe #
        ipureintro; exact hkm
      try wp_auto
      ihave Hnew : opRespMsgK (GF := GF) p (OpRespM.unpfx q.length (.range rev kvs more count)) $$ [HH HK Hsl' Hcap Hkvs HM HC]
      · simp only [OpRespM.unpfx]
        iunfold opRespMsgK
        isplitr
        · ipureintro; exact Hpn
        iexists w, r, h, sl', ps'
        iframe HH HK Hsl' Hcap Hkvs HM HC
        iframe #
        ipureintro; exact ⟨Hrn, Hhn⟩
      ihave Hps := Hback $$ %p %_ Hnew
      rw [hset, mapUpTo_set _ _ _ _ hm]
      isplitr
      · ipureintro; rfl
      iframe
    | put rev prev =>
      iunfold opRespMsgK at Hm
      icases Hm with ⟨%Hpn, %w, %r, %h, %pk, #HR, #HW, %Hrn, HH, %Hhn, #HV, #HP, Hprev⟩
      wp_auto
      simp only [Hrn, decide_false, Bool.not_false]
      wp_auto
      ihave Hpv : prevKvK (GF := GF) pk prev $$ [Hprev]
      · iunfold prevKvK; iexact Hprev
      wp_apply (wp_P kv r q pk prev) $$ [Hpv] as Hpv
      · iframe
        iframe #
        ipureintro; exact hkm
      try wp_auto
      ihave Hnew : opRespMsgK (GF := GF) p (OpRespM.unpfx q.length (.put rev prev)) $$ [HH Hpv]
      · simp only [OpRespM.unpfx]
        iunfold opRespMsgK
        isplitr
        · ipureintro; exact Hpn
        iexists w, r, h, pk
        iframe #
        iunfold prevKvK at Hpv
        iframe
        ipureintro; exact ⟨Hrn, Hhn⟩
      ihave Hps := Hback $$ %p %_ Hnew
      rw [hset, mapUpTo_set _ _ _ _ hm]
      isplitr
      · ipureintro; rfl
      iframe
    | delete rev n prevs =>
      iunfold opRespMsgK at Hm
      icases Hm with ⟨%Hpn, %w, %r, #HR, #HW, %Hrn, %h, %sl', %ps', HH, %Hhn, #HV, #HD, #HP, #Hsl', Hkvs⟩
      wp_auto
      simp only [Hrn, decide_false, Bool.not_false]
      wp_auto
      wp_apply (wp_D kv r q sl' ps' prevs) $$ [Hkvs] as Hkvs
      · iframe
        iframe #
        ipureintro; exact hkm
      try wp_auto
      ihave Hnew : opRespMsgK (GF := GF) p (OpRespM.unpfx q.length (.delete rev n prevs)) $$ [HH Hkvs]
      · simp only [OpRespM.unpfx]
        iunfold opRespMsgK
        isplitr
        · ipureintro; exact Hpn
        iexists w, r
        iframe #
        isplitr
        · ipureintro; exact Hrn
        iframe
        ipureintro; exact Hhn
      ihave Hps := Hback $$ %p %_ Hnew
      rw [hset, mapUpTo_set _ _ _ _ hm]
      isplitr
      · ipureintro; rfl
      iframe
    | txn rev ok rs' =>
      iunfold opRespMsgK at Hm
      icases Hm with ⟨%Hpn, %w, %r, %h, %sl', %ps', #HR, #HW, %Hrn, HH, %Hhn, #HV, #HS, #HP, #Hsl', Hrs⟩
      wp_auto
      simp only [Hrn, decide_false, Bool.not_false]
      wp_auto
      have hsz' : OpRespM.sizeL rs' < N := by simp only [OpRespM.size] at hsz; omega
      wp_apply (IH rs' hsz' kv r q sl' ps') $$ [Hrs] as Hrs
      · iframe
        iframe #
        ipureintro; exact hkm
      try wp_auto
      ihave Hnew : opRespMsgK (GF := GF) p (OpRespM.unpfx q.length (.txn rev ok rs')) $$ [HH Hrs]
      · simp only [OpRespM.unpfx]
        iunfold opRespMsgK
        isplitr
        · ipureintro; exact Hpn
        iexists w, r, h, sl', ps'
        iframe #
        iframe
        ipureintro; exact ⟨Hrn, Hhn⟩
      ihave Hps := Hback $$ %p %_ Hnew
      rw [hset, mapUpTo_set _ _ _ _ hm]
      isplitr
      · ipureintro; rfl
      iframe
  · iintro ⟨%x, Hr, Hkv, Hps⟩ Hsl
    rw [Hpl, mapUpTo_all]
    try wp_auto
    iapply HΦ
    rw [OpRespM.unpfxL_eq_map]
    iapply (opRespsMsgK_bigSep ps _).2
    iexact Hps

theorem kvPrefix.unprefixTxnResponse.wp_proof
    (wp_G : kvPrefix.unprefixGetResponse.spec (GF := GF) (hG := hG))
    (wp_P : kvPrefix.unprefixPutResponse.spec (GF := GF) (hG := hG))
    (wp_D : kvPrefix.unprefixDeleteResponse.spec (GF := GF) (hG := hG)) :
    kvPrefix.unprefixTxnResponse.spec (GF := GF) (hG := hG) := by
  intro kv resp q sl ps rs
  exact unprefixTxnResponse_wp_size wp_G wp_P wp_D (OpRespM.sizeL rs + 1) rs (Nat.lt_succ_self _)
    kv resp q sl ps

end proof

end EtcdGrove
end Perennial
