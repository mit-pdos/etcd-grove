/-
Lean-first (no Rocq counterpart).

The proof of `rangeVal`: the bound check, the `i`-th response's `GetResponseRange`, then its first key-value's
value.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.rangeVal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__GetResponseRange

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]

theorem rangeVal.wp_proof
    (hGRR : EtcdGrove.ResponseOp.GetResponseRange.spec (GF := GF) (hG := hG)) :
    rangeVal.spec (GF := GF) (hG := hG) := by
  intro r m i hi hra
  wp_start as #Hm
  iunfold txnRespMsg at Hm
  icases Hm with ⟨%Hnn, %h, %sl, %ps, #Hh, #Hhf, #Hsucc, #Hrs, #Hsl, #Hms⟩
  ihave ⟨%Hpl, #Hall⟩ := opRespsMsg_at ps m.resps $$ Hms
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  wp_auto
  wp_if_destruct
  · have hn : m.resps[sint.nat i]? = none := by
      rw [List.getElem?_eq_none_iff]; word
    have hv : rangeValOf m.resps (sint.nat i) = [] := by
      unfold rangeValOf; rw [hn]
    rw [hv]
    iapply HΦ
    itrivial
  have hlt : sint.nat i < ps.length := by word
  obtain ⟨p, hp⟩ : ∃ p, ps[sint.nat i]? = some p := ⟨ps[sint.nat i], List.getElem?_eq_getElem hlt⟩
  obtain ⟨mi, hmi⟩ : ∃ mi, m.resps[sint.nat i]? = some mi :=
    ⟨m.resps[sint.nat i]'(by omega), List.getElem?_eq_getElem _⟩
  obtain ⟨rev, kvs, more, count, rfl⟩ := hra mi hmi
  rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z i ∧ sint.Z i < sint.Z sl.len by word))]
  wp_apply wp_load_slice_index sl (sint.Z i) ps _ p (by word) $$ [Hsl] as -
  · iframe Hsl; ipureintro; rw [show (sint.Z i).toNat = sint.nat i by word]; exact hp
  ihave #Hop := Hall $$ %(sint.nat i) %p %_ %hp %hmi
  iunfold opRespMsg at Hop
  icases Hop with ⟨%Hpnn, %w, %rr, #Hu, #Hw, #Hrr⟩
  ihave #Hpbi : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  wp_apply hGRR p w rr $$ [$Hpbi $Hu $Hw]
  · ipureintro; exact Hpnn
  iunfold txn.rangeResponseIs at Hrr
  icases Hrr with ⟨%Hrrnn, %hh, %ksl, %kps, #Hhh, %Hhhnn, #Hrev, #Hk, #Hkps, #Hkvs, #Hmore, #Hcount⟩
  iunfold txn.kvsIs at Hkvs
  icases Hkvs with ⟨%Hkl, #Hkv⟩
  ihave %Hklen := ownSlice_len _ _ _ $$ Hkps
  rw [decide_eq_false Hrrnn]
  wp_auto
  have hv0 : rangeValOf m.resps (sint.nat i) = firstVal kvs := by
    unfold rangeValOf; rw [hmi]
  rw [hv0]
  wp_if_destruct
  · obtain rfl : kvs = [] := by
      rw [List.eq_nil_iff_length_eq_zero]; word
    rw [show firstVal [] = [] from rfl]
    iapply HΦ
    itrivial
  obtain ⟨kv, kvs', rfl⟩ : ∃ kv kvs', kvs = kv :: kvs' := by
    cases kvs with
    | nil =>
      exfalso
      simp at Hkl
      subst Hkl
      simp at Hklen Hif
      apply Hif
      word
    | cons kv kvs' => exact ⟨kv, kvs', rfl⟩
  obtain ⟨kp, kps', rfl⟩ : ∃ kp kps', kps = kp :: kps' := by
    cases kps with
    | nil => simp at Hkl
    | cons kp kps' => exact ⟨kp, kps', rfl⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z ksl.len by
    simp at Hklen; word))]
  wp_apply wp_load_slice_index ksl (sint.Z (W64 0)) (kp :: kps') _ kp (by decide) $$ [Hkps] as -
  · iframe Hkps; ipureintro; rfl
  ihave #Hkp := Hkv $$ %0 %kp %kv %rfl %rfl
  iunfold txn.kvIs at Hkp
  icases Hkp with ⟨%kks, %kvsl, -, -, -, -, -, #Hval, #Hvsl, -, -⟩
  wp_auto
  wp_apply wp_bytes_to_string kvsl kv.value DFrac.discard $$ [$Hvsl] as -
  rw [show firstVal (kv :: kvs') = kv.value from rfl]
  iapply HΦ
  itrivial

end proof

end leasetiming
end EtcdGrove
end Perennial
