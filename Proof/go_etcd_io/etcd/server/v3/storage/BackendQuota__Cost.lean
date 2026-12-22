/-
`storage.BackendQuota.Cost`'s proof (`server/storage/quota.go`; etcdstorage, 2026-11-20, until then the
trust boundary, an axiom; #89 step 2, 2026-12-10, the exact answer): a put's cost reads its key's and
value's lengths (`costPut`), a transaction's sums its branches' operations and takes the larger
(`costTxn`, `costTxnReq`: a nested transaction recursively, by induction on the operations' size), a lease
grant's is a constant; over the `RequestOp` getters' specs. Each `int` sum is the model's
(`storage.opsCost` of the prefix) when the total fits an `int`: every partial sum is at most it.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.BackendQuota__Cost
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__GetRequestPut
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__GetRequestTxn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3 go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [pb_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- `costPut(r)` of a put request: `256 + len(Key) + len(Value)`, when it fits an `int`. -/
theorem storage.costPut.wp_proof (r : Loc) (o : OpFull) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗ txn.putRequestIs r o }}
      (App (Val (@! storage.costPut)) (Val #r))
    {{ (c : w64), RET #c; ⌜storage.putCost o < 2 ^ 63 → sint.Z c = storage.putCost o⌝ }} := by
  wp_start as #Hr
  iunfold txn.putRequestIs at Hr
  icases Hr with ⟨%Hnn, %ksl, %vsl, %k, %v, %l, %pk, %iv, %il, #HK, #Hk, #HV, #Hv, -, -, -, -, -, %Ho,
    -⟩
  ihave %Hklen := ownSlice_len _ _ _ $$ Hk
  ihave %Hvlen := ownSlice_len _ _ _ $$ Hv
  try wp_auto
  iapply HΦ
  ipureintro
  intro hfit
  subst Ho
  simp only [storage.putCost, txn.putOpOf] at hfit ⊢
  obtain ⟨hk1, hk2⟩ := Hklen
  obtain ⟨hv1, hv2⟩ := Hvlen
  word

/-- `costTxn(r)` of a transaction request with the fields `cs ts es` (as the wire has them): its cost,
when it fits an `int`; by induction on the size of its operations (a nested transaction's are smaller). -/
theorem storage.costTxn.wp_proof
    (hPut : RequestOp.GetRequestPut.spec (GF := GF) (hG := hG))
    (hTxn : RequestOp.GetRequestTxn.spec (GF := GF) (hG := hG)) :
    ∀ (n : Nat) (r : Loc) (cs : List CmpModel) (ts es : List txn.TxnOpW),
      sizeOf ts + sizeOf es < n →
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
          txn.txnRequestIsW r { cmps := cs, thenOps := ts, elseOps := es } }}
        (App (Val (@! storage.costTxn)) (Val #r))
      {{ (c : w64), RET #c; ⌜storage.txnCost { cmps := cs, thenOps := ts, elseOps := es } < 2 ^ 63 →
          sint.Z c = storage.txnCost { cmps := cs, thenOps := ts, elseOps := es }⌝ }} := by
  intro n
  induction n with
  | zero => intro r cs ts es h; omega
  | succ n ih =>
  intro r cs ts es hsz
  -- one operation of a branch (`costTxnReq`, inlined)
  have hreq : ∀ (p : Loc) (op : txn.TxnOpW), sizeOf op ≤ sizeOf ts + sizeOf es →
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
          txn.requestOpIsW p op }}
        (App (Val (@! storage.costTxnReq)) (Val #p))
      {{ (c : w64), RET #c; ⌜storage.opCost op < 2 ^ 63 → sint.Z c = storage.opCost op⌝ }} := by
    intro p op hop
    wp_start as #Hp
    try wp_auto
    cases op
    case put o =>
      wp_apply (hPut p (.put o)) $$ [$Hp] as %rr #Hr
      ihave %Hnn : (⌜rr ≠ null⌝ : IProp GF) $$ []
      · iunfold txn.putRequestIs at Hr; icases Hr with ⟨%H, -⟩; ipureintro; exact H
      try wp_auto
      wp_if_destruct
      · exact absurd rfl Hnn
      wp_apply (storage.costPut.wp_proof rr o) $$ [] as %c %Hc
      · iframe #
      try wp_auto
      iapply HΦ; ipureintro
      simp only [storage.opCost]
      exact Hc
    case txn cs' ts' es' =>
      wp_apply (hPut p (.txn cs' ts' es')) $$ [$Hp] as %rr %Hrn
      subst Hrn
      try wp_auto
      wp_apply (hTxn p (.txn cs' ts' es')) $$ [$Hp] as %tr #Htr
      ihave %Htn : (⌜tr ≠ null⌝ : IProp GF) $$ []
      · iunfold txn.txnRequestIsW at Htr; icases Htr with ⟨%H, -⟩; ipureintro; exact H
      try wp_auto
      wp_if_destruct
      · exact absurd rfl Htn
      have hlt : sizeOf ts' + sizeOf es' < n := by
        simp only [txn.TxnOpW.txn.sizeOf_spec] at hop; omega
      wp_apply (ih tr cs' ts' es' hlt) $$ [] as %c %Hc
      · iframe #
      try wp_auto
      iapply HΦ; ipureintro
      exact Hc
    case get o =>
      wp_apply (hPut p (.get o)) $$ [$Hp] as %rr %Hrn
      subst Hrn
      try wp_auto
      wp_apply (hTxn p (.get o)) $$ [$Hp] as %tr %Htn
      subst Htn
      try wp_auto
      iapply HΦ; ipureintro
      intro _; simp [storage.opCost]
    case delete o =>
      wp_apply (hPut p (.delete o)) $$ [$Hp] as %rr %Hrn
      subst Hrn
      try wp_auto
      wp_apply (hTxn p (.delete o)) $$ [$Hp] as %tr %Htn
      subst Htn
      try wp_auto
      iapply HΦ; ipureintro
      intro _; simp [storage.opCost]
  wp_start as #Hf
  iunfold txn.txnRequestIsW at Hf
  icases Hf with ⟨%Hrnn, %csl, %ssl, %fsl, %cps, %sps, %fps, #Hc, #Hcs, #Hcm, #Hs, #Hss, #Hsm, #Hfl, #Hfs,
    #Hfm⟩
  ihave %Hslen := ownSlice_len _ _ _ $$ Hss
  ihave %Hflen := ownSlice_len _ _ _ $$ Hfs
  ihave %Hsml := txn.requestOpsIsW_length sps ts $$ Hsm
  ihave %Hfml := txn.requestOpsIsW_length fps es $$ Hfm
  have Hts_le : storage.opsCost ts ≤ storage.txnCost { cmps := cs, thenOps := ts, elseOps := es } := by
    simp only [storage.txnCost]; omega
  have Hes_le : storage.opsCost es ≤ storage.txnCost { cmps := cs, thenOps := ts, elseOps := es } := by
    simp only [storage.txnCost]; omega
  try wp_auto
  -- the success branch
  ihave IH : (∃ (k : w64) (uv : Loc) (acc : w64), "i" ∷ i_ptr ↦ k ∗ "u" ∷ u_ptr ↦ uv ∗
      "acc" ∷ sizeSuccess_ptr ↦ acc ∗ "%HkS" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z ssl.len⌝ ∗
      "%HaccS" ∷ ⌜storage.txnCost { cmps := cs, thenOps := ts, elseOps := es } < 2 ^ 63 →
        sint.Z acc = ((ts.take (sint.nat k)).map storage.opCost).sum⌝ : IProp GF)
      $$ [i u sizeSuccess]
  · iexists W64 0, _, _
    iframe
    ipureintro; exact ⟨⟨by decide, by word⟩, fun _ => by
      rw [show sint.nat (W64 0) = 0 from rfl]; simp only [List.take_zero, List.map_nil, List.sum_nil]; rfl⟩
  wp_for IH
  wp_if_destruct
  · obtain ⟨hk0, hkl⟩ := HkS
    have hlt : sint.nat k < sps.length := by have := Hslen.1; word
    list_elem sps (sint.nat k) as p
    simp only [show (0 ≤ sint.Z k ∧ sint.Z k < sint.Z ssl.len) from ⟨hk0, Hif⟩, _root_.and_self,
      ite_true]
    wp_apply wp_load_slice_index ssl (sint.Z k) sps DFrac.discard p hk0 $$ [Hss] as -
    · iframe Hss; ipureintro; exact Hp_lookup
    ihave ⟨%op, %Hop, #Hp⟩ := txn.requestOpsIsW_elem sps ts (sint.nat k) p Hp_lookup $$ Hsm
    have hle : sizeOf op ≤ sizeOf ts + sizeOf es := by
      have := List.sizeOf_lt_of_mem (List.mem_of_getElem? Hop); omega
    try wp_auto
    wp_apply (hreq p op hle) $$ [] as %c %Hcop
    · iframe #
    try wp_auto
    wp_for_post
    iframe
    iexists k + W64 1, p, _
    iframe
    ipureintro
    refine ⟨⟨by word, by word⟩, fun hfit => ?_⟩
    have hop_le : storage.opCost op ≤ storage.opsCost ts :=
      storage.opCost_le_of_mem (List.mem_of_getElem? Hop)
    have hpre := storage.opsCost_take_le ts (sint.nat k + 1)
    have hsucc := storage.opsCost_take_succ ts (sint.nat k) op Hop
    have hc := Hcop (by omega)
    have ha := HaccS hfit
    have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by word
    rw [hk1, hsucc]
    rw [hsucc] at hpre
    word
  have HS : storage.txnCost { cmps := cs, thenOps := ts, elseOps := es } < 2 ^ 63 →
      sint.Z acc = storage.opsCost ts := by
    intro hfit
    have hnl : ¬ sint.Z k < sint.Z ssl.len := Hif
    have hkn : sint.nat k = ts.length := by
      obtain ⟨hk0, hkl⟩ := HkS; have := Hslen.1; word
    rw [HaccS hfit, hkn, List.take_length, ← storage.opsCost_eq_sum]
  try wp_auto
  -- the failure branch
  ihave IH : (∃ (kf : w64) (uvf : Loc) (accf : w64), "i" ∷ i_ptr ↦ kf ∗ "u" ∷ u_ptr ↦ uvf ∗
      "acc" ∷ sizeFailure_ptr ↦ accf ∗ "%HkF" ∷ ⌜0 ≤ sint.Z kf ∧ sint.Z kf ≤ sint.Z fsl.len⌝ ∗
      "%HaccF" ∷ ⌜storage.txnCost { cmps := cs, thenOps := ts, elseOps := es } < 2 ^ 63 →
        sint.Z accf = ((es.take (sint.nat kf)).map storage.opCost).sum⌝ : IProp GF)
      $$ [i u sizeFailure]
  · iexists W64 0, _, _
    iframe
    ipureintro; exact ⟨⟨by decide, by word⟩, fun _ => by
      rw [show sint.nat (W64 0) = 0 from rfl]; simp only [List.take_zero, List.map_nil, List.sum_nil]; rfl⟩
  wp_for IH
  wp_if_destruct
  · obtain ⟨hk0, hkl⟩ := HkF
    have hlt : sint.nat kf < fps.length := by have := Hflen.1; word
    list_elem fps (sint.nat kf) as p
    simp only [show (0 ≤ sint.Z kf ∧ sint.Z kf < sint.Z fsl.len) from ⟨hk0, Hif⟩, _root_.and_self,
      ite_true]
    wp_apply wp_load_slice_index fsl (sint.Z kf) fps DFrac.discard p hk0 $$ [Hfs] as -
    · iframe Hfs; ipureintro; exact Hp_lookup
    ihave ⟨%op, %Hop, #Hp⟩ := txn.requestOpsIsW_elem fps es (sint.nat kf) p Hp_lookup $$ Hfm
    have hle : sizeOf op ≤ sizeOf ts + sizeOf es := by
      have := List.sizeOf_lt_of_mem (List.mem_of_getElem? Hop); omega
    try wp_auto
    wp_apply (hreq p op hle) $$ [] as %c %Hcop
    · iframe #
    try wp_auto
    wp_for_post
    iframe
    iexists kf + W64 1, p, _
    iframe
    ipureintro
    refine ⟨⟨by word, by word⟩, fun hfit => ?_⟩
    have hop_le : storage.opCost op ≤ storage.opsCost es :=
      storage.opCost_le_of_mem (List.mem_of_getElem? Hop)
    have hpre := storage.opsCost_take_le es (sint.nat kf + 1)
    have hsucc := storage.opsCost_take_succ es (sint.nat kf) op Hop
    have hc := Hcop (by omega)
    have ha := HaccF hfit
    have hk1 : sint.nat (kf + W64 1) = sint.nat kf + 1 := by word
    rw [hk1, hsucc]
    rw [hsucc] at hpre
    word
  have HF : storage.txnCost { cmps := cs, thenOps := ts, elseOps := es } < 2 ^ 63 →
      sint.Z accf = storage.opsCost es := by
    intro hfit
    have hnl : ¬ sint.Z kf < sint.Z fsl.len := Hif
    have hkn : sint.nat kf = es.length := by
      obtain ⟨hk0, hkl⟩ := HkF; have := Hflen.1; word
    rw [HaccF hfit, hkn, List.take_length, ← storage.opsCost_eq_sum]
  try wp_auto
  -- the larger sum
  wp_if_destruct
  · try wp_auto
    iapply HΦ; ipureintro
    intro hfit
    have h1 := HS hfit
    have h2 := HF hfit
    have hlt : sint.Z acc < sint.Z accf := by simpa using Hif
    simp only [storage.txnCost] at hfit ⊢
    omega
  · try wp_auto
    iapply HΦ; ipureintro
    intro hfit
    have h1 := HS hfit
    have h2 := HF hfit
    have hlt : ¬ sint.Z acc < sint.Z accf := by simpa using Hif
    simp only [storage.txnCost] at hfit ⊢
    omega

/-- **`Cost(r)`**: the request's cost when it fits an `int`. -/
theorem storage.BackendQuota.Cost.wp_proof
    (hPut : RequestOp.GetRequestPut.spec (GF := GF) (hG := hG))
    (hTxn : RequestOp.GetRequestTxn.spec (GF := GF) (hG := hG)) :
    storage.BackendQuota.Cost.spec (GF := GF) (hG := hG) := by
  intro q t r rm
  cases rm with
  | put o =>
    simp only [storage.quotaReqOkM]
    wp_start as #Hq
    try wp_auto
    icases Hq with ⟨%Ht, #Hr⟩
    subst Ht
    wp_auto
    wp_apply (storage.costPut.wp_proof r o) $$ [] as %c %Hc
    · iframe #
    try wp_auto
    iapply HΦ; ipureintro
    exact Hc
  | txn tw =>
    simp only [storage.quotaReqOkM]
    wp_start as #Hq
    try wp_auto
    icases Hq with ⟨%Ht, #Hr⟩
    subst Ht
    wp_auto
    obtain ⟨cs, ts, es⟩ := tw
    wp_apply (storage.costTxn.wp_proof hPut hTxn _ r cs ts es (Nat.lt_succ_self _)) $$ [] as %c %Hc
    · iframe #
    try wp_auto
    iapply HΦ; ipureintro
    exact Hc
  | leaseGrant =>
    simp only [storage.quotaReqOkM]
    wp_start as #Hq
    try wp_auto
    icases Hq with %Ht
    subst Ht
    wp_auto
    iapply HΦ; ipureintro
    intro _
    simp only [storage.QuotaReq.cost]
    rfl

end proof

end EtcdGrove
end Perennial
