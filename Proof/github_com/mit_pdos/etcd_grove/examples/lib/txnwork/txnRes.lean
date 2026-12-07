/-
Lean-first (no Rocq counterpart).

The proof of `txnRes`: by strong induction on the responses' size (a nested transaction's responses
are smaller); the loop appends each response's results (`resOneL`, by its operation's kind: the
branch's `i`-th, a range past its end), its invariant the results of the responses so far
(`resL_take_succ`). `RespsOk` gives each response the kind its getter needs (a delete's for a
delete, a range's for a range, a transaction's for a nested one).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.txnRes
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.nodeTx
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.kvsFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__GetResponseRange
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__GetResponseDeleteRange
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__GetResponseTxn
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

set_option maxHeartbeats 1600000 in
theorem txnRes.wp_proof (wp_nodeTx : nodeTx.spec (GF := GF) (hG := hG))
    (wp_kvsFrom : kvsFrom.spec (GF := GF) (hG := hG))
    (wp_GRR : EtcdGrove.ResponseOp.GetResponseRange.spec (GF := GF) (hG := hG))
    (wp_GRD : EtcdGrove.ResponseOp.GetResponseDeleteRange.spec (GF := GF) (hG := hG))
    (wp_GRT : EtcdGrove.ResponseOp.GetResponseTxn.spec (GF := GF) (hG := hG)) :
    txnRes.spec (GF := GF) (hG := hG) := by
  intro x m t tm ok sl ps ms
  induction hn : sizeOf ms using Nat.strongRecOn generalizing t tm ok sl ps ms with
  | _ n IH =>
  intro hok
  wp_start as ⟨#Hin, #Ht, #Hsl, #Hms⟩
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave ⟨%Hpl, #Hmall⟩ := opRespsMsg_getElem ps ms $$ Hms
  ihave %Hrl := ownSlice_len $$ Hsl
  iunfold txOwn at Ht
  icases Ht with ⟨#Hcm, #Hth, #He, %Hidx⟩
  wp_auto
  obtain ⟨osl, hosl⟩ : ∃ osl, osl = (if ok then t.then' else t.els') := ⟨_, rfl⟩
  ihave #Hol : osl ↦*□ branchL tm ok $$ []
  · rw [hosl]; unfold branchL; cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte]; iexact He
    · simp only [↓reduceIte]; iexact Hth
  wp_join iprop(ops_ptr ↦ osl ∗ t_ptr ↦ t) with [ops t] as ⟨ops, t⟩
  · rw [hosl]; simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
  · rw [hosl]; simp only [↓reduceIte]
    iframe
  ihave %Hll := ownSlice_len $$ Hol
  irename : (in_ptr ↦ x : IProp GF) => Hx
  wp_apply wp_slice_make3 (V := TRes) (W64 0) sl.len ⟨by word, by word⟩ as %o0 ⟨Ho, Hocap, -⟩
  rw [List.replicate_zero]
  ipersist Ho
  rename_i iu
  irename : (iu ↦ zero_val w64 : IProp GF) => Hiu
  ihave HI : (∃ (j u : w64) (r1 : Loc) (os : GoSlice) (rs : List TRes),
      "i" ∷ i_ptr ↦ j ∗ "Hiu" ∷ iu ↦ u ∗ "r" ∷ r_ptr ↦ r1 ∗ "res" ∷ res_ptr ↦ os ∗
      "#Hos" ∷ os ↦*□ rs ∗
      "#Hoso" ∷ ([∗list] y;ym ∈ rs;(resL m tm.idx (branchL tm ok) 0 (ms.take (sint.nat j))), tresOwn y ym) ∗
      "Hoscap" ∷ ownSliceCap TRes os (DFrac.own 1) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len⌝ : IProp GF)
    $$ [i Hiu r res Hocap]
  · iexists W64 0, _, _, o0, []
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero]
    iframe
    isplit
    · iexact Ho
    isplit
    · simp only [resL]; iapply BigSepL2.bigSepL2_nil.2; iempintro
    ipureintro; word
  wp_for HI
  by_cases Hif : sint.Z j < sint.Z sl.len
  · (try simp only [decide_eq_true Hif]); wp_pures; cleanup_bool_decide
    (try wp_auto); cleanup_bool_decide
    list_elem ps (sint.nat j) as p
    rw [if_pos (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len from ⟨Hj.1, Hif⟩)]
    wp_apply wp_load_slice_index sl (sint.Z j) ps DFrac.discard p Hj.1 $$ [Hsl] as -
    · iframe Hsl; ipureintro; exact Hp_lookup
    obtain ⟨mr, Hm⟩ : ∃ mr, ms[sint.nat j]? = some mr := by
      have : sint.nat j < ms.length := by rw [← Hpl, Hrl.1]; word
      exact ⟨ms[sint.nat j], List.getElem?_eq_getElem this⟩
    ihave #HmM := Hmall $$ %(sint.nat j) %p %mr %Hp_lookup %Hm
    have hrok := respsOk_at m tm.idx (branchL tm ok) 0 ms hok (sint.nat j) mr Hm
    rw [Nat.zero_add] at hrok
    have Htk := resL_take_succ m tm.idx (branchL tm ok) ms (sint.nat j) mr Hm
    have h1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
    have h2 : 0 ≤ sint.Z (j + W64 1) ∧ sint.Z (j + W64 1) ≤ sint.Z sl.len := by constructor <;> word
    -- the operation: the branch's `j`-th, a range past its end
    obtain ⟨op, hop⟩ : ∃ op, op = (branchL tm ok).getD (sint.nat j) zTOp := ⟨_, rfl⟩
    rw [← hop] at hrok Htk
    (try wp_auto)
    wp_join iprop(ops_ptr ↦ osl ∗ iu ↦ j ∗
        ∃ op' : TOp, op_ptr ↦ op' ∗ ⌜op'.Kind' = op.Kind' ∧ op'.Sub' = op.Sub'⌝) with [op ops Hiu]
      as ⟨ops, Hiu, %op', op, %Hop'⟩
    · have hlt : sint.nat j < (branchL tm ok).length := by rw [Hll.1]; word
      have hopj : (branchL tm ok)[sint.nat j]? = some op := by
        rw [hop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      have Hb : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z osl.len := ⟨Hj.1, by simpa using Hif⟩
      (try wp_auto)
      (try simp only [Hb, _root_.and_self, ↓reduceIte])
      wp_apply wp_load_slice_index osl (sint.Z j) (branchL tm ok) DFrac.discard op Hj.1 $$ [Hol] as -
      · iframe Hol; ipureintro; exact hopj
      (try wp_auto)
      iframe
      ipureintro; first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl⟩
    · have hge : (branchL tm ok).length ≤ sint.nat j := by rw [Hll.1]; word
      iframe
      ipureintro
      rw [hop, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
      first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl⟩
    obtain ⟨hk', hs'⟩ := Hop'
    -- the operation's kind
    wp_if_destruct
    · -- a put: nothing read from the response
      rw [hk'] at Hif
      wp_apply wp_slice_literal (V := TRes)
        [{ Kind' := W64 1, N' := 0, Ok' := false, KVs' := slice.nil, Count' := 0, More' := false }]
      isplitr
      · ipureintro; rfl
      iintro %l1 ⟨Hl1, -⟩
      wp_apply wp_slice_append_persistent $$ [$Hoscap $Hl1] as %os' ⟨#Hos', Hoscap', -⟩
      · iexact Hos
      wp_for_post
      iframe
      iexists j + W64 1, j, p, os',
        rs ++ [{ Kind' := W64 1, N' := 0, Ok' := false, KVs' := slice.nil, Count' := 0, More' := false }]
      rw [h1, Htk, resOneL_put _ _ _ _ Hif]
      iframe
      isplit
      · iexact Hos'
      isplit
      · iapply BigSepL2.bigSepL2_snoc.2
        isplit
        · iexact Hoso
        · iapply tresLit_zero
      ipureintro; exact h2
    have Hk1 : op.Kind' ≠ W64 1 := by rw [← hk']; exact Hif
    clear Hif
    wp_if_destruct
    · -- a delete: its response is a delete's
      rw [hk'] at Hif
      obtain ⟨rev, nd, prevs, rfl⟩ := respOk_del _ _ _ _ Hif hrok
      iunfold opRespMsg at HmM
      icases HmM with ⟨%Hpn, %w, %dr, #Hresp, #Hdr, %Hdrn, %h, %psl, %pps, #Hh, %Hhn, #Hrev, #Hdel, -⟩
      (try wp_auto)
      wp_apply wp_GRD p w dr $$ []
      · iframe #; ipureintro; exact Hpn
      (try wp_auto)
      simp only [show decide (dr = null) = false from decide_eq_false Hdrn, Bool.not_false]
      wp_pures
      (try wp_auto)
      wp_apply wp_slice_literal (V := TRes)
        [{ Kind' := W64 2, N' := nd, Ok' := false, KVs' := slice.nil, Count' := 0, More' := false }]
      isplitr
      · ipureintro; rfl
      iintro %l1 ⟨Hl1, -⟩
      wp_apply wp_slice_append_persistent $$ [$Hoscap $Hl1] as %os' ⟨#Hos', Hoscap', -⟩
      · iexact Hos
      wp_for_post
      iframe
      iexists j + W64 1, j, p, os',
        rs ++ [{ Kind' := W64 2, N' := nd, Ok' := false, KVs' := slice.nil, Count' := 0, More' := false }]
      rw [h1, Htk, resOneL_del _ _ _ _ _ _ Hif]
      iframe
      isplit
      · iexact Hos'
      isplit
      · iapply BigSepL2.bigSepL2_snoc.2
        isplit
        · iexact Hoso
        · iapply tresLit_n
      ipureintro; exact h2
    have Hk2 : op.Kind' ≠ W64 2 := by rw [← hk']; exact Hif
    clear Hif
    wp_if_destruct
    · -- a range: its response is a range's
      rw [hk'] at Hif
      obtain ⟨rev, kvs, more, count, rfl⟩ := respOk_range _ _ _ _ Hif hrok
      iunfold opRespMsg at HmM
      icases HmM with ⟨%Hpn, %w, %rr, #Hresp, #Hrr, #Hrri⟩
      iunfold txn.rangeResponseIs at Hrri
      icases Hrri with ⟨%Hrrn, %h, %ksl, %kps, #Hh, %Hhn, #Hrev, #Hkvsf, #Hksl, #Hkvsi, #Hmore, #Hcount⟩
      wp_apply wp_slice_literal (V := KV) []
      isplitr
      · ipureintro; rfl
      iintro %e0 ⟨He0, -⟩
      (try wp_auto)
      wp_apply wp_GRR p w rr $$ []
      · iframe #; ipureintro; exact Hpn
      (try wp_auto)
      simp only [show decide (rr = null) = false from decide_eq_false Hrrn, Bool.not_false]
      wp_pures
      (try wp_auto)
      wp_apply (wp_kvsFrom ksl kps kvs) as %out #Hout
      · iframe #
      (try wp_auto)
      wp_apply wp_slice_literal (V := TRes)
        [{ Kind' := W64 0, N' := 0, Ok' := false, KVs' := out, Count' := count, More' := more }]
      isplitr
      · ipureintro; rfl
      iintro %l1 ⟨Hl1, -⟩
      wp_apply wp_slice_append_persistent $$ [$Hoscap $Hl1] as %os' ⟨#Hos', Hoscap', -⟩
      · iexact Hos
      wp_for_post
      iframe
      iexists j + W64 1, j, p, os',
        rs ++ [{ Kind' := W64 0, N' := 0, Ok' := false, KVs' := out, Count' := count, More' := more }]
      rw [h1, Htk, resOneL_range _ _ _ _ _ _ _ Hif]
      iframe
      isplit
      · iexact Hos'
      isplit
      · iapply BigSepL2.bigSepL2_snoc.2
        isplit
        · iexact Hoso
        · iapply tresLit_range
          iexact Hout
      ipureintro; exact h2
    have Hk0 : op.Kind' ≠ W64 0 := by rw [← hk']; exact Hif
    clear Hif
    -- a nested transaction: its response is a transaction's
    obtain ⟨rev, okn, nrs, rfl, hsubok⟩ := respOk_txn _ _ _ _ Hk1 Hk2 Hk0 hrok
    iunfold opRespMsg at HmM
    icases HmM with ⟨%Hpn, %w, %rt, %h, %nsl, %nps, #Hresp, #Hrt, %Hrtn, #Hh, %Hhn, #Hrev, #Hsucc,
      #Hrsf, #Hnsl, #Hnms⟩
    wp_apply wp_nodeTx x m t.idx' op'.Sub' as %t' #Ht'
    · isplit
      · iexact Hin
      · ipureintro; rw [Hidx.1]; exact Hidx.2
    rw [Hidx.1, hs']
    (try wp_auto)
    wp_apply wp_GRT p w rt $$ []
    · iframe #; ipureintro; exact Hpn
    (try wp_auto)
    simp only [show decide (rt = null) = false from decide_eq_false Hrtn, Bool.not_false]
    wp_pures
    (try wp_auto)
    wp_apply wp_slice_literal (V := TRes)
      [{ Kind' := W64 3, N' := 0, Ok' := okn, KVs' := slice.nil, Count' := 0, More' := false }]
    isplitr
    · ipureintro; rfl
    iintro %l1 ⟨Hl1, -⟩
    wp_apply wp_slice_append_persistent $$ [$Hoscap $Hl1] as %os1 ⟨#Hos1, Hoscap1, -⟩
    · iexact Hos
    (try wp_auto)
    have hlt : sizeOf nrs < n := by rw [← hn]; exact sizeOf_txn_lt ms (sint.nat j) rev okn nrs Hm
    wp_apply IH _ hlt t' (nodeTxL m tm.idx (sint.Z op.Sub')) okn nsl nps nrs rfl hsubok $$ []
      as %nout ⟨%nres, #Hnres, #Hnreso⟩
    · iframe #
    (try wp_auto)
    wp_apply wp_slice_append_persistent $$ [$Hoscap1 $Hnres] as %os' ⟨#Hos', Hoscap', -⟩
    · iexact Hos1
    wp_for_post
    iframe
    ihave %Hrsl := BigSepL2.bigSepL2_length $$ Hoso
    iexists j + W64 1, j, p, os',
      (rs ++ [{ Kind' := W64 3, N' := 0, Ok' := okn, KVs' := slice.nil, Count' := 0, More' := false }]) ++ nres
    have hcat : ∀ (A : List TResM) (a : TResM) (B : List TResM), A ++ a :: B = (A ++ [a]) ++ B := by
      intros; simp
    rw [h1, Htk, resOneL_txn _ _ _ _ _ _ Hk1 Hk2 Hk0, hcat]
    iframe
    isplit
    · iexact Hos'
    isplit
    · iapply (BigSepL2.bigSepL2_append (Or.inl (by simp [Hrsl]))).2
      isplit
      · iapply BigSepL2.bigSepL2_snoc.2
        isplit
        · iexact Hoso
        · iapply tresLit_txn
      · iexact Hnreso
    ipureintro; exact h2
  · (try simp only [decide_eq_false Hif, Bool.false_eq_true, ↓reduceIte]); wp_pures
    cleanup_bool_decide; (try wp_auto); cleanup_bool_decide
    have hj : sint.nat j = ms.length := by rw [← Hpl, Hrl.1]; word
    rw [hj, List.take_length]
    iapply HΦ
    iexists rs
    iframe #
    unfold txnResL
    iexact Hoso

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
