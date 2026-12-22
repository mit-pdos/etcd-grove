/- Proxy conversion of a DeleteRange request. -/
module
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.DelRequestToOp
public import Spec.go_etcd_io.etcd.client.v3.WithRange
public import Spec.go_etcd_io.etcd.client.v3.WithPrevKV
public import Spec.go_etcd_io.etcd.client.v3.OpDelete
public import Proof.go_etcd_io.etcd.client.v3.OptsOwn

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

private def rangeOpts (e : GoString) : List (OpFull → OpFull) :=
  if e = [] then [] else [withRangeM e]

private def delOpts (e : GoString) (prev : Bool) : List (OpFull → OpFull) :=
  rangeOpts e ++ if prev then [withPrevKVM] else []

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
private theorem deleteModel (k e : GoString) (prev : Bool) :
    ¬ opDeletePanics k (delOpts e prev) ∧
    opDeleteModel k (delOpts e prev) = txn.deleteOpOf k e prev := by
  cases prev <;> cases e <;>
    simp [opDeletePanics, opGetPanics, OpFull.deletePanics, delOpts, rangeOpts, txn.deleteOpOf,
      withPrevKVM, op_simps]

theorem DelRequestToOp.wp_proof
    (wp_WithRange : WithRange.spec (GF := GF) (hG := hG))
    (wp_WithPrevKV : WithPrevKV.spec (GF := GF) (hG := hG))
    (wp_OpDelete : OpDelete.spec (GF := GF) (hG := hG)) :
    DelRequestToOp.spec (GF := GF) (hG := hG) := by
  intro r o
  wp_start as #Hr
  iunfold txn.deleteRangeRequestIs at Hr
  icases Hr with ⟨%_, %ksl, %esl, %k, %e, %prev, #Hk, #Hks, #He, #Hes, #Hp, %ho, -, %hen⟩
  ihave %hlen := ownSlice_len _ _ _ $$ Hes
  rw [txn.rangeEndOf_ok esl e hlen.1 hen] at ho
  subst o
  wp_auto
  ihave Hnil := ownSlice_nil (V := GoFunc) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := GoFunc) (GF := GF)
  ihave Ho := optsOwn_nil _ $$ [$Hnil $Hcap]
  wp_join iprop(∃ s, r_ptr ↦ r ∗ opts_ptr ↦ s ∗ optsOwn s (rangeOpts e)) with [r opts Ho]
    as ⟨%s1, r, opts, Ho⟩
  · iexists _
    iframe opts r
    have he : e = [] := by apply List.eq_nil_of_length_eq_zero; word
    simp only [he, rangeOpts, ↓reduceIte]
    iexact Ho
  · have hne : e ≠ [] := by intro h; subst e; simp at hlen; word
    wp_apply wp_bytes_to_string $$ [$Hes] as -
    wp_apply wp_WithRange e as %f #Hf
    wp_apply wp_slice_literal (l := [f])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, -⟩
    iunfold optsOwn at Ho
    icases Ho with ⟨%fs, Hs, Hc, Hl⟩
    wp_apply wp_slice_append $$ [$Hs $Hc $Hl1] as %s' ⟨Hs', Hc', -⟩
    (try wp_auto)
    wp_join_done
    iexists s'
    iframe opts r
    rw [show rangeOpts e = [] ++ [withRangeM e] by simp [rangeOpts, hne]]
    iapply optsOwn_snoc $$ [$Hs' $Hc' $Hl $Hf]
  wp_join iprop(∃ s, r_ptr ↦ r ∗ opts_ptr ↦ s ∗ optsOwn s (delOpts e prev)) with [r opts Ho]
    as ⟨%s2, r, opts, Ho⟩
  · iexists _
    iframe opts r
    simp only [delOpts, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    iexact Ho
  · wp_apply wp_WithPrevKV as %f #Hf
    wp_apply wp_slice_literal (l := [f])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, -⟩
    iunfold optsOwn at Ho
    icases Ho with ⟨%fs, Hs, Hc, Hl⟩
    wp_apply wp_slice_append $$ [$Hs $Hc $Hl1] as %s' ⟨Hs', Hc', -⟩
    (try wp_auto)
    wp_join_done
    iexists s'
    iframe opts r
    simp only [delOpts, ↓reduceIte]
    iapply optsOwn_snoc $$ [$Hs' $Hc' $Hl $Hf]
  imod optsOwn_persist $$ Ho with #Hopts
  wp_apply wp_bytes_to_string $$ [$Hks] as -
  wp_apply wp_OpDelete k s2 (delOpts e prev) $$ [] as %op #Hat
  · iframe Hopts
    ipureintro; exact (deleteModel k e prev).1
  iapply HΦ
  rw [← (deleteModel k e prev).2]
  iexact Hat

end Perennial.EtcdGrove.grpcproxy
end
