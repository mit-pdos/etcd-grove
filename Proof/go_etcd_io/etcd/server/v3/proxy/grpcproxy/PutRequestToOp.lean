/- Build the proxy's option slice in request order and recover the same put operation. -/
module

public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.PutRequestToOp
public import Proof.go_etcd_io.etcd.client.v3.OptsOwn
public import Spec.go_etcd_io.etcd.client.v3.WithLease
public import Spec.go_etcd_io.etcd.client.v3.WithIgnoreValue
public import Spec.go_etcd_io.etcd.client.v3.WithIgnoreLease
public import Spec.go_etcd_io.etcd.client.v3.WithPrevKV
public import Spec.go_etcd_io.etcd.client.v3.OpPut

@[expose] public section

set_option maxHeartbeats 2000000
noncomputable section

namespace Perennial.EtcdGrove.grpcproxy

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

theorem PutRequestToOp.wp_proof
    (wp_WithLease : WithLease.spec (GF := GF) (hG := hG))
    (wp_WithIgnoreValue : WithIgnoreValue.spec (GF := GF) (hG := hG))
    (wp_WithIgnoreLease : WithIgnoreLease.spec (GF := GF) (hG := hG))
    (wp_WithPrevKV : WithPrevKV.spec (GF := GF) (hG := hG))
    (wp_OpPut : OpPut.spec (GF := GF) (hG := hG)) :
    PutRequestToOp.spec (GF := GF) (hG := hG) := by
  intro p o
  wp_start as #Hp
  iunfold txn.putRequestIs at Hp
  icases Hp with ⟨-, %ksl, %vsl, %k, %v, %lease, %pk, %iv, %il,
    #Hk, #Hks, #Hv, #Hvs, #Hlse, #Hpk, #Hiv, #Hil, -, %heq, -⟩
  subst o
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_WithLease lease $$ [$Pc] as %f0 #Hf0
  wp_apply wp_slice_literal (l := [f0])
  isplitr
  · ipureintro; rfl
  iintro %lit ⟨Hlit, -⟩
  ihave Hnil := ownSlice_nil (V := GoFunc) (GF := GF) (DFrac.own 1)
  ihave Hnilc := ownSliceCap_nil (V := GoFunc) (GF := GF)
  wp_apply wp_slice_append (V := GoFunc) slice.nil [] _ [f0] (DFrac.own 1)
    $$ [$Hnil $Hnilc $Hlit] as %s0 ⟨Hs0, Hc0, -⟩
  let gs0 := [withLeaseM lease]
  ihave Ho : optsOwn s0 gs0 $$ [Hs0 Hc0]
  · iapply optsOwn_one s0 f0 (withLeaseM lease)
    iframe Hc0 Hf0
    iExactEq Hs0; rfl
  (try wp_auto)
  let gs1 := gs0 ++ (if iv then [withIgnoreValueM] else [])
  wp_join iprop(∃ sl, opts_ptr ↦ sl ∗ optsOwn sl gs1)
    at (if: _ then _ else _) with [opts Ho] as ⟨%s1, opts, Ho⟩
  · unfold gs1
    cases iv
    · wp_auto
      wp_join_done
      iexists s0
      iframe opts
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      iexact Ho
    wp_auto
    wp_apply wp_WithIgnoreValue $$ [$Pc] as %f #Hf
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
    iframe opts
    simp only [↓reduceIte]
    iapply optsOwn_snoc $$ [$Hs' $Hc' $Hl $Hf]
  let gs2 := gs1 ++ (if il then [withIgnoreLeaseM] else [])
  wp_join iprop(∃ sl, opts_ptr ↦ sl ∗ optsOwn sl gs2)
    at (if: _ then _ else _) with [opts Ho] as ⟨%s2, opts, Ho⟩
  · unfold gs2
    cases il
    · wp_auto
      wp_join_done
      iexists s1
      iframe opts
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      iexact Ho
    wp_auto
    wp_apply wp_WithIgnoreLease $$ [$Pc] as %f #Hf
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
    iframe opts
    simp only [↓reduceIte]
    iapply optsOwn_snoc $$ [$Hs' $Hc' $Hl $Hf]
  let gs3 := gs2 ++ (if pk then [withPrevKVM] else [])
  wp_join iprop(∃ sl, opts_ptr ↦ sl ∗ optsOwn sl gs3)
    at (if: _ then _ else _) with [opts Ho] as ⟨%s3, opts, Ho⟩
  · unfold gs3
    cases pk
    · wp_auto
      wp_join_done
      iexists s2
      iframe opts
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      iexact Ho
    wp_auto
    wp_apply wp_WithPrevKV $$ [$Pc] as %f #Hf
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
    iframe opts
    simp only [↓reduceIte]
    iapply optsOwn_snoc $$ [$Hs' $Hc' $Hl $Hf]
  imod optsOwn_persist _ _ $$ Ho with #Hopts
  (try wp_auto)
  wp_apply wp_bytes_to_string ksl k DFrac.discard $$ [$Hks] as -
  (try wp_auto)
  wp_apply wp_bytes_to_string vsl v DFrac.discard $$ [$Hvs] as -
  (try wp_auto)
  have hmodel : opPutModel k v gs3 = txn.putOpOf k v lease pk iv il := by
    unfold gs3 gs2 gs1 gs0
    cases iv <;> cases il <;> cases pk <;> rfl
  wp_apply wp_OpPut k v s3 gs3 $$ [$Pc $Hopts] as %op #Hop
  · ipureintro
    rw [hmodel]
    simp [OpFull.putPanics, txn.putOpOf, OpFull.newOp, OpModel.zero]
  (try wp_auto)
  iapply HΦ
  rw [← hmodel]
  iexact Hop

end Perennial.EtcdGrove.grpcproxy
end
