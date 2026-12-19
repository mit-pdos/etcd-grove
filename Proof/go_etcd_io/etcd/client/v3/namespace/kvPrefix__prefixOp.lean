/-
Proof of `Spec/go_etcd_io/etcd/client/v3/namespace/kvPrefix__prefixOp.lean`. Lean-first. `prefixOp` and `prefixOps` call each other:
the proof is by induction on the tree's size (`OpT.psize`), `prefixOps`' calls through `prefixOps_wp_of`.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__prefixOp
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__prefixInterval
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__prefixCmps
public import Spec.go_etcd_io.etcd.client.v3.Op__IsTxn
public import Spec.go_etcd_io.etcd.client.v3.Op__Txn
public import Spec.go_etcd_io.etcd.client.v3.Op__KeyBytes
public import Spec.go_etcd_io.etcd.client.v3.Op__RangeBytes
public import Spec.go_etcd_io.etcd.client.v3.Op__WithKeyBytes
public import Spec.go_etcd_io.etcd.client.v3.Op__WithRangeBytes
public import Spec.go_etcd_io.etcd.client.v3.OpTxn
public import Proof.go_etcd_io.etcd.client.v3.namespace.PfxOpsLoop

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

theorem prefixOp_wp_size
    (wp_PI : kvPrefix.prefixInterval.spec (GF := GF) (hG := hG))
    (wp_prefixCmps : kvPrefix.prefixCmps.spec (GF := GF) (hG := hG))
    (wp_IsTxn : Op.IsTxn.spec (GF := GF) (hG := hG))
    (wp_Txn : Op.Txn.spec (GF := GF) (hG := hG))
    (wp_KeyBytes : Op.KeyBytes.spec (GF := GF) (hG := hG))
    (wp_RangeBytes : Op.RangeBytes.spec (GF := GF) (hG := hG))
    (wp_WithKeyBytes : Op.WithKeyBytes.spec (GF := GF) (hG := hG))
    (wp_WithRangeBytes : Op.WithRangeBytes.spec (GF := GF) (hG := hG))
    (wp_OpTxn : OpTxn.spec (GF := GF) (hG := hG)) :
    ∀ N : Nat, prefixOpBelow (GF := GF) (hG := hG) N := by
  intro N
  induction N with
  | zero => intro kv q op t h; omega
  | succ N IH =>
  intro kv q op t hN
  cases t with
  | leaf o =>
    wp_start as ⟨#Hq, #Ht, %Hok⟩
    icases (opTAtC_leaf (GF := GF) op o).1 $$ Ht with ⟨#Hf, %Ht4⟩
    have hsz : opSizeOk (o.pfx q) := Hok.2
    have hb := opSizeOk_pfx_bounds q o hsz
    ihave Hf2 := Hf
    iunfold opFullAt at Hf2
    icases Hf2 with ⟨#Hat, -, %Hpf, -, -⟩
    ihave Hat2 := Hat
    iunfold opAt at Hat2
    icases Hat2 with ⟨-, #Hend⟩
    ihave %Hel := ownSlice_len _ _ _ $$ Hend
    wp_auto
    wp_apply wp_IsTxn $$ [$op $Hf] as op
    simp only [show decide (o.t = W64 4) = false from decide_eq_false Ht4]
    wp_auto
    wp_apply wp_KeyBytes $$ [$op $Hf] as %ksl ⟨op, #Hk⟩
    try wp_auto
    wp_apply wp_RangeBytes $$ [$op $Hat] as %esl ⟨op, #He⟩
    try wp_auto
    wp_apply (wp_PI kv q ksl esl o.key o.base.rangeEnd DFrac.discard DFrac.discard) $$ [$Hq $Hk $He]
      as %k' %e' ⟨-, -, Hk', He', %He0⟩
    · ipureintro; exact hb
    imod (ownSlice_persist _ _ _) $$ Hk' with #Hk'
    imod (ownSlice_persist _ _ _) $$ He' with #He'
    try wp_auto
    wp_apply wp_WithKeyBytes $$ [$op $Hf $Hk'] as ⟨op, #Hf1⟩
    try wp_auto
    wp_apply wp_WithRangeBytes $$ [$op $Hf1 $He'] as ⟨op, #Hf2⟩
    try wp_auto
    iapply HΦ
    have hr : o.rangeEndSet = false → decide (e' ≠ slice.nil) = false := by
      intro h0
      have hend : op.end' = slice.nil := Hpf.2.2.2.2.2.2.2 h0
      have h1 : o.base.rangeEnd.length = 0 := by have := Hel.1; rw [hend] at this; exact this
      simp [He0 (List.eq_nil_of_length_eq_zero h1)]
    simp only [OpT.pfx]
    iapply (opTAtC_leaf (GF := GF) _ _).2
    isplitl
    · iapply opFullAt_pfx_rangeEndSet _ q o (decide (e' ≠ slice.nil)) hr
      have heq : ({ o.pfx q with rangeEndSet := decide (e' ≠ slice.nil) } : OpFull) =
          { ({ o with key := q ++ o.key } : OpFull) with
            base := { ({ o with key := q ++ o.key } : OpFull).base with rangeEnd := nsEndGo q o.base.rangeEnd },
            rangeEndSet := decide (e' ≠ slice.nil) } := by
        rw [nsEndGo_ok q _ Hok.1]; rfl
      rw [heq]
      iexact Hf2
    · ipureintro; exact Ht4
  | txn o cs ts es =>
    wp_start as ⟨#Hq, #Ht, %Hok⟩
    iunfold opTAtC at Ht
    icases Ht with ⟨#Hf, %Ht4, #Hcs, %tvs, %evs, #Htv, #Hev, -, #Htl, #Hel⟩
    have hps : OpT.psizeL ts < N ∧ OpT.psizeL es < N := by simp only [OpT.psize] at hN; omega
    obtain ⟨hcs, hts, hes⟩ := Hok.2
    ihave #Hto : opsTAt (GF := GF) op.thenOps' ts $$ []
    · iunfold opsTAt; iexists tvs; iframe #
    ihave #Heo : opsTAt (GF := GF) op.elseOps' es $$ []
    · iunfold opsTAt; iexists evs; iframe #
    wp_auto
    wp_apply wp_IsTxn $$ [$op $Hf] as op
    simp only [show decide (o.t = W64 4) = true from decide_eq_true Ht4]
    wp_auto
    wp_apply wp_Txn $$ [$op] as op
    try wp_auto
    wp_apply wp_prefixCmps $$ [$Hq $Hcs] as %csl' #Hcs'
    · ipureintro; exact ⟨Hok.1, fun m hm => cmpSizeOk_pfx_bounds q m (hcs m hm)⟩
    try wp_auto
    wp_apply (prefixOps_wp_of N IH kv q op.thenOps' ts hps.1) $$ [$Hq $Hto] as %tsl' #Hts'
    · ipureintro; exact ⟨Hok.1, hts⟩
    try wp_auto
    wp_apply (prefixOps_wp_of N IH kv q op.elseOps' es hps.2) $$ [$Hq $Heo] as %esl' #Hes'
    · ipureintro; exact ⟨Hok.1, hes⟩
    try wp_auto
    wp_apply wp_OpTxn $$ [$Hcs'] as %op' ⟨#Hf', #Hc', %Hs'⟩
    try wp_auto
    iapply HΦ
    simp only [OpT.pfx]
    iapply opTAtC_opTxn op' _ tsl' esl' _ _ Hs'
    iframe #

theorem kvPrefix.prefixOp.wp_proof
    (wp_PI : kvPrefix.prefixInterval.spec (GF := GF) (hG := hG))
    (wp_prefixCmps : kvPrefix.prefixCmps.spec (GF := GF) (hG := hG))
    (wp_IsTxn : Op.IsTxn.spec (GF := GF) (hG := hG))
    (wp_Txn : Op.Txn.spec (GF := GF) (hG := hG))
    (wp_KeyBytes : Op.KeyBytes.spec (GF := GF) (hG := hG))
    (wp_RangeBytes : Op.RangeBytes.spec (GF := GF) (hG := hG))
    (wp_WithKeyBytes : Op.WithKeyBytes.spec (GF := GF) (hG := hG))
    (wp_WithRangeBytes : Op.WithRangeBytes.spec (GF := GF) (hG := hG))
    (wp_OpTxn : OpTxn.spec (GF := GF) (hG := hG)) :
    kvPrefix.prefixOp.spec (GF := GF) (hG := hG) := by
  intro kv q op t
  exact prefixOp_wp_size wp_PI wp_prefixCmps wp_IsTxn wp_Txn wp_KeyBytes wp_RangeBytes wp_WithKeyBytes
    wp_WithRangeBytes wp_OpTxn (OpT.psize t + 1) kv q op t (Nat.lt_succ_self _)

end proof

end EtcdGrove
end Perennial
