/-
Lean-first (no Rocq counterpart).

The proof of `kubernetes.Client.Count` over a client view (`Client.Count.specV`): the options `[WithPrefix(),
WithCountOnly()]`, then the range through the view's `*kv` (`ClientView.rangeLaw`); the server's count of a
count-only range is the size of its selection (`txn.srvCount`), the prefix's keys (`k8s.inRange_page`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.kubernetes.ListPage
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.GetLatest
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__CountV
public import Spec.go_etcd_io.etcd.client.v3.WithPrefix
public import Spec.go_etcd_io.etcd.client.v3.WithCountOnly
public import Proof.go_etcd_io.etcd.client.v3.InvOpLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kubernetes

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open go_etcd_io.etcd.server.v3.etcdserver etcd_txnlin EtcdGrove.k8s

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.kubernetes.Assumptions]

/-- The range `Count` sends: from the prefix (`"\x00"` for an empty one) to the prefix's end, the count only. -/
private theorem rangeWireOf_count (pfx : GoString) :
    rangeWireOf (opGetModel pfx [withPrefixM, withCountOnlyM]) =
      txn.rangeOpOf (if pfx = [] then [W8 0] else pfx) (prefixRangeEnd pfx) (W64 0) (W64 0) (W32 0) (W32 0)
        false false true (W64 0) (W64 0) (W64 0) (W64 0) := by
  by_cases h : pfx = []
  · subst h; rfl
  · simp only [opGetModel, opFold, List.foldl, withPrefixM, OpFull.getInit, OpFull.newOp, h, ↓reduceIte]
    rfl

/-- The server's count of that range. -/
private theorem srvCount_count (pfx : GoString) (s : KVStore) :
    txn.srvCount (rangeWireOf (opGetModel pfx [withPrefixM, withCountOnlyM])) s.kvs true =
      W64 ((fromL s pfx true (if pfx = [] then [W8 0] else pfx)).length : Int) := by
  rw [rangeWireOf_count]
  have hst : pfx <+: (if pfx = [] then [W8 0] else pfx) := by
    split
    · rename_i h; rw [h]; exact List.nil_prefix
    · exact List.prefix_refl _
  generalize (if pfx = [] then [W8 0] else pfx) = start at hst
  have hR : rangeIn s.kvs (txn.rangeOpOf start (prefixRangeEnd pfx) (W64 0) (W64 0) (W32 0) (W32 0)
      false false true (W64 0) (W64 0) (W64 0) (W64 0)) = fromL s pfx true start := by
    unfold rangeIn fromL
    apply List.filter_congr
    intro v _
    exact inRange_page pfx start v.key hst
  unfold txn.srvCount
  rw [hR]
  rfl

theorem Client.Count.wp_proofV (wp_WithPrefix : WithPrefix.spec (GF := GF) (hG := hG))
    (wp_WithCountOnly : WithCountOnly.spec (GF := GF) (hG := hG)) :
    Client.Count.specV (GF := GF) (hG := hG) := by
  intro _ kc W ci cd pfx opts Q hkf hrange hpl
  wp_start as ⟨Hlt, Hcl, #Hctx, #Hce, #Hau⟩
  wp_auto
  wp_apply wp_WithPrefix as %f1 #Hf1
  wp_apply wp_WithCountOnly as %f2 #Hf2
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  ipersist Hsl
  wp_auto
  generalize hsl : slice.mk sl _ _ = optsSl
  have hfs : [f1, zero_val GoFunc].set (sint.nat (W64 (0 + 1))) f2 = [f1, f2] := by
    show [f1, zero_val GoFunc].set 1 f2 = [f1, f2]; rfl
  ihave #Hopts : optsAt optsSl ([withPrefixM, withCountOnlyM] : List (OpFull → OpFull)) $$ []
  · iunfold optsAt
    iexists _
    iframe Hsl
    isplitr
    · ipureintro; rw [hfs]; rfl
    imodintro
    iintro %i %f %g %Hf %Hg
    rw [hfs] at Hf
    rcases i with _ | _ | i
    · cases Hf; cases Hg; iexact Hf1
    · cases Hf; cases Hg; iexact Hf2
    · simp at Hf
  ihave #Hopts' := optsAt_res _ _ iprop(True) $$ Hopts
  ihave ⟨%api, #Hkvf, #Hkv⟩ := hkf kc.Client' $$ Hcl
  wp_auto
  have hw := rangeWireOf_count pfx
  have hss : (opGetModel pfx [withPrefixM, withCountOnlyM]).base.sortSet = false := by
    by_cases h : pfx = [] <;>
      simp [opGetModel, opFold, withPrefixM, withCountOnlyM, OpFull.getInit, OpFull.newOp, OpModel.zero, h]
  have hrev0 : (rangeWireOf (opGetModel pfx [withPrefixM, withCountOnlyM])).base.rev = W64 0 := by
    rw [hw]; rfl
  have hrev1 : (withPrefixM (OpFull.getInit pfx)).base.rev = W64 0 := hrev0
  wp_apply (hrange api ci cd pfx _ [withPrefixM, withCountOnlyM] iprop(True) Q (by rw [hw]; rfl)
      (opSizeOk_opGetModel (K := 2 ^ 27) (E := 2 ^ 27) (V := 0)
        (optsKeep_cons (withPrefixM_keep (by decide) (by decide)) (optsKeep_cons withCountOnlyM_keep
          (optsKeep_nil _ _ _))) hpl (by decide))) $$ [$Hlt]
      as %resp %err ⟨Hlt, -, Hout⟩
  · iframe #
    isplitl []
    · rw [hss]; iapply sortNamesIf_false
    ipureintro
    refine ⟨?_, ?_⟩
    · unfold opGetPanics opFold OpFull.newOp
      by_cases h : pfx = [] <;> simp [withPrefixM, withCountOnlyM]
    · by_cases h : pfx = [] <;> simp [opGetModel, opFold, withPrefixM, withCountOnlyM, OpFull.getInit, h]
  icases Hout with (⟨%Herr, %m, %σ, Hm, #HQ, %Hσ⟩ | ⟨⟨%Herr, %Hrn⟩, #Hke, Heo⟩)
  · subst Herr
    obtain ⟨-, hcnt, -, -, hb, -⟩ := Hσ
    rw [hrev1, KVState.readRev_zero, KVState.at_rev, srvCount_count] at hcnt
    iunfold rangeRespMsgO at Hm
    icases Hm with ⟨Hrecv, -⟩
    iunfold rangeRespRecv at Hrecv
    icases Hrecv with ⟨%Hnn, %h, -, -, -, #Hcount⟩
    wp_auto
    iapply HΦ
    iframe Hlt
    ileft
    isplitl []
    · ipureintro; rfl
    iexists σ
    iframe HQ
    ipureintro
    exact ⟨hb, hcnt⟩
  · cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    wp_auto
    iapply HΦ
    iframe Hlt
    iright
    iunfold kvErr at Hke
    icases Hke with ⟨%Hce, #Hse, #Hcl⟩
    iframe Hse Hcl
    isplitl []
    · ipureintro; exact ⟨Herr, rfl⟩
    isplitl []
    · ipureintro; exact Hce
    iintro Hlive
    have hck : v3rpc.rangeCheck (rangeWireOf (opGetModel pfx [withPrefixM, withCountOnlyM])) = none := by
      rw [hw]
      have hne : (if pfx = [] then [W8 0] else pfx) ≠ [] := by
        split
        · simp
        · assumption
      generalize (if pfx = [] then [W8 0] else pfx) = start at hne ⊢
      unfold v3rpc.rangeCheck
      simp [txn.rangeOpOf, hne, v3rpc.sortOrderKnown, v3rpc.sortTargetKnown]
    rw [hrev1]
    iapply Heo $$ %hck Hlive

end proof

end kubernetes
end EtcdGrove
end Perennial
