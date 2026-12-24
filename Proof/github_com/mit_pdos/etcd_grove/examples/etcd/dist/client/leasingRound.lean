/- The proof of `leasingRound` (`Spec/.../client/leasingRound.lean`). Lean-first (no Rocq counterpart). -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.leasingCheck
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.leasingRound
public import Spec.go_etcd_io.etcd.client.v3.OpPut
public import Spec.go_etcd_io.etcd.client.v3.OpDelete
public import Spec.go_etcd_io.etcd.client.v3.leasing.leasingKV__Get
public import Spec.go_etcd_io.etcd.client.v3.leasing.leasingKV__Put
public import Spec.go_etcd_io.etcd.client.v3.leasing.leasingKV__Txn
public import Spec.go_etcd_io.etcd.client.v3.leasing.txnLeasing__Then
public import Spec.go_etcd_io.etcd.client.v3.leasing.txnLeasing__Commit
public import Perennial.Spec.context.Background
public import Spec.context.WithTimeoutBackground
public import Spec.strconv.Itoa
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Proof.strconv.FormatIntDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.authwork.WorkCalls
public import Perennial.Proof.sync.WaitGroupJoin
public import Perennial.Spec.sync.WaitGroup__Add
public import Perennial.Spec.sync.WaitGroup__Done
public import Perennial.Spec.sync.WaitGroup__Wait
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo
public import Proof.go_etcd_io.raft.v3.FrameH

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client leasing go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

set_option maxHeartbeats 6400000 in
theorem leasingRound.wp_proof
    (wp_check : leasingCheck.spec (GF := GF) (hG := hG))
    (hOpPut : EtcdGrove.OpPut.spec (GF := GF) (hG := hG))
    (hOpDel : EtcdGrove.OpDelete.spec (GF := GF) (hG := hG))
    (hGet : ∀ [EtcdModel GF], leasingKV.Get.spec (GF := GF) (hG := hG))
    (hPut : ∀ [EtcdModel GF], leasingKV.Put.spec (GF := GF) (hG := hG))
    (hTxn : ∀ [EtcdModel GF], leasingKV.Txn.spec (GF := GF) (hG := hG))
    (hThen : ∀ [EtcdModel GF], txnLeasing.Then.spec (GF := GF) (hG := hG))
    (hCommit : ∀ [EtcdModel GF], txnLeasing.Commit.spec (GF := GF) (hG := hG))
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_Itoa : EtcdGrove.strconv.Itoa.spec (GF := GF) (hG := hG))
    (wp_Add : sync.WaitGroup.Add.spec (GF := GF) (hG := hG))
    (wp_Done : sync.WaitGroup.Done.spec (GF := GF) (hG := hG))
    (wp_Wait : sync.WaitGroup.Wait.spec (GF := GF) (hG := hG)) :
    leasingRound.spec (GF := GF) (hG := hG) := by
  intro γ ℓ cl o1 o2 γ1 γ2 key cnt n F2 q
  letI : EtcdModel GF := etcdModelOfKV γ
  intro hAs hpfx hW hks hk hkl hin1 hin2 hF2
  wp_start as ⟨Htok, #Hrd, #Hinv, #Hcnt, #Ho1, #Hc1, Hopen, #Ho2, #Hc2, Hh, Hown, Ht2⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Plea : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing $$ []
  · iPkgInit
  ihave #Hnil := optsAt_nil (GF := GF)
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %ctx %cd %cancel ⟨#Hcancel, -, -, #Hctx, #HctxC⟩
  (try wp_auto)
  imod sync.init_WaitGroup (sync.join.wgjN.@"wg") wg_ptr $$ wg with ⟨%γwg, Hwg⟩
  imod sync.join.init wg_ptr γwg $$ Hwg with Hwg
  ipersist ctx
  ipersist cli
  ipersist owner
  ipersist other
  ipersist key
  ipersist cnt
  ihave IL : (∃ (i sn : w64) (n' : Nat) (m : w32) (P : IProp GF),
      "i" ∷ i_ptr ↦ i ∗ "seen" ∷ seen_ptr ↦ sn ∗ "Htok" ∷ threadTok ∗ "Hopen" ∷ leasingOpen γ1 q ∗
      "Hh" ∷ leaseHolder ℓ key n' ∗ "Hown" ∷ lwOwns γ1 key n' ∗
      "Hwg" ∷ sync.join.ownAdder wg_ptr m P ∗
      "Ht2" ∷ (⌜sint.Z i ≤ 6⌝ -∗ leasingToks γ2 (lwOnly key) F2) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ 12 ∧ (sint.Z i ≤ 6 → m = W32 0) ∧ sint.Z m ≤ 1⌝ : IProp GF)
      $$ [i seen Htok Hopen Hh Hown Hwg Ht2]
  · iexists W64 0, zero_val w64, n, W32 0, iprop(True)
    simp only [named]
    iframe i seen Htok Hopen Hh Hown Hwg
    isplitl [Ht2]
    · iintro -; iexact Ht2
    ipureintro; decide
  wp_for IL
  wp_if_destruct
  rotate_left
  · -- the steps are done: `wg.Wait()`
    have hx : ¬ (sint.Z i < sint.Z (W64 12)) := by first | assumption | omega
    (try simp only [hx, _root_.decide_false, _root_.decide_true, ↓reduceIte])
    (try wp_auto)
    wp_apply (sync.join.WaitGroup.wp_Wait_of wp_Wait _ m wg_ptr) $$ [$Hwg] as -
    (try wp_auto)
    wp_apply Hcancel
    (try wp_auto)
    iapply HΦ
    iframe Htok Hopen
  -- half way, the other client's puts
  ihave #Hlo : etcdReached (W64 (n' : Int)) $$ [Hown]
  · iunfold lwOwns at Hown
    icases Hown with ⟨%F, -, -, #Hr, -⟩
    iexact Hr
  wp_if_join (fun v => iprop(⌜v = executeVal⌝ ∗ i_ptr ↦ i ∗ ∃ (m' : w32) (P' : IProp GF),
      sync.join.ownAdder wg_ptr m' P' ∗ (⌜sint.Z i < 6⌝ -∗ leasingToks γ2 (lwOnly key) F2) ∗
      (⌜(sint.Z i < 6 → m' = W32 0) ∧ sint.Z m' ≤ 1⌝ : IProp GF))) with [i Hwg Ht2]
  · have hm0 : m = W32 0 := Hi.2.2.1 (by decide)
    subst hm0
    ihave Ht2 := Ht2 $$ []
    · ipureintro; decide
    (try wp_auto)
    wp_apply (sync.join.WaitGroup.wp_Add_of wp_Add iprop(True) wg_ptr P (W32 0)) $$ [Hwg] as ⟨Hwg, Hdone⟩
    · iframe Hwg; ipureintro; decide
    (try wp_auto)
    wp_apply wp_fork_tok_body $$ [Hdone Ht2]
    · iintro Htok
      (try wp_auto)
      ihave IJ : (∃ (j : w64) (F : GoString → Option LeaseVal),
          "j" ∷ j_ptr ↦ j ∗ "Htok" ∷ threadTok ∗ "Ht2" ∷ leasingToks γ2 (lwOnly key) F ∗
          "%HF" ∷ ⌜F key = none⌝ : IProp GF) $$ [j Htok Ht2]
      · iexists W64 0, F2
        simp only [named]
        iframe j Htok Ht2
        ipureintro; exact hF2
      wp_for IJ
      wp_if_destruct
      rotate_left
      · have hx : ¬ (sint.Z j < sint.Z (W64 3)) := by first | assumption | omega
        (try simp only [hx, _root_.decide_false, _root_.decide_true, ↓reduceIte])
        (try wp_auto)
        wp_apply (sync.join.WaitGroup.wp_Done_of wp_Done iprop(True) wg_ptr) $$ [Hdone]
        · iframe Hdone
        (try wp_auto)
        iframe Htok
        try itrivial
      (try wp_auto)
      wp_apply wp_Itoa as %sj %Hsj
      have hsl : sj.length ≤ 66 := by rw [Hsj]; exact fmtInt_length_le _ _
      (try wp_auto)
      ihave #Hsend := lwOther_sends γ ℓ γ2 o2 key (go!"other" ++ sj) F hpfx hk hks hin2 HF $$ Hc2
      wp_apply (hPut o2 γ2 lwPfx ctx cd key (go!"other" ++ sj) slice.nil [] (.put key (go!"other" ++ sj) (W64 0))
          (W64 (n' : Int)) (lwOnly key) F) $$ [Htok Ht2] as %pr %perr ⟨Htok, %F', Ht2, Hres⟩
      · iframe Htok Ht2
        iframe #
        isplitr
        · rw [show (opPutModel key (go!"other" ++ sj) []).key = key by simp [op_simps]]
          iexact Hsend
        ipureintro
        exact ⟨fun _ => by simp [lwOnly, op_simps], by simp [op_simps, OpFull.putPanics], by simp [op_simps], by simp [op_simps],
          lwShape (Or.inl ⟨_, rfl, rfl⟩) (by unfold opKeyMax; omega) (by simp [op_simps, opValMax]; omega)⟩
      ihave %HF' : ⌜F' key = none⌝ $$ [Hres]
      · icases Hres with (⟨%h1, %h2, %h⟩ | ⟨-, Hres⟩)
        · ipureintro
          rcases h key hin2 (by simp [lwOnly]) with h | h
          · rw [h]; exact HF
          · exact h
        · iunfold putCommitted at Hres
          icases Hres with ⟨%r, %st, %hdr, %hm, -, -, -, -, -, -, %hw, -⟩
          ipureintro
          have h := (hw key hin2 (by simp [lwOnly])).1
          rw [HF] at h
          rcases h with h | ⟨w, hw, -⟩
          · exact h
          · cases hw
      (try wp_auto)
      wp_for_post
      iframe
      try (iexists _, F'; iframe; ipureintro; exact HF')
    (try wp_auto)
    iframe i
    isplitr
    · ipureintro; rfl
    iexists _, _
    iframe Hwg
    isplitl
    · iintro %h; exact absurd h (by decide)
    ipureintro; exact ⟨fun h => absurd h (by decide), by decide⟩
  · have hi6 : i ≠ W64 6 := by assumption
    isplitr
    · itrivial
    iframe i
    iexists m, P
    iframe Hwg
    isplitl
    · iintro %h; iapply Ht2; ipureintro; omega
    ipureintro; exact ⟨fun h => Hi.2.2.1 (by omega), Hi.2.2.2⟩
  iintro %v0 ⟨%hv0, i, %m', %P', Hwg, Ht2, %Hm⟩
  subst hv0
  (try wp_auto)
  -- the owner's write
  wp_if_join (fun v => iprop((⌜v = executeVal⌝ ∗ i_ptr ↦ i ∗ threadTok ∗
        ∃ n1 : Nat, leaseHolder ℓ key n1 ∗ lwOwns γ1 key n1) ∨
      (⌜v = breakVal⌝ ∗ threadTok : IProp GF))) with [i Htok Hh Hown]
  · wp_apply wp_Itoa as %si %Hsi
    have hsl : si.length ≤ 66 := by rw [Hsi]; exact fmtInt_length_le _ _
    (try wp_auto)
    wp_apply hOpPut key (go!"owner" ++ si) slice.nil [] $$ [$Pcli $Hnil] as %op1 #Hop1
    · ipureintro; exact by simp [op_simps, OpFull.putPanics]
    (try wp_auto)
    wp_if_join (fun v => iprop(⌜v = executeVal⌝ ∗ i_ptr ↦ i ∗ ∃ (op : go_etcd_io.etcd.client.v3.Op) (o : OpFull) (top : TxnOp),
        op_ptr ↦ op ∗ opFullAt op o ∗ (⌜lwWrite key o top ∧ o.val.length ≤ 2 ^ 20⌝ : IProp GF))) with [op i]
    · wp_apply hOpDel key slice.nil [] $$ [$Pcli $Hnil] as %op2 #Hop2
      · ipureintro
        simp [opDeletePanics, opGetPanics, OpFull.deletePanics, op_simps]
      (try wp_auto)
      isplitr
      · ipureintro; rfl
      iframe i
      iexists op2, _, _
      iframe op
      iframe Hop2
      ipureintro; exact ⟨Or.inr ⟨rfl, rfl⟩, by simp [op_simps]⟩
    · isplitr
      · itrivial
      iframe i
      iexists op1, _, _
      iframe op
      iframe Hop1
      ipureintro; exact ⟨Or.inl ⟨_, rfl, rfl⟩, by simp [op_simps]; omega⟩
    iintro %v1 ⟨%hv1, i, %op, %o, %top, op, #Hop, %Hw, %Hvl⟩
    subst hv1
    (try wp_auto)
    wp_apply wp_slice_literal (l := [op])
    isplitr
    · ipureintro; rfl
    iintro %slT ⟨HslT, -⟩
    ipersist HslT
    (try wp_auto)
    wp_apply (hTxn o1 γ1 lwPfx ctx cd) $$ [] as %txn Htxn
    · iframe #
    (try wp_auto)
    ihave #Hops := etcd_auth.opsAt_one (GF := GF) _ op o $$ [$HslT $Hop]
    wp_apply (hThen txn o1 γ1 lwPfx ctx cd LTxnBuild.empty _ [o] [top]) $$ [Htxn] as Htxn
    · iframe Htxn Hops
      ipureintro
      exact ⟨by simp [(lwWrite_op Hw).1], rfl, rfl⟩
    (try wp_auto)
    iunfold lwOwns at Hown
    icases Hown with ⟨%F, Ht, #Hex, #Hr0, %hn, %hF⟩
    ihave Hright := lwRight γ ℓ γ1 o1 key n' (lwOnly key) F o top Hw hpfx hk $$ [$Hc1 $Hh]
    wp_apply (hCommit txn o1 γ1 lwPfx ctx cd (lwBuild o) (W64 (n' : Int)) (lwOnly key) F
        (leaseHolders ℓ [(key, n')])
        (fun r s => leaseHeld ℓ [(key, n')] (txnWrote (runOps r s [top]).2) r)) $$ [Htxn Htok Hright Ht]
      as %resp %err ⟨Htok, %F', Ht, Hout⟩
    · iframe Htok Hright Ht
      isplitl [Htxn]
      · have hb : lwBuild o = LTxnBuild.mk [] ([] ++ [o]) [] false true false := rfl
        rw [hb]
        iexact Htxn
      iframe Hr0
      ipureintro
      refine ⟨⟨by simp [lwBuild], lwBuild_sizeOk Hw hkl Hvl, ?_⟩, ?_⟩
      · intro o' ho' _
        simp only [lwBuild, List.append_nil, List.mem_singleton] at ho'
        subst ho'; exact (lwWrite_op Hw).2.2.1
      · intro k' _ o' ho' ht
        simp only [lwBuild, List.append_nil, List.mem_singleton] at ho'
        subst ho'
        have hw' := lwWrite_op Hw
        rcases ht with ht | ht | ht
        · simp [lwOnly, ← ht.2, hw'.2.1]
        · simp [lwOnly, ← ht.2.2, hw'.2.1]
        · exact absurd hw'.2.2.1 ht.2.1
    iapply fupd_wp
    imod lwOwns_commit γ ℓ γ1 key n' F F' o top resp err Hw hpfx hin1 hn hF $$ [Ht Hout] with Hres
    · rw [show (fun r s => leaseHeld (GF := GF) ℓ [(key, n')] (txnWrote (runOps r s [top]).2) r) =
          (fun r s => leaseHeld ℓ [(key, n')] (txnWrote [(applyTxnOp r s top).2]) r) from rfl]
      iframe Ht Hout
      iframe #
    imodintro
    (try wp_auto)
    icases Hres with (%he | ⟨%he, %n1, Hh, Hown⟩)
    · cases err with
      | nil => exact absurd rfl he
      | ok e =>
        (try wp_auto)
        iright
        iframe Htok
        try (ipureintro; rfl)
    · subst he
      (try wp_auto)
      ileft
      isplitr
      · ipureintro; rfl
      iframe i Htok
      iexists n1
      iframe
  · ileft
    isplitr
    · itrivial
    iframe i Htok
    iexists n'
    iframe
  iintro %v1 (⟨%hv1, i, Htok, %n1, Hh, Hown⟩ | ⟨%hv1, Htok⟩)
  rotate_left
  · -- the write failed: `break`
    subst hv1
    (try wp_auto)
    wp_for_post
    wp_apply (sync.join.WaitGroup.wp_Wait_of wp_Wait _ m' wg_ptr) $$ [$Hwg] as -
    (try wp_auto)
    wp_apply Hcancel
    (try wp_auto)
    iapply HΦ
    iframe Htok Hopen
  subst hv1
  (try wp_auto)
  iunfold lwOwns at Hown
  icases Hown with ⟨%F, Ht, #Hex, #Hr0, %hn, %hF⟩
  wp_apply (hGet o1 γ1 lwPfx ctx cd key slice.nil [] (W64 (n1 : Int)) q (lwOnly key) F) $$ [Htok Hopen Ht]
    as %ret %err ⟨Hopen, Htok, %v', Ht, Hout⟩
  · iframe Htok Hopen Ht
    iframe #
    ipureintro
    exact ⟨⟨concurrency.keyOp_not_panics, by simp [op_simps], opGet_served key,
      by simp [OpShape, op_simps, opKeyMax]; omega⟩, fun _ => by simp [lwOnly, op_simps]⟩
  iapply fupd_wp
  imod lwOwns_get γ ℓ γ1 key n1 F v' ret err hpfx hW hk hin1 hn hF $$ [Hh Ht Hout] with ⟨%n2, Hh, Hown, Hres⟩
  · iframe Hh Ht Hout
    iframe #
  imodintro
  (try wp_auto)
  have hnext : 0 ≤ sint.Z (i + W64 1) ∧ sint.Z (i + W64 1) ≤ 12 ∧ (sint.Z (i + W64 1) ≤ 6 → m' = W32 0) ∧
      sint.Z m' ≤ 1 := by
    have hlt : sint.Z i < sint.Z (W64 12) := by assumption
    have := Hi.1
    refine ⟨by word, by word, fun h => Hm.1 (by word), Hm.2⟩
  have hnext' : sint.Z (i + W64 1) ≤ 6 → sint.Z i < 6 := by
    have hlt : sint.Z i < sint.Z (W64 12) := by assumption
    have := Hi.1
    intro h; word
  icases Hres with (%he | ⟨%R, %c, ⟨%he, %hR⟩, Hrep, #Hla, #HR⟩)
  · cases err with
    | nil => exact absurd rfl he
    | ok e =>
      (try wp_auto)
      wp_for_post
      iframe HΦ defer
      iexists _, _, n2, m', P'
      iframe
      isplitl
      · iintro %h; iapply Ht2; ipureintro; exact hnext' h
      ipureintro; exact hnext
  · subst he
    (try wp_auto)
    icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, Hrest⟩
    wp_apply (wp_check γ ℓ ctx cd cl key ret sn cnt R c n2 hpfx (by omega) hR) $$ [Hlt Hh Hrep] as %r ⟨Hlt, Hh⟩
    · iframe Hlt Hh Hrep
      iframe #
    ihave Htok := (threadTok_level0 (GF := GF)).2 $$ [$Hlt $Hrest]
    (try wp_auto)
    wp_for_post
    iframe HΦ defer
    iexists _, _, n2, m', P'
    iframe
    isplitl
    · iintro %h; iapply Ht2; ipureintro; exact hnext' h
    ipureintro; exact hnext

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
