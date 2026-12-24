/- Lean-first (no Rocq counterpart); #102 item 15, 2026-12-24. The proof of `kubeTally.record`: under the mutex, the counts are borrowed from the round. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.kubeTally__record
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open mvcc (findKey)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

set_option maxHeartbeats 1600000 in
theorem kubeTally.record.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    kubeTally.record.spec (GF := GF) (hG := hG) := by
  intro t γ γv ρ c k i o w s err hc ho hw
  wp_start as ⟨#Hlk, #Hrd, #Hinv, Hsh, Hsl, #His, Hkn⟩
  ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold isKubeLock at Hlk
  icases Hlk with ⟨%γm, #Hmx⟩
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply (wp_Lock γm _ (token ρ.lk)) $$ [] as ⟨Hown, Htk⟩
  · iframe #
  imod isKubeRound_take t γ ρ $$ [Htk Hsh] with ⟨⟨%tl, Hf⟩, Hfl, Hsh⟩
  · iframe Htk Hsh; iframe #
  iunfold kubeFull at Hf
  icases Hf with ⟨Hct, Hr⟩
  imod (kubeInv_finish γ γv c k i hc (kubeD o w) tl (kubeEnd s err) (kubeEnd_ne s err)) $$ [Hsl Hr Hkn]
    with ⟨Hsl, Hr⟩
  · iframe Hsl Hr Hkn; iframe #
  iunfold kubeCounts at Hct
  icases Hct with ⟨%rf, Hup, Hmu, Hdn, Hmd, Hrf⟩
  (try wp_auto)
  have h0' : (sint.Z (W64 0) < sint.Z (W64 (w : Int))) ↔ 0 < w := by constructor <;> intro h <;> word
  ihave HD : (∀ tl' : KTally, ⌜recorded (kubeEnd s err) (kubeD o w) i tl = tl'⌝ -∗ kubeCounts t tl' -∗
      |={⊤}=> token ρ.lk ∗ kubeSh ρ kubeQ : IProp GF) $$ [Hr Hfl Hsh]
  · iintro %tl' %h Hct
    rw [h]
    iapply isKubeRound_put t γ ρ tl'
    iframe Hfl Hsh; iframe #
    iunfold kubeFull
    iframe
  have hz1 : (-(o : Int)).toNat = 0 := by omega
  have hz2 : (- -(o : Int)).toNat = o := by omega
  cases err with
  | nil => ?_
  | ok ei => ?_
  · cases s with
    | false => ?_
    | true => ?_
    · (try wp_auto)
      imod HD $$ %_ %rfl [Hup Hmu Hdn Hmd Hrf] with ⟨Htk, Hsh⟩
      · iunfold kubeCounts
        simp only [recorded, kubeEnd, Bool.false_eq_true, ↓reduceIte]
        iexists _
        iframe
      wp_apply (wp_Unlock γm _ (token ρ.lk)) $$ [Hown Htk]
      · iframe Hown; iframe #; inext; iexact Htk
      (try wp_auto)
      iapply HΦ
      iframe Hsh Hsl
    · (try wp_auto)
      by_cases h0 : 0 < w
      · have hd : kubeD o w = 1 := by simp [kubeD, h0]
        simp only [h0', h0, _root_.decide_true, _root_.decide_false, Bool.true_eq_false, ↓reduceIte]
        (try wp_auto)
        imod HD $$ %_ %rfl [Hup Hmu Hdn Hmd Hrf] with ⟨Htk, Hsh⟩
        · iunfold kubeCounts
          simp only [recorded, kubeEnd, hd, ↓reduceIte, Bool.false_eq_true, Int.toNat_one, show (-(1 : Int)).toNat = 0 from rfl, Nat.add_zero]
          rw [← w64_add]
          iexists _
          iframe
        wp_apply (wp_Unlock γm _ (token ρ.lk)) $$ [Hown Htk]
        · iframe Hown; iframe #; inext; iexact Htk
        (try wp_auto)
        iapply HΦ
        iframe Hsh Hsl
      · have hd : kubeD o w = -(o : Int) := by simp [kubeD, h0]
        simp only [h0', h0, _root_.decide_true, _root_.decide_false, Bool.true_eq_false, ↓reduceIte]
        (try wp_auto)
        imod HD $$ %_ %rfl [Hup Hmu Hdn Hmd Hrf] with ⟨Htk, Hsh⟩
        · iunfold kubeCounts
          simp only [recorded, kubeEnd, hd, ↓reduceIte, Bool.false_eq_true, hz1, hz2, Nat.add_zero]
          rw [← w64_add]
          iexists _
          iframe
        wp_apply (wp_Unlock γm _ (token ρ.lk)) $$ [Hown Htk]
        · iframe Hown; iframe #; inext; iexact Htk
        (try wp_auto)
        iapply HΦ
        iframe Hsh Hsl
  · (try wp_auto)
    by_cases h0 : 0 < w
    · have hd : kubeD o w = 1 := by simp [kubeD, h0]
      simp only [h0', h0, _root_.decide_true, _root_.decide_false, Bool.true_eq_false, ↓reduceIte]
      (try wp_auto)
      imod HD $$ %_ %rfl [Hup Hmu Hdn Hmd Hrf] with ⟨Htk, Hsh⟩
      · iunfold kubeCounts
        simp only [recorded, kubeEnd, hd, ↓reduceIte, Bool.false_eq_true, Int.toNat_one, show (-(1 : Int)).toNat = 0 from rfl, Nat.add_zero]
        rw [← w64_add]
        iexists _
        iframe
      wp_apply (wp_Unlock γm _ (token ρ.lk)) $$ [Hown Htk]
      · iframe Hown; iframe #; inext; iexact Htk
      (try wp_auto)
      iapply HΦ
      iframe Hsh Hsl
    · have hd : kubeD o w = -(o : Int) := by simp [kubeD, h0]
      simp only [h0', h0, _root_.decide_true, _root_.decide_false, Bool.true_eq_false, ↓reduceIte]
      (try wp_auto)
      imod HD $$ %_ %rfl [Hup Hmu Hdn Hmd Hrf] with ⟨Htk, Hsh⟩
      · iunfold kubeCounts
        simp only [recorded, kubeEnd, hd, ↓reduceIte, Bool.false_eq_true, hz1, hz2, Nat.add_zero]
        rw [← w64_add]
        iexists _
        iframe
      wp_apply (wp_Unlock γm _ (token ρ.lk)) $$ [Hown Htk]
      · iframe Hown; iframe #; inext; iexact Htk
      (try wp_auto)
      iapply HΦ
      iframe Hsh Hsl

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
