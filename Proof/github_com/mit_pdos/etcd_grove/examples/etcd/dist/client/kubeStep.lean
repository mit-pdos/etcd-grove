/- Lean-first (no Rocq counterpart); #102 item 15, 2026-12-24. The proof of `kubeStep`: a read, a request numbered, made and recorded, and the checks of its answer. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.kubeStep
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KubeCalls
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.kubeValue
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.kubeRefused
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.kubeTally__record
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.kubeAt
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.pickInt
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__GetV
public import Spec.strconv.Itoa
public import Perennial.Spec.context.Background
public import Perennial.Proof.context.Results
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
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

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 8192 in
theorem kubeStep.wp_proof
    (wp_kubeValue : kubeValue.spec (GF := GF) (hG := hG))
    (wp_kubeRefused : kubeRefused.spec (GF := GF) (hG := hG))
    (wp_record : kubeTally.record.spec (GF := GF) (hG := hG))
    (wp_kubeAt : kubeAt.spec (GF := GF) (hG := hG))
    (wp_pickInt : pickInt.spec (GF := GF) (hG := hG))
    (wp_ModRev : mvccpb.KeyValue.GetModRevision.spec (GF := GF) (hG := hG))
    (wp_Itoa : EtcdGrove.strconv.Itoa.spec (GF := GF) (hG := hG))
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (h_get : kubernetes.kvGetFuture.law (GF := GF) (hG := hG))
    (wp_Get : kubernetes.Client.Get.specV (GF := GF) (hG := hG))
    (wp_Put : kubernetes.Client.OptimisticPut.specV (GF := GF) (hG := hG))
    (wp_Delete : kubernetes.Client.OptimisticDelete.specV (GF := GF) (hG := hG))
    (wp_Txn : EtcdGrove.kv.Txn.spec (GF := GF) (hG := hG))
    (wp_If : EtcdGrove.txn.If.spec (GF := GF) (hG := hG))
    (wp_Then : EtcdGrove.txn.Then.spec (GF := GF) (hG := hG))
    (wp_Else : EtcdGrove.txn.Else.spec (GF := GF) (hG := hG))
    (wp_Commit : EtcdGrove.txn.Commit.spec (GF := GF) (hG := hG)) :
    kubeStep.spec (GF := GF) (hG := hG) := by
  intro kc t c k Γ γ γh σ₀ ρ hAs hc hk
  wp_start as ⟨Hlt, #Hkc, #HK, #Hlk, #Hrd, Hsh, Hsl⟩
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pkc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.kubernetes $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pstr : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  ihave #Pmv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.mvccpb $$ []
  · iPkgInit
  ihave #HKi := HK
  iunfold kubeKV at HKi
  icases HKi with ⟨%γv, -, #Hinv, %h1⟩
  have h0 := h1.2
  imod kubeReadAu0 (Gg := hG.goose_globalGS) γ Γ.kv γh σ₀ $$ HK with #Hau
  ihave #Hkf := Hkc
  iunfold kubeCl at Hkf
  icases Hkf with ⟨%cl, #Hks, #Hh⟩
  ihave Hkf := Hks
  iStructNamed Hkf
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ [] as %ctx %cd %cancel ⟨#Hcancel, #Hctx, #Hce, -⟩
  (try wp_auto)
  wp_apply wp_pickInt as %x %Hx
  (try wp_auto)
  wp_apply wp_Itoa as %si %Hsi
  have hsl : si.length ≤ 66 := by rw [Hsi]; exact fmtInt_length_le _ _
  (try wp_auto)
  generalize hkey : go!"op/" ++ si = key
  have hkp : kubePfx <+: key := by rw [← hkey]; exact List.prefix_append _ _
  have hkl8 : key.length ≤ 128 := by
    rw [← hkey, List.length_append]
    have : (go!"op/" : GoString).length = 3 := rfl
    omega
  have hkl : key.length ≤ opKeyMax := Nat.le_trans hkl8 (by decide)
  rw [method_unfold (t := go.GoType.PointerType go_etcd_io.etcd.client.v3.kubernetes.Client.ty) (m := go!"Get")]
  wp_call
  (try wp_auto)
  rw [show (zero_val go_etcd_io.etcd.client.v3.kubernetes.GetOptions) =
    go_etcd_io.etcd.client.v3.kubernetes.GetOptions.mk (W64 0) from rfl]
  wp_apply (wp_Get (kubeVal kc cl) (kubeView Γ) ctx cd key ⟨W64 0⟩
      (fun _ _ => kubeSaw (Gg := hG.goose_globalGS) γ γh σ₀ [] [])
      (kubeView_kvField Γ) (kubeView_rangeLaw h_get Γ) (show 0 ≤ sint.Z (W64 0) by decide) hkl) $$ [$Hlt] as %g %gerr ⟨Hlt, Hout⟩
  · iframe #
    iintro %_ %_
    imodintro
    imodintro
    simp only [kubeView]
    iapply BigAndL.bigAndL_singleton.2
    iright; iexact Hau
  icases Hout with (⟨%He, %σg, #Hsaw, %Hσg, #Hkv⟩ | ⟨%He, -⟩)
  rotate_left
  · cases gerr with
    | nil => exact absurd rfl He
    | ok ei =>
      (try wp_auto)
      wp_apply Hcancel
      (try wp_auto)
      iapply HΦ
      iframe Hlt Hsh
      iexists k
      iframe Hsl
      ipureintro; omega
  subst He
  ihave #Hkv' : kubernetes.kvOut g.KV' (findKey key σg.kvs) $$ []
  · have hz : σg.at (σg.readRev (W64 0)) = σg.store := by
      rw [show σg.readRev (W64 0) = σg.rev by simp [KVState.readRev]]; rfl
    rw [show σg.kvs = (σg.at (σg.readRev (W64 0))).kvs by rw [hz]; rfl]
    iexact Hkv
  iclear Hkv
  ihave %Hfacts : ⌜kubeOpt (findKey key σg.kvs) ∧
      (∀ v, findKey key σg.kvs = some v → modOf key σg.kvs ≠ W64 0)⌝ $$ []
  · iunfold kubeSaw at Hsaw
    icases Hsaw with ⟨#Hs, -, #Hsn⟩
    iunfold mirSeen at Hs
    icases Hs with ⟨%hs, -⟩
    iunfold kubeSnap at Hsn
    icases Hsn with ⟨%es, %F, -, -, %hsn⟩
    ipureintro
    exact ⟨hsn.2.2.1.opt hsn.2.2.2 key hkp, fun v hv => kube_modOf_ne h0 hs.1 Hσg.2.2.1 key v hv⟩
  obtain ⟨ho, hne⟩ := Hfacts
  have hN := kubeN_le ho
  have hmod : ∀ v, findKey key σg.kvs = some v → v.modRev = modOf key σg.kvs := by
    intro v hv; simp [modOf, hv]
  (try wp_auto)
  wp_apply (wp_kubeValue g.KV' _ ho.cnt) $$ []
  · iframe #
  (try wp_auto)
  wp_apply (wp_kubeModRev wp_ModRev g.KV' (findKey key σg.kvs)) $$ []
  · iframe #
  rw [show ((findKey key σg.kvs).map EtcdKv.modRev).getD (W64 0) = modOf key σg.kvs from rfl]
  (try wp_auto)
  rw [show W64 (kubeN (findKey key σg.kvs) : Int) + W64 1 = W64 ((kubeN (findKey key σg.kvs) + 1 : Nat) : Int) by word]
  have hsZ : sint.Z (W64 (kubeN (findKey key σg.kvs) : Int)) = kubeN (findKey key σg.kvs) := by word
  wp_join iprop(∃ (i w : Nat) (s : Bool) (err : GoInterface) (fnd : Loc) (at' : w64), ⌜w ≤ 161⌝ ∗
      kubeSlot (Gg := hG.goose_globalGS) γ c (k + 1, some i) ∗ kubeIs (Gg := hG.goose_globalGS) γ i (kubeD (kubeN (findKey key σg.kvs)) w) ∗
      kubeKnow γ i (kubeD (kubeN (findKey key σg.kvs)) w) (kubeEnd s err) ∗ levelTok 0 ∗
      □ kubeAnswer γh σ₀ key (findKey key σg.kvs) w s err fnd at' ∗
      want_ptr ↦ W64 (w : Int) ∗ succeeded_ptr ↦ s ∗ found_ptr ↦ fnd ∗ at_ptr ↦ at' ∗ err_ptr ↦ err ∗
      ctx_ptr ↦ GoInterface.ok ctx ∗ kc_ptr ↦ kc ∗ key_ptr ↦ key ∗ rev_ptr ↦ modOf key σg.kvs)
    at next with [Hlt Hsl «at» ctx err found kc key rev succeeded want]
    as ⟨%i, %w, %s, %err, %fnd, %at', %hw, Hsl, #His, Hkn, Hlt, #Hans, want, succeeded, found, «at», err, ctx, kc,
      key, rev⟩
  · by_cases hpos : 0 < kubeN (findKey key σg.kvs)
    · simp only [hsZ, show sint.Z (W64 0) < (kubeN (findKey key σg.kvs) : Int) by simpa using hpos, _root_.decide_true]
      (try wp_auto)
      wp_apply wp_pickInt as %x4 -
      (try wp_auto)
      wp_if_destruct
      · have hD : kubeD (kubeN (findKey key σg.kvs)) 0 = -(kubeN (findKey key σg.kvs) : Int) := by simp [kubeD]
        have hrev : modOf key σg.kvs ≠ W64 0 := by
          cases hf : findKey key σg.kvs with
          | none => rw [hf] at hpos; exact absurd hpos (by decide)
          | some v => exact hne v hf
        imod (kubeInv_start γ γv c k hc hk (-(kubeN (findKey key σg.kvs) : Int)) (by omega)) $$ [Hsl] with ⟨%i, Hsl, Htok⟩
        · iframe Hsl; iframe #
        ihave #His := kubeTok_is (Gg := hG.goose_globalGS) γ i _ $$ Htok
        (try wp_auto)
        rw [method_unfold (t := go.GoType.PointerType go_etcd_io.etcd.client.v3.kubernetes.Client.ty) (m := go!"OptimisticDelete")]
        wp_call
        (try wp_auto)
        wp_apply (wp_kubeDel wp_Delete kc cl Γ (kubeView_txnLaws wp_Txn wp_If wp_Then wp_Else wp_Commit Γ) γ γh σ₀ σg h0
          ctx cd key i hkp hkl ho hrev) $$ [Hlt Htok] as %r %err ⟨Hlt, Hkn, #Hans⟩
        · iframe Hlt Htok; iframe #
        (try wp_auto)
        wp_join_done
        iexists i, (0), r.Succeeded', err, r.KV', r.Revision'
        rw [hD]
        iframe
        iframe #
        ipureintro; omega
      · have hD : kubeD (kubeN (findKey key σg.kvs)) (kubeN (findKey key σg.kvs) + 1) = 1 := by simp [kubeD]
        imod (kubeInv_start γ γv c k hc hk 1 (by omega)) $$ [Hsl] with ⟨%i, Hsl, Htok⟩
        · iframe Hsl; iframe #
        ihave #His := kubeTok_is (Gg := hG.goose_globalGS) γ i 1 $$ Htok
        wp_apply wp_Itoa as %str %Hstr
        subst Hstr
        (try wp_auto)
        wp_apply wp_string_to_bytes as %vsl ⟨Hvsl, -⟩
        imod (ownSlice_persist _ _ _) $$ Hvsl with #Hvsl
        (try wp_auto)
        rw [method_unfold (t := go.GoType.PointerType go_etcd_io.etcd.client.v3.kubernetes.Client.ty) (m := go!"OptimisticPut")]
        wp_call
        (try wp_auto)
        rw [show go_etcd_io.etcd.client.v3.kubernetes.PutOptions.mk true 0 =
          go_etcd_io.etcd.client.v3.kubernetes.PutOptions.mk true (W64 0) from rfl]
        wp_apply (wp_kubePut wp_Put kc cl Γ (kubeView_txnLaws wp_Txn wp_If wp_Then wp_Else wp_Commit Γ) γ γh σ₀ σg h0
          ctx cd key vsl i hkp hkl8 ho) $$ [Hlt Htok] as %r %err ⟨Hlt, Hkn, #Hans⟩
        · iframe Hlt Htok; iframe #
          unfold kubeStr; iexact Hvsl
        (try wp_auto)
        wp_join_done
        iexists i, (kubeN (findKey key σg.kvs) + 1), r.Succeeded', err, r.KV', r.Revision'
        rw [hD]
        iframe
        iframe #
        ipureintro; omega
    · simp only [hsZ, show ¬ sint.Z (W64 0) < (kubeN (findKey key σg.kvs) : Int) by simpa using hpos, _root_.decide_false]
      (try wp_auto)
      have hD : kubeD (kubeN (findKey key σg.kvs)) (kubeN (findKey key σg.kvs) + 1) = 1 := by simp [kubeD]
      imod (kubeInv_start γ γv c k hc hk 1 (by omega)) $$ [Hsl] with ⟨%i, Hsl, Htok⟩
      · iframe Hsl; iframe #
      ihave #His := kubeTok_is (Gg := hG.goose_globalGS) γ i 1 $$ Htok
      wp_apply wp_Itoa as %str %Hstr
      subst Hstr
      (try wp_auto)
      wp_apply wp_string_to_bytes as %vsl ⟨Hvsl, -⟩
      imod (ownSlice_persist _ _ _) $$ Hvsl with #Hvsl
      (try wp_auto)
      rw [method_unfold (t := go.GoType.PointerType go_etcd_io.etcd.client.v3.kubernetes.Client.ty) (m := go!"OptimisticPut")]
      wp_call
      (try wp_auto)
      rw [show go_etcd_io.etcd.client.v3.kubernetes.PutOptions.mk true 0 =
        go_etcd_io.etcd.client.v3.kubernetes.PutOptions.mk true (W64 0) from rfl]
      wp_apply (wp_kubePut wp_Put kc cl Γ (kubeView_txnLaws wp_Txn wp_If wp_Then wp_Else wp_Commit Γ) γ γh σ₀ σg h0
        ctx cd key vsl i hkp hkl8 ho) $$ [Hlt Htok] as %r %err ⟨Hlt, Hkn, #Hans⟩
      · iframe Hlt Htok; iframe #
        unfold kubeStr; iexact Hvsl
      (try wp_auto)
      wp_join_done
      iexists i, (kubeN (findKey key σg.kvs) + 1), r.Succeeded', err, r.KV', r.Revision'
      rw [hD]
      iframe
      iframe #
      ipureintro; omega
  wp_apply (wp_record t γ γv ρ c (k + 1) i (kubeN (findKey key σg.kvs)) w s err hc hN hw) $$ [Hsh Hsl Hkn]
      as ⟨Hsh, Hsl⟩
  · iframe Hsh Hsl; iframe #
    iexact Hkn
  (try wp_auto)
  cases err with
  | ok ei => ?_
  | nil => ?_
  · (try wp_auto)
    wp_apply Hcancel
    (try wp_auto)
    iapply HΦ
    iframe Hlt Hsh
    iexists k + 1
    iframe Hsl
    ipureintro; omega
  iunfold kubeAnswer at Hans
  ihave Hans' := Hans $$ %rfl
  cases s with
  | false => ?_
  | true => ?_
  · isimp only [Bool.false_eq_true, ↓reduceIte] at Hans'
    icases Hans' with ⟨%o', #Hf, %Hnew⟩
    (try wp_auto)
    wp_apply (wp_kubeRefused fnd o' (modOf key σg.kvs) Hnew) $$ []
    · iframe #
    (try wp_auto)
    wp_apply Hcancel
    (try wp_auto)
    iapply HΦ
    iframe Hlt Hsh
    iexists k + 1
    iframe Hsl
    ipureintro; omega
  · isimp only [↓reduceIte] at Hans'
    icases Hans' with ⟨#Hw1, %o', #Hw2, %Ho'⟩
    obtain ⟨hc2, hn2, hv2⟩ := Ho'
    (try wp_auto)
    wp_apply (wp_kubeAt ctx cd kc key (at' - W64 1) _ (findKey key σg.kvs) Γ γ γh σ₀ hkl ho.cnt hmod) $$ [Hlt] as Hlt
    · iframe Hlt; iframe #
    (try wp_auto)
    rw [← hn2]
    wp_apply (wp_kubeAt ctx cd kc key at' at' o' Γ γ γh σ₀ hkl hc2 hv2) $$ [Hlt] as Hlt
    · iframe Hlt; iframe #
    (try wp_auto)
    wp_apply Hcancel
    (try wp_auto)
    iapply HΦ
    iframe Hlt Hsh
    iexists k + 1
    iframe Hsl
    ipureintro; omega

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
