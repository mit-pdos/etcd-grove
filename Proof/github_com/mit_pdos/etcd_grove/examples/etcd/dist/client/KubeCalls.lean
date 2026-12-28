/- Lean-first (no Rocq counterpart); #102 item 15, 2026-12-24.

# The kube workload's two optimistic calls

`wp_kubePut`, `wp_kubeDel`: `OptimisticPut` of the count read plus one, `OptimisticDelete` of a counter that is there,
each at the counter `key` as the state `σg` read has it, with its request's token. Both answers are of one form:
- what the client knows of its request, for the tally (`kubeKnow`);
- what its next checks find (`kubeAnswer`): refused, the counter found is newer than the one read; applied, the
  counter was at the revision before the answer's as it was read, and at the answer's as the request left it.
`wp_kubeModRev`: `GetModRevision` of a counter read, `0` if absent.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KubeTallyDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KubeView
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__OptimisticPutV
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__OptimisticDeleteV
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__GetModRevision
public import Proof.strconv.FormatIntDefs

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

section pure
variable [GooseExts]

/-- The counter an increment leaves. -/
theorem kube_put_after (σ : KVState) (k : GoString) (n : Nat) (hn : n < 2 ^ 63) (hn0 : 0 < n) :
    ∃ v, findKey k (σ.commit [.put k (kubeStr n) (W64 0)]).kvs = some v ∧ kubeCnt (some v) ∧ kubeN (some v) = n ∧
      v.modRev = W64 ((σ.rev + 1 : Nat) : Int) := by
  rw [KVState.commit_kvs σ _ (by simp)]
  simp only [mvcc.applyChanges, List.foldl_cons, List.foldl_nil, mvcc.applyChange]
  rw [mvcc.findKey_putKv_self_eq (show σ.kvs.Pairwise etcdKvLess from KVStore.kvs_sorted _)]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · intro v hv
    refine ⟨n, hn0, hn, ?_⟩
    cases hv
    split <;> rfl
  · apply kubeN_some hn
    split <;> rfl
  · split <;> rfl

/-- The counter a delete leaves: none. -/
theorem kube_del_after (σ : KVState) (k : GoString) : findKey k (σ.commit [.del k]).kvs = none := by
  rw [KVState.commit_kvs σ _ (by simp)]
  simp only [mvcc.applyChanges, List.foldl_cons, List.foldl_nil, mvcc.applyChange]
  rw [mvcc.findKey_filter_ne]; simp

end pure

section calls
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem single_findKey (k : GoString) (σ : KVState) :
    kubernetes.single (σ.kvs.filter fun v => decide (v.key = k)) = findKey k σ.kvs := by
  have h := k8s.filter_key_eq_findKey k σ.kvs (KVStore.kvs_sorted _)
  rw [h]
  cases findKey k σ.kvs <;> rfl

/-- What the checks after a request on the counter `k`, read as `o` and left as `n` (`0`: absent), rely on. -/
def kubeAnswer (γh : GName) (σ₀ : KVState) (k : GoString) (o : Option EtcdKv) (n : Nat) (s : Bool)
    (err : GoInterface) (found : Loc) (at' : w64) : IProp GF :=
  iprop(⌜err = GoInterface.nil⌝ →
    if s then
      kubeWas (Gg := hG.goose_globalGS) γh σ₀ k (at' - W64 1) o ∗
      ∃ o', kubeWas (Gg := hG.goose_globalGS) γh σ₀ k at' o' ∗
        ⌜kubeCnt o' ∧ kubeN o' = n ∧ ∀ v, o' = some v → v.modRev = at'⌝
    else ∃ o', kubernetes.kvOut found o' ∗
      ⌜match o' with
        | none => (o.map EtcdKv.modRev).getD (W64 0) ≠ W64 0
        | some v => sint.Z ((o.map EtcdKv.modRev).getD (W64 0)) < sint.Z v.modRev⌝)

/-- **What the answer of either call means.** `σ'` is the state after the request. -/
theorem kubeAnswer_of (γ : KubeNames) (γh : GName) (σ₀ σg σ σ' : KVState) (k : GoString) (i n : Nat) (d : Int)
    (h0 : σ₀.kvs = []) (s : Bool) (found : Loc) (at' : w64)
    (hs : s = decide (modOf k σ.kvs = modOf k σg.kvs)) (hat : at' = W64 (σ'.rev : Int))
    (hσ : findKey k σ.kvs = findKey k σg.kvs → σ'.rev = σ.rev + 1 ∧ kubeCnt (findKey k σ'.kvs) ∧
      kubeN (findKey k σ'.kvs) = n ∧ ∀ v, findKey k σ'.kvs = some v → v.modRev = W64 ((σ.rev + 1 : Nat) : Int)) :
    kubeWrote (Gg := hG.goose_globalGS) γ γh σ₀ σg k i d σ σ' ∗ mirSeen (Gg := hG.goose_globalGS) γh σ₀ σg ∗
        □ (⌜s = false⌝ → kubernetes.kvOut found (findKey k σ.kvs)) ⊢
      kubeKnow (GF := GF) γ i d (kubeEnd s GoInterface.nil) ∗
        □ kubeAnswer γh σ₀ k (findKey k σg.kvs) n s GoInterface.nil found at' := by
  iintro ⟨H, #Hg, #Hf⟩
  iunfold kubeWrote at H
  icases H with ⟨#H1, #H2, %h, Hr⟩
  obtain ⟨hp, hroom⟩ := h
  ihave %hext : ⌜KVExt σ₀ σg ∧ KVExt σ₀ σ⌝ $$ []
  · iunfold mirSeen at H1
    iunfold mirSeen at Hg
    icases H1 with ⟨%h1, -⟩
    icases Hg with ⟨%h2, -⟩
    ipureintro; exact ⟨h2.1, h1.1⟩
  have hfit : kvRevFits σ.rev := by unfold kvRoom at hroom; unfold kvRevFits; omega
  by_cases hm : modOf k σ.kvs = modOf k σg.kvs
  · have hs1 : s = true := by rw [hs, decide_eq_true hm]
    subst hs1
    have hsame := kube_same h0 hext.1 hext.2 hp hroom k hm
    obtain ⟨hr1, hc1, hn1, hv1⟩ := hσ hsame
    rw [ite_eq_left hm]
    simp only [kubeEnd, kubeKnow, ↓reduceIte]
    iframe Hr
    imodintro
    iunfold kubeAnswer
    iintro -
    simp only [↓reduceIte]
    isplitr
    · iunfold kubeWas
      iexists σ
      iframe H1
      ipureintro
      exact ⟨by rw [hat, hr1]; word, by unfold kvRoom at hroom; omega, hsame⟩
    iexists findKey k σ'.kvs
    isplitr
    · iunfold kubeWas
      iexists σ'
      iframe H2
      ipureintro
      exact ⟨hat, by rw [hr1]; unfold kvRoom at hroom; omega, rfl⟩
    ipureintro
    exact ⟨hc1, hn1, fun v hv => by rw [hv1 v hv, hat, hr1]⟩
  · have hs1 : s = false := by rw [hs, decide_eq_false hm]
    subst hs1
    have hnew := kube_newer h0 hext.1 hext.2 hp hfit k hm
    rw [ite_eq_right hm]
    simp only [kubeEnd, kubeKnow, Bool.false_eq_true, ↓reduceIte]
    iframe Hr
    imodintro
    iunfold kubeAnswer
    iintro -
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists findKey k σ.kvs
    isplitr
    · iapply Hf; itrivial
    ipureintro
    exact hnew

/-- The dist client's `kubernetes.Client` value. -/
abbrev kubeVal (kc cl : Loc) : go_etcd_io.etcd.client.v3.kubernetes.Client :=
  go_etcd_io.etcd.client.v3.kubernetes.Client.mk cl
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kubernetes.Client.ty) #kc)

set_option maxHeartbeats 1600000 in
/-- **The increment.** -/
theorem wp_kubePut (wp_Put : kubernetes.Client.OptimisticPut.specV (GF := GF) (hG := hG)) (kc cl : Loc)
    (Γ : DistView) (hW : (kubeView (GF := GF) Γ).txnLaws) (γ : KubeNames) (γh : GName) (σ₀ σg : KVState)
    (h0 : σ₀.kvs = []) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (key : GoString) (vsl : GoSlice)
    (i : Nat) (hk : kubePfx <+: key) (hkl : key.length ≤ 128) (ho : kubeOpt (findKey key σg.kvs)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.kubernetes ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
        (kubeView Γ).handle cl ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ kubeKV (Gg := hG.goose_globalGS) γ Γ.kv γh σ₀ ∗
        kubeSaw (Gg := hG.goose_globalGS) γ γh σ₀ [] [] σg ∗ vsl ↦*□ kubeStr (kubeN (findKey key σg.kvs) + 1) ∗
        kubeTok (Gg := hG.goose_globalGS) γ i 1 }}
      (App (App (App (App (App (Val (kubeVal kc cl @!! go_etcd_io.etcd.client.v3.kubernetes.Client.ty @!!
        go!"OptimisticPut")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #vsl)) (Val #(modOf key σg.kvs)))
        (Val #(go_etcd_io.etcd.client.v3.kubernetes.PutOptions.mk true (W64 0))))
    {{ (r : go_etcd_io.etcd.client.v3.kubernetes.PutResponse) (err : GoInterface), RET (PairV #r #err); levelTok 0 ∗
        kubeKnow γ i 1 (kubeEnd r.Succeeded' err) ∗
        □ kubeAnswer γh σ₀ key (findKey key σg.kvs) (kubeN (findKey key σg.kvs) + 1) r.Succeeded' err r.KV'
          r.Revision' }} := by
  iintro %Φ ⟨#P1, #P2, Hlt, #Hh, #Hctx, #Hce, #HK, #Hsaw, #Hv, Ht⟩ HΦ
  have hN := kubeN_le ho
  ihave Hau := kubePutAu (Gg := hG.goose_globalGS) γ Γ.kv γh σ₀ σg [] [] key hk hkl ho i $$ [Ht]
  · iframe Ht; iframe #
  wp_apply (wp_Put (kubeVal kc cl) (kubeView Γ) none ci cd key vsl (kubeStr (kubeN (findKey key σg.kvs) + 1)) (modOf key σg.kvs) ⟨true, W64 0⟩ _
    (kubeView_kvField Γ) hW rfl (KVOp.inWO_none _) (Nat.le_trans hkl (by decide))
    (Nat.le_trans (fmtInt_length_le _ _) (by decide))) $$ [Hlt Hau]
    as %r %err ⟨Hlt, Hout⟩
  · iframe Hlt; iframe #
    simp only [kubeView]
    iapply BigAndL.bigAndL_singleton.2
    iunfold kvOpAu1
    iunfold kvAu1
    iexact Hau
  iapply HΦ
  iframe Hlt
  icases Hout with (⟨%He, %σ, HQ, %Hσ, Hkv⟩ | ⟨%He, -⟩)
  · subst He
    obtain ⟨hsu, hrv, -, -⟩ := Hσ
    have hsu := hsu.trans (optPut_ok key (kubeStr (kubeN (findKey key σg.kvs) + 1)) (modOf key σg.kvs) σ (W64 0))
    iunfold kubeSaw at Hsaw
    icases Hsaw with ⟨#Hg, -, -⟩
    iapply (kubeAnswer_of γ γh σ₀ σg σ _ key i _ 1 h0 r.Succeeded' r.KV' r.Revision' hsu hrv ?_)
    · intro hs
      have hm : modOf key σ.kvs = modOf key σg.kvs := by unfold modOf; rw [hs]
      rw [kvOpStep_optPut, ite_eq_left hm]
      obtain ⟨v, h1, h2, h3, h4⟩ := kube_put_after σ key (kubeN (findKey key σg.kvs) + 1) (by omega) (by omega)
      refine ⟨KVState.commit_rev σ _ (by simp), by rw [h1]; exact h2, by rw [h1]; exact h3, ?_⟩
      intro w hw; rw [h1] at hw; cases hw; exact h4
    iframe HQ Hg
    cases hsv : r.Succeeded' with
    | true => iintro !> %h; cases h
    | false =>
      simp only [Bool.not_false, Bool.and_true, ↓reduceIte, single_findKey]
      icases Hkv with #Hkv
      iintro !> -
      iexact Hkv
  · cases err with
    | nil => exact absurd rfl He
    | ok ei =>
      simp only [kubeEnd, kubeKnow]
      isplitr
      · itrivial
      imodintro
      iunfold kubeAnswer
      iintro %h; cases h

set_option maxHeartbeats 1600000 in
/-- **The delete.** -/
theorem wp_kubeDel (wp_Delete : kubernetes.Client.OptimisticDelete.specV (GF := GF) (hG := hG)) (kc cl : Loc)
    (Γ : DistView) (hW : (kubeView (GF := GF) Γ).txnLaws) (γ : KubeNames) (γh : GName) (σ₀ σg : KVState)
    (h0 : σ₀.kvs = []) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (key : GoString)
    (i : Nat) (hk : kubePfx <+: key) (hkl : key.length ≤ opKeyMax) (ho : kubeOpt (findKey key σg.kvs))
    (hrev : modOf key σg.kvs ≠ W64 0) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.kubernetes ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
        (kubeView Γ).handle cl ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ kubeKV (Gg := hG.goose_globalGS) γ Γ.kv γh σ₀ ∗
        kubeSaw (Gg := hG.goose_globalGS) γ γh σ₀ [] [] σg ∗
        kubeTok (Gg := hG.goose_globalGS) γ i (-(kubeN (findKey key σg.kvs) : Int)) }}
      (App (App (App (App (Val (kubeVal kc cl @!! go_etcd_io.etcd.client.v3.kubernetes.Client.ty @!!
        go!"OptimisticDelete")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #(modOf key σg.kvs)))
        (Val #(go_etcd_io.etcd.client.v3.kubernetes.DeleteOptions.mk true)))
    {{ (r : go_etcd_io.etcd.client.v3.kubernetes.DeleteResponse) (err : GoInterface), RET (PairV #r #err);
        levelTok 0 ∗ kubeKnow γ i (-(kubeN (findKey key σg.kvs) : Int)) (kubeEnd r.Succeeded' err) ∗
        □ kubeAnswer γh σ₀ key (findKey key σg.kvs) 0 r.Succeeded' err r.KV' r.Revision' }} := by
  iintro %Φ ⟨#P1, #P2, Hlt, #Hh, #Hctx, #Hce, #HK, #Hsaw, Ht⟩ HΦ
  ihave Hau := kubeDelAu (Gg := hG.goose_globalGS) γ Γ.kv γh σ₀ σg [] [] key hk ho hrev i $$ [Ht]
  · iframe Ht; iframe #
  wp_apply (wp_Delete (kubeVal kc cl) (kubeView Γ) ci cd key (modOf key σg.kvs) ⟨true⟩ _
    (kubeView_kvField Γ) hW hkl) $$ [Hlt Hau] as %r %err ⟨Hlt, Hout⟩
  · iframe Hlt; iframe #
    simp only [kubeView]
    iapply BigAndL.bigAndL_singleton.2
    iunfold kvOpAu1
    iunfold kvAu1
    iexact Hau
  iapply HΦ
  iframe Hlt
  icases Hout with (⟨%He, %σ, HQ, %Hσ, Hkv⟩ | ⟨%He, -⟩)
  · subst He
    obtain ⟨hsu, hrv, -⟩ := Hσ
    have hsu := hsu.trans (optDel_ok key (modOf key σg.kvs) σ (W64 0))
    iunfold kubeSaw at Hsaw
    icases Hsaw with ⟨#Hg, -, -⟩
    iapply (kubeAnswer_of γ γh σ₀ σg σ _ key i _ _ h0 r.Succeeded' r.KV' r.Revision' hsu hrv ?_)
    · intro hs
      have hm : modOf key σ.kvs = modOf key σg.kvs := by unfold modOf; rw [hs]
      rw [kvOpStep_optDel key _ hrev, ite_eq_left hm, kube_del_after]
      refine ⟨KVState.commit_rev σ _ (by simp), ?_, rfl, ?_⟩
      · intro v h; exact absurd h (by simp)
      · intro v h; exact absurd h (by simp)
    iframe HQ Hg
    cases hsv : r.Succeeded' with
    | true => iintro !> %h; cases h
    | false =>
      simp only [Bool.not_false, Bool.and_true, ↓reduceIte, single_findKey]
      icases Hkv with #Hkv
      iintro !> -
      iexact Hkv
  · cases err with
    | nil => exact absurd rfl He
    | ok ei =>
      simp only [kubeEnd, kubeKnow]
      isplitr
      · itrivial
      imodintro
      iunfold kubeAnswer
      iintro %h; cases h

/-- **`kv.GetModRevision()`** of a counter read. -/
theorem wp_kubeModRev (wp_Get : mvccpb.KeyValue.GetModRevision.spec (GF := GF) (hG := hG)) (l : Loc)
    (o : Option EtcdKv) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.mvccpb ∗ kubernetes.kvOut l o }}
      (App (Val (l @!! go.GoType.PointerType go_etcd_io.etcd.api.v3.mvccpb.KeyValue.ty @!! go!"GetModRevision")) (Val #()))
    {{ RET #((o.map EtcdKv.modRev).getD (W64 0)); True }} := by
  cases o with
  | none =>
    wp_start_folded as #H
    iunfold kubernetes.kvOut at H
    icases H with %Hl
    subst Hl
    rw [method_unfold (t := go.GoType.PointerType go_etcd_io.etcd.api.v3.mvccpb.KeyValue.ty) (m := go!"GetModRevision")]
    wp_call
    (try wp_auto)
    isimp only [Option.map_none, Option.getD_none] at HΦ
    iapply HΦ; itrivial
  | some v =>
    wp_start_folded as #H
    iunfold kubernetes.kvOut at H
    icases H with ⟨%Hl, #Hkv⟩
    iunfold txn.kvIs at Hkv
    icases Hkv with ⟨%ks, %vs, -, -, -, #Hm, -⟩
    wp_apply (wp_Get l v.modRev) $$ []
    · iframe #; ipureintro; exact Hl
    isimp only [Option.map_some, Option.getD_some] at HΦ
    iapply HΦ; itrivial

end calls

end etcd_dist_client
end EtcdGrove
end Perennial
