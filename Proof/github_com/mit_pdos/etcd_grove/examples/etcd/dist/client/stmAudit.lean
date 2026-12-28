/- Lean-first (no Rocq counterpart); #102 item 13, 2026-12-24.

The proof of `stmAudit`: `cnt.puts`, read under the mutex, is a lower bound of the puts etcd has taken (`stmCountInv`);
so the state the `Get` reads (`stmReadAu`) is the accounts with at least that many puts (`StmSeen`). Its reply is the
accounts' key-values (`srvRangeOk_stm`), and the loop adds up a prefix of them.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.stmAudit
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.stmBalance
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CompactCallsDist
public import Spec.go_etcd_io.etcd.client.v3.WithPrefix
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.ListPage
public import Perennial.Spec.context.Background
public import Perennial.Proof.context.Link
public import Perennial.Proof.context.Results
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Proof.go_etcd_io.etcd.client.v3.ServerKVGetDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist concurrency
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

/-- **The audit's `Get`'s answer**: the prefix's key-values. -/
theorem srvRangeOk_stm (s : KVStore) (kvs : List EtcdKv) (more : Bool)
    (h : txn.srvRangeOk (rangeWireOf (opGetModel stmPfx [withPrefixM])) s.kvs kvs more) :
    kvs = s.kvs.filter fun v => decide (stmPfx <+: v.key) := by
  have hw : rangeWireOf (opGetModel stmPfx [withPrefixM]) = k8s.pageOp stmPfx stmPfx (W64 0) (W64 0) := rfl
  rw [hw] at h
  have := (k8s.srvRangeOk_page stmPfx stmPfx (W64 0) (W64 0) s kvs more (List.prefix_refl _) (by decide) h).1
  rw [this]
  have h0 : k8s.limN (W64 0) = 0 := rfl
  unfold k8s.pageKvsL
  simp only [h0, ↓reduceIte]
  apply List.filter_congr
  intro v _
  by_cases hp : stmPfx <+: v.key
  · simp [k8s.kInScope, hp, k8s.prefix_not_lt _ _ hp]
  · simp [k8s.kInScope, hp]

/-- The balances' sum over the first `n` of `s`. -/
def stmSum (s : List EtcdKv) : Int := (s.map fun v => (stmBal v.value).getD 0).sum

theorem stmSum_succ {s : List EtcdKv} {n : Nat} {v : EtcdKv} (h : s[n]? = some v) :
    stmSum (s.take (n + 1)) = stmSum (s.take n) + (stmBal v.value).getD 0 := by
  unfold stmSum
  rw [List.take_add_one, h]
  simp

theorem stmPuts_succ {s : List EtcdKv} {n : Nat} {v : EtcdKv} (h : s[n]? = some v) :
    stmPuts (s.take (n + 1)) = stmPuts (s.take n) + uint.nat v.version := by
  unfold stmPuts
  rw [List.take_add_one, h]
  simp

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem stmAudit.wp_proof
    (wp_stmBalance : stmBalance.spec (GF := GF) (hG := hG))
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_WithPrefix : WithPrefix.spec (GF := GF) (hG := hG))
    (wp_KV_Get : kv.Get.spec (GF := GF) (hG := hG))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    stmAudit.spec (GF := GF) (hG := hG) := by
  intro cl api cnt Γ γ γm γt γh σ₀ hrb hAs
  wp_start as ⟨Hlt, #Hkc, #Hpfx, #Hinv, #Hcnt⟩
  ihave #HcliKV := kvCallsAt_kv cl api Γ $$ Hkc
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold isStmCount at Hcnt
  icases Hcnt with ⟨%γl, #Hmu⟩
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  -- the puts counted so far
  wp_apply wp_Lock γl _ (stmCountInv γm γt cnt) $$ [] as ⟨Hown, HC⟩
  · iframe #
  iunfold stmCountInv at HC
  icases HC with ⟨%ks, %r, %au, Hp, Hrn, Hau, Hks, #Hlb⟩
  (try wp_auto)
  wp_apply wp_Unlock γl _ (stmCountInv γm γt cnt) $$ [Hown Hp Hrn Hau Hks]
  · iframe Hmu Hown
    inext
    iapply stmCountInv_close γm γt cnt ks _ _ _ rfl
    iframe Hp Hrn Hau Hks Hlb
  (try wp_auto)
  wp_apply wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %gctx %gcd %gcancel ⟨#Hgcancel, #Hgctx, #Hgce, -⟩
  (try wp_auto)
  wp_apply wp_WithPrefix as %f1 #Hf1
  (try wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨Hosl, -⟩
  ipersist Hosl
  (try wp_auto)
  generalize hosl : slice.mk osl _ _ = optsSl
  ihave #Hopts : optsAt optsSl [withPrefixM] $$ []
  · iunfold optsAt
    iexists _
    iframe Hosl
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %f %g %Hf %Hg
    rcases i with _ | i
    · cases Hf; cases Hg; iexact Hf1
    · simp at Hf
  ihave #Hopts' := optsAt_res optsSl [withPrefixM] iprop(True) $$ Hopts
  imod (stmReadAu (Gg := hG.goose_globalGS) Γ.kv γ γm γt γh σ₀ ks.length hrb) $$ [] with #Hau
  · iframe #
  wp_apply (wp_cliGetR_at wp_KV_Get cl api Γ gctx gcd stmPfx optsSl [withPrefixM] iprop(True)
      (fun σ => iprop(⌜StmSeen ks.length σ⌝))
      ⟨by simp [opGetPanics, opFold, withPrefixM, OpFull.newOp, OpModel.zero], rfl⟩ rfl
      (opSizeOk_opGetModel (K := 3) (E := 3) (V := 0)
        (optsKeep_cons (withPrefixM_keep (by decide) (by decide)) (optsKeep_nil _ _ _))
        (by decide) (by decide)))
    $$ [Hlt] as %resp %err ⟨Hlt, -, Hget⟩
  · iframe Hlt
    iframe #
    try isplitl []
    try itrivial
    rw [show (opGetModel stmPfx [withPrefixM]).base.sortSet = false from rfl]
    iapply sortNamesIf_false
  (try wp_auto)
  icases Hget with (⟨%Herr, %mg, %σ, #Hmg, %HQ, %Hs⟩ | %Hfail)
  rotate_left
  · -- an error: no check
    obtain ⟨Herr, -⟩ := Hfail
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    (try wp_auto)
    wp_apply Hgcancel
    (try wp_auto)
    iapply HΦ; iframe
  subst Herr
  (try wp_auto)
  -- the reply is the accounts
  obtain ⟨Hok, Hle, Hlt56⟩ := HQ
  have hkvs : mg.kvs = pfxView stmPfx σ := by
    have hsel := Hs.1
    rw [show σ.readRev OpModel.zero.rev = σ.rev from rfl, KVState.at_rev] at hsel
    exact srvRangeOk_stm _ _ _ hsel
  rw [← hkvs] at Hok Hle Hlt56
  have hl4 := stmOk_length Hok
  have htot : stmSum mg.kvs + 100 * (4 - (mg.kvs.length : Int)) = 400 := Hok.2.2.2
  iunfold rangeRespMsg at Hmg
  icases Hmg with ⟨%Hnn, %h, %sl, %ps, #Hh, #Hhf, #Hkvf, #Hsl, #Hkvs, -, -⟩
  iunfold txn.kvsIs at Hkvs
  icases Hkvs with ⟨%Hlen, #Hall⟩
  ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
  (try wp_auto)
  ihave IH : (∃ (j : w64) (k0 : Loc) (tv pv : w64), "i" ∷ i_ptr ↦ j ∗ "kv" ∷ kv_ptr ↦ k0 ∗
      "total" ∷ total_ptr ↦ tv ∗ "puts" ∷ puts_ptr ↦ pv ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len ∧
        tv = W64 (100 * (4 - (mg.kvs.length : Int)) + stmSum (mg.kvs.take (sint.nat j))) ∧
        pv = W64 (stmPuts (mg.kvs.take (sint.nat j)) : Int)⌝ : IProp GF) $$ [i kv total puts]
  · iexists W64 0, _, _, _
    simp only [named]
    iframe
    ipureintro
    refine ⟨by decide, by word, ?_, rfl⟩
    have h0 : stmSum (mg.kvs.take (sint.nat (W64 0))) = 0 := rfl
    rw [h0]; word
  wp_for IH
  obtain ⟨Hj0, Hj1, htv, hpv⟩ := Hj
  wp_if_destruct
  · (try wp_auto)
    have Hjl : sint.nat j < ps.length := by have := Hsll.1; word
    obtain ⟨p, hp⟩ : ∃ p, ps[sint.nat j]? = some p := ⟨_, List.getElem?_eq_getElem Hjl⟩
    obtain ⟨kv0, hkv0⟩ : ∃ kv0, mg.kvs[sint.nat j]? = some kv0 :=
      ⟨_, List.getElem?_eq_getElem (by rw [← Hlen]; exact Hjl)⟩
    have Hbnd : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len := ⟨Hj0, by word⟩
    simp only [Hbnd, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z j) ps DFrac.discard p Hj0 $$ [Hsl] as -
    · iframe #; ipureintro; exact hp
    ihave #Hkvi := Hall $$ %(sint.nat j) %p %kv0 %hp %hkv0
    ihave #Hkvv := kvValAt_of_kvIs p kv0 $$ Hkvi
    icases kvValAt_elim $$ Hkvv with ⟨%keySl, %valSl, -, -, -, -, #HVer, #HvF, #HvS, -⟩
    (try wp_auto)
    wp_apply wp_bytes_to_string valSl kv0.value DFrac.discard $$ [HvS] as -
    · iframe #
    (try wp_auto)
    wp_apply wp_stmBalance kv0.value as %nw %en %Hb
    (try wp_auto)
    have hsome := Hok.2.2.1 kv0 (List.mem_of_getElem? hkv0)
    rcases Hb with ⟨rfl, b, hb, rfl⟩ | ⟨-, hnone⟩
    rotate_left
    · rw [hnone] at hsome; cases hsome
    (try wp_auto)
    wp_for_post
    iframe
    iexists j + W64 1, p, _, _
    simp only [named]
    iframe
    ipureintro
    have hj1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
    refine ⟨by word, by word, ?_, ?_⟩
    · rw [hj1, stmSum_succ hkv0, hb, htv, Option.getD_some]; word
    · rw [hj1, stmPuts_succ hkv0, hpv]; word
  (try wp_auto)
  have hall : mg.kvs.take (sint.nat j) = mg.kvs := by
    apply List.take_of_length_le
    have := Hsll.1; rw [← Hlen]; word
  rw [hall] at htv hpv
  have htv4 : tv = W64 400 := by rw [htv]; congr 1; omega
  subst htv4
  simp only [_root_.decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  (try wp_auto)
  have hge : ¬ sint.Z pv < sint.Z (W64 (ks.length : Int)) := by rw [hpv]; word
  simp only [hge, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
  (try wp_auto)
  -- the audit is counted
  wp_apply wp_Lock γl _ (stmCountInv γm γt cnt) $$ [] as ⟨Hown, HC⟩
  · iframe #
  iunfold stmCountInv at HC
  icases HC with ⟨%ks2, %r2, %au2, Hp, Hrn, Hau, Hks, #Hlb2⟩
  (try wp_auto)
  wp_apply wp_Unlock γl _ (stmCountInv γm γt cnt) $$ [Hown Hp Hrn Hau Hks]
  · iframe Hmu Hown
    inext
    iapply stmCountInv_close γm γt cnt ks2 _ _ _ rfl
    iframe Hp Hrn Hau Hks Hlb2
  (try wp_auto)
  wp_apply Hgcancel
  (try wp_auto)
  iapply HΦ; iframe Hlt

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
