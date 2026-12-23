/- Lean-first (no Rocq counterpart); #102 item 8, 2026-12-22.

The proof of `mirrorCheck`: the `Get` of the prefix at `rev` (`wp_cliGetR_at`, its read update `mirReadAu` from the
history of the state the copy was made in: the state read has reached `rev`, and agrees with that one there,
`mirAt_in`). Its reply is the prefix's key-values at `rev` (`srvRangeOk_mirror`), which the copy has, no more
(`mirOk_size`) and each as it is (`mirOk_lookup`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.mirrorCheck
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.mirrorOf
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CompactCallsDist
public import Spec.go_etcd_io.etcd.client.v3.WithRev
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

/-- The check's options. -/
abbrev mirGetOpts (r : w64) : List (OpFull → OpFull) := [withPrefixM, withRevM r]

/-- **The check's `Get`'s answer**: the prefix's key-values. -/
theorem srvRangeOk_mirror (r : w64) (s : KVStore) (kvs : List EtcdKv) (more : Bool)
    (h : txn.srvRangeOk (rangeWireOf (opGetModel mirrorPfx (mirGetOpts r))) s.kvs kvs more) :
    kvs = s.kvs.filter fun v => decide (mirrorPfx <+: v.key) := by
  have hw : rangeWireOf (opGetModel mirrorPfx (mirGetOpts r)) = k8s.pageOp mirrorPfx mirrorPfx r (W64 0) := rfl
  rw [hw] at h
  have := (k8s.srvRangeOk_page mirrorPfx mirrorPfx r (W64 0) s kvs more (List.prefix_refl _) (by decide) h).1
  rw [this]
  have h0 : k8s.limN (W64 0) = 0 := rfl
  unfold k8s.pageKvsL
  simp only [h0, ↓reduceIte]
  apply List.filter_congr
  intro v _
  by_cases hp : mirrorPfx <+: v.key
  · simp [k8s.kInScope, hp, k8s.prefix_not_lt _ _ hp]
  · simp [k8s.kInScope, hp]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem mirrorCheck.wp_proof
    (wp_mirrorOf : mirrorOf.spec (GF := GF) (hG := hG))
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_WithPrefix : WithPrefix.spec (GF := GF) (hG := hG))
    (wp_WithRev : WithRev.spec (GF := GF) (hG := hG))
    (wp_KV_Get : kv.Get.spec (GF := GF) (hG := hG)) :
    mirrorCheck.spec (GF := GF) (hG := hG) := by
  intro cl api m Γ γh σ₀ M r hAs
  wp_start as ⟨Hlt, #Hkc, #Hmi, Hm, #Hat, %Hr⟩
  ihave #HcliKV := kvCallsAt_kv cl api Γ $$ Hkc
  have hrZ : sint.Z (W64 (r : Int)) = r := by word
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %gctx %gcd %gcancel ⟨#Hgcancel, #Hgctx, #Hgce, -⟩
  (try wp_auto)
  wp_apply wp_WithPrefix as %f1 #Hf1
  (try wp_auto)
  wp_apply wp_WithRev (W64 (r : Int)) as %f2 #Hf2
  (try wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨Hosl, -⟩
  ipersist Hosl
  (try wp_auto)
  generalize hosl : slice.mk osl _ _ = optsSl
  ihave #Hopts : optsAt optsSl (mirGetOpts (W64 (r : Int))) $$ []
  · iunfold optsAt
    iexists _
    iframe Hosl
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %f %g %Hf %Hg
    rcases i with _ | _ | i
    · cases Hf; cases Hg; iexact Hf1
    · cases Hf; cases Hg; iexact Hf2
    · simp at Hf
  ihave #Hopts' := optsAt_res optsSl (mirGetOpts (W64 (r : Int))) iprop(True) $$ Hopts
  -- the read, from the history of the state the copy was made in
  ihave #Hat' := Hat
  iunfold mirAt at Hat'
  icases Hat' with ⟨%σa, #Hsa, %Hsa'⟩
  iunfold mirSeen at Hsa
  icases Hsa with ⟨%Hea, #Hla⟩
  ihave #Hau := mirReadAu (Gg := hG.goose_globalGS) Γ.kv γh σ₀ σa.changes
    (fun σ => iprop(⌜σa.changes <+: σ.changes⌝ ∗ mirSeen (Gg := hG.goose_globalGS) γh σ₀ σ)) $$ [Hmi Hla]
  · iframe #
    iintro !> %σ %h1 #h2 !>
    iframe h2
    ipureintro; exact h1
  wp_apply (wp_cliGetR_at wp_KV_Get cl api Γ gctx gcd mirrorPfx optsSl (mirGetOpts (W64 (r : Int))) iprop(True)
      (fun σ => iprop(⌜σa.changes <+: σ.changes⌝ ∗ mirSeen (Gg := hG.goose_globalGS) γh σ₀ σ))
      ⟨by simp [opGetPanics, opFold, withPrefixM, withRevM, OpFull.newOp, OpModel.zero], rfl⟩ rfl
      (opSizeOk_opGetModel (K := 3) (E := 3) (V := 0)
        (optsKeep_cons (withPrefixM_keep (by decide) (by decide)) (optsKeep_cons (withRevM_keep _) (optsKeep_nil _ _ _)))
        (by decide) (by decide)))
    $$ [Hlt] as %resp %err ⟨Hlt, -, Hget⟩
  · iframe Hlt
    iframe #
    try isplitl []
    try itrivial
    rw [show (opGetModel mirrorPfx (mirGetOpts (W64 (r : Int)))).base.sortSet = false from rfl]
    iapply sortNamesIf_false
  (try wp_auto)
  wp_apply Hgcancel
  icases Hget with (⟨%Herr, %mg, %σ, #Hmg, #HQ, %Hs⟩ | %Hfail)
  rotate_left
  · -- an error: no check
    obtain ⟨Herr, -⟩ := Hfail
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    wp_auto
    iapply HΦ; iframe
  subst Herr
  (try wp_auto)
  -- the reply is the prefix's at `r`, as the copy
  icases HQ with ⟨%Hpre, #Hs⟩
  iunfold mirSeen at Hs
  icases Hs with ⟨%He, #Hl⟩
  have hrσ : r ≤ σ.rev := by
    have h1 := Hea.1.rev_eq
    have h2 := He.1.rev_eq
    have h3 := Hpre.length_le
    have h4 := Hsa'.1
    omega
  ihave %Hok := mirAt_in (Gg := hG.goose_globalGS) γh σ₀ M r σ hrσ $$ Hat [Hl]
  · iunfold mirSeen; iframe Hl; ipureintro; exact He
  have hkvs : mg.kvs = (σ.at r).kvs.filter fun v => decide (mirrorPfx <+: v.key) := by
    have hsel := Hs.1
    have hrr : σ.readRev (W64 (r : Int)) = r := by
      have hpos : ¬ sint.Z (W64 (r : Int)) ≤ 0 := by rw [hrZ]; omega
      unfold KVState.readRev; rw [if_neg hpos]
      rw [show sint.nat (W64 (r : Int)) = (sint.Z (W64 (r : Int))).toNat from rfl, hrZ]; omega
    rw [hrr] at hsel
    exact srvRangeOk_mirror _ _ _ _ hsel
  have hsz : GMap.size M = mg.kvs.length := by rw [hkvs]; exact mirOk_size (KVStore.kvs_sorted _) Hok
  have hlk : ∀ kv ∈ mg.kvs, M !! kv.key = some (mkvOf kv) := fun kv hkv =>
    mirOk_lookup (KVStore.kvs_sorted _) Hok (by rw [← hkvs]; exact hkv)
  iunfold rangeRespMsg at Hmg
  icases Hmg with ⟨%Hnn, %h, %sl, %ps, #Hh, #Hhf, #Hkvf, #Hsl, #Hkvs, -, -⟩
  iunfold txn.kvsIs at Hkvs
  icases Hkvs with ⟨%Hlen, #Hall⟩
  ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
  wp_auto
  wp_apply (wp_map_len_lt (key_type := go.string) (elem_type := client.mirrorKV.ty)) $$ [$Hm] as ⟨Hm, %Hmlt⟩
  have hne : decide (sl.len = W64 (GMap.size M : Int)) = true := by
    rw [decide_eq_true_eq, hsz, ← Hlen]; have := Hsll.1; word
  (try wp_auto)
  try simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  (try wp_auto)
  ihave IH : (∃ (j : w64) (k0 : Loc), "i" ∷ i_ptr ↦ j ∗ "kv" ∷ kv_ptr ↦ k0 ∗ "Hm" ∷ m ↦$ M ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j⌝ : IProp GF) $$ [i kv Hm]
  · iexists W64 0, _
    simp only [named]
    iframe
    ipureintro; decide
  wp_for IH
  wp_if_destruct
  · (try wp_auto)
    -- a key-value of the reply: the copy has it
    have Hjl : sint.nat j < ps.length := by have := Hsll.1; word
    obtain ⟨p, hp⟩ : ∃ p, ps[sint.nat j]? = some p := ⟨_, List.getElem?_eq_getElem Hjl⟩
    obtain ⟨kv0, hkv0⟩ : ∃ kv0, mg.kvs[sint.nat j]? = some kv0 :=
      ⟨_, List.getElem?_eq_getElem (by rw [← Hlen]; exact Hjl)⟩
    have Hbnd : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len := ⟨Hj, by word⟩
    simp only [Hbnd, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z j) ps DFrac.discard p Hj $$ [Hsl] as -
    · iframe #; ipureintro; exact hp
    ihave #Hkvi := Hall $$ %(sint.nat j) %p %kv0 %hp %hkv0
    ihave #Hkvv := kvValAt_of_kvIs p kv0 $$ Hkvi
    iunfold txn.kvIs at Hkvi
    icases Hkvi with ⟨%kSl, %vSl, #HkF, #HkS, -⟩
    (try wp_auto)
    wp_apply wp_bytes_to_string kSl kv0.key DFrac.discard $$ [HkS] as -
    · iframe #
    (try wp_auto)
    wp_apply (wp_map_lookup2 go.string client.mirrorKV.ty m M kv0.key (DFrac.own 1)) $$ [$Hm] as Hm
    rw [hlk kv0 (List.mem_of_getElem? hkv0)]
    simp only [Option.getD_some, Option.isSome_some, _root_.decide_true]
    (try wp_auto)
    wp_apply wp_mirrorOf p kv0 $$ [Hkvv]
    · iframe #
    wp_for_post
    iframe
    iexists j + W64 1, p
    simp only [named]
    iframe
    ipureintro; word
  · (try wp_auto)
    iapply HΦ; iframe

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
