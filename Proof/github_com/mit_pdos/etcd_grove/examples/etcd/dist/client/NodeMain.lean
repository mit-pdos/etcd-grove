/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/NodeMain.lean`. Lean-first.
- `NodeMain.wp_proofKv` (N7-kv, M1): the kv arm (kinds kv and cache), at `Node.specWith NP`.
- `NodeMain.wp_proof` (F8): by the workload's kind, the triples of `NodeMain` itself that cover it: kv and cache
  are `NodeMain.specKv` at `kvNodePreLT kvAll (fun _ => True)` and `kvNodePreLT cacheG (cacheT γc)` (the level
  token, the thread bound and `kvNodePreT`; #84: the cache workload's writers are `kvremote.Node`, at the store of
  puts extended by the cache's change list, B1), each with its extension's law (`hKv`'s premise: trivial, and
  `cacheT_law`); watch is
  `NodeMainWatch.spec` (its share `nodeWatchPre` from `writerNodePre`, `nodeWatchPre_of`); auth is
  `NodeMainAuth.spec` (its share `nodeAuthPre` from `authNodePre`, `nodeAuthPre_of`; F7 S13); every other kind has no client machine (`NodeCount` is `0`: it returns).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NodeMain
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NodeMainWatch
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NodeMainAuth
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Rotate
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NodeWith
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.NodeCount
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Node

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : client.Assumptions]

theorem NodeMain.wp_proofKv (NP : w64 → GoString → List GoString → IProp GF)
    (hNC : NodeCount.spec (GF := GF) (hG := hG))
    (hRot : Rotate.spec (GF := GF) (hG := hG))
    (hNode : Node.specWith (GF := GF) (hG := hG) NP) :
    NodeMain.specKv (GF := GF) (hG := hG) NP := by
  intro w c addr eps epsL
  wp_start as ⟨%Hp, #Heps, HNP⟩
  obtain ⟨Hk, Hb⟩ := Hp
  have hnc : w.goNodeCount = w.clients := by
    rcases Hk with Hk | Hk <;> simp [Workload.goNodeCount, Hk]
  ihave %Hel := ownSlice_len _ _ _ $$ Heps
  wp_auto
  wp_if_destruct
  · iapply HΦ; ipureintro; trivial
  wp_apply hNC
  rw [hnc]
  wp_if_destruct
  · iapply HΦ; ipureintro; trivial
  wp_if_destruct
  · iapply HΦ; ipureintro; trivial
  have h0 : 0 ≤ sint.Z c := by word
  have h1 : sint.Z c < sint.Z w.clients := by word
  rcases Hk with Hk | Hk <;>
  (
    simp only [Workload.val, Hk]
    wp_auto
    wp_apply (hRot (V := GoString) (T := go.string) eps DFrac.discard epsL c) as %out ⟨-, Hout⟩
    · iframe #
      ipureintro
      intro _
      exact ⟨h0, Hb h0 h1⟩
    wp_apply (hNode c addr out _) $$ [Hout HNP]
    · iframe
    iapply HΦ; ipureintro; trivial
  )

end proof

section proofFull
open Net client etcd_dist_client etcd_dist.view
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
  [etcdsrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions] in
theorem NodeMain.wp_proof
    (hNC : NodeCount.spec (GF := GF) (hG := hG))
    (hKv : ∀ [π : NetProtoGS] [ρ : RemoteGS] (G : etcd_txnlin.InM → Prop) (T : KVState → IProp GF),
      (∀ (x : VIn G) (σ : KVState), T σ ∗ ⌜kvRoom σ⌝ ⊢ |==> T (srvStep x.1 σ)) →
      NodeMain.specKv (GF := GF) (hG := hG) (kvNodePreLT (GF := GF) (ρ := ρ) G T))
    (hW : NodeMainWatch.spec (GF := GF) (hG := hG))
    (hA : NodeMainAuth.spec (GF := GF) (hG := hG))
    (hLT : ∀ [π : NetProtoGS] [ρ : RemoteGS], EtcdGrove.leasetiming.Node.spec (GF := GF) (hG := hG))
    (hS3 : ClockStepSat Clock.ReadingCond) :
    NodeMain.spec (GF := GF) (hG := hG) := by
  intro π ρ w c addr eps epsL
  by_cases hk0 : w.kind = W64 0
  · -- kv: M1's arm
    rw [wlNodeShare_kv hk0]
    have hgn : w.goNodeCount = w.clients := by simp [Workload.goNodeCount, hk0]
    wp_start_folded as ⟨%Hp, Hlt, #Heps, Hsh⟩
    obtain ⟨hpure, hlen, hpl, hV, htb, hAs⟩ := Hp
    unfold typed.maxMembers at hlen
    have hb := hpure.2.1
    rw [hgn] at hb
    have hT : ∀ (x : VIn kvAll) (σ : KVState),
        iprop(True) ∗ ⌜kvRoom σ⌝ ⊢ |==> (iprop(True) : IProp GF) := fun _ _ => by
      iintro -
      imodintro
      ipureintro
      trivial
    wp_apply (hKv kvAll (fun _ => iprop(True)) hT w c addr eps epsL) $$ [Hlt Hsh]
    · iframe #
      isplitr [Hlt Hsh]
      · ipureintro; exact ⟨Or.inl hk0, fun _ _ => by omega⟩
      iunfold kvNodePreLT
      iframe Hlt
      isplitr [Hsh]
      · ipureintro; exact htb
      iexact Hsh
    iapply HΦ; ipureintro; trivial
  by_cases hk2 : w.kind = W64 2
  · -- cache: the writers are `kvremote.Node`, at the store of puts (`cacheG`) extended by the change list
    -- (`cacheT γc`, whose law `cacheT_law` every put's server step keeps; #84, B1)
    rw [wlNodeShare_cache hk2]
    have hgn : w.goNodeCount = w.clients := by simp [Workload.goNodeCount, hk2]
    wp_start_folded as ⟨%Hp, Hlt, #Heps, Hsh⟩
    icases Hsh with ⟨%γc, Hsh⟩
    obtain ⟨hpure, hlen, hpl, hV, htb, hAs⟩ := Hp
    unfold typed.maxMembers at hlen
    have hb := hpure.2.1
    rw [hgn] at hb
    wp_apply (hKv cacheG (cacheT γc) (fun x σ => cacheT_law γc x.1 x.2.2 σ)
      w c addr eps epsL) $$ [Hlt Hsh]
    · iframe #
      isplitr [Hlt Hsh]
      · ipureintro; exact ⟨Or.inr hk2, fun _ _ => by omega⟩
      iunfold kvNodePreLT
      iframe Hlt
      isplitr [Hsh]
      · ipureintro; exact htb
      iexact Hsh
    iapply HΦ; ipureintro; trivial
  by_cases hk1 : w.kind = W64 1
  · -- watch: the writer
    rw [wlNodeShare_watch hk1]
    have hgn : w.goNodeCount = w.clients := by simp [Workload.goNodeCount, hk1]
    wp_start_folded as ⟨%Hp, Hlt, #Heps, Hsh⟩
    obtain ⟨hpure, hlen, hpl, hV, htb, hAs⟩ := Hp
    unfold typed.maxMembers at hlen
    have hb := hpure.2.1
    rw [hgn] at hb
    wp_apply (hW w c addr eps epsL) $$ [Hlt Hsh]
    · iframe #
      isplitr [Hlt Hsh]
      · ipureintro; exact ⟨hk1, fun _ _ => by omega⟩
      iintro %_
      iapply (nodeWatchPre_of addr _ hV htb (plainEndpoints_rotateL hpl _) hAs)
      iframe
    iapply HΦ; ipureintro; trivial
  by_cases hk5 : w.kind = W64 5
  · -- auth: the principal machine (`NodeMainAuth`), at the endpoints unrotated
    rw [wlNodeShare_auth hk5]
    wp_start_folded as ⟨%Hp, Hlt, #Heps, Hsh⟩
    obtain ⟨hpure, hlen, hpl, hV, htb, hAs⟩ := Hp
    unfold typed.maxMembers at hlen
    wp_apply (hA w c addr eps epsL) $$ [Hlt Hsh]
    · iframe #
      isplitr [Hlt Hsh]
      · ipureintro; exact hk5
      iintro %_
      iapply (nodeAuthPre_of addr epsL hV htb hpl hAs)
      iframe
    iapply HΦ; ipureintro; trivial
  by_cases hk11 : w.kind = W64 11
  · -- leaseTiming: `leasetiming.Node` at its share `ltNodePreG` (`ltNodePre` at the global ghost state; #90),
    -- the clock's S3 `hS3` (interim hypothesis, threaded up to `nodeBoot`)
    rw [wlNodeShare_leaseTiming hk11]
    wp_start as ⟨%Hp, Hlt, #Heps, Hsh⟩
    icases Hsh with ⟨%γ, Hsh⟩
    obtain ⟨hpure, hlen, hpl, hV, htb, hAs⟩ := Hp
    obtain ⟨hnc0, hnc1, -⟩ := hpure
    unfold typed.maxMembers at hlen
    ihave %Hel := ownSlice_len _ _ _ $$ Heps
    wp_auto
    wp_if_destruct
    · iapply HΦ; ipureintro; trivial
    wp_apply hNC
    wp_if_destruct
    · iapply HΦ; ipureintro; trivial
    wp_if_destruct
    · iapply HΦ; ipureintro; trivial
    have h0 : 0 ≤ sint.Z c := by word
    have h1 : sint.Z c + epsL.length ≤ 2 ^ 63 := by word
    simp only [Workload.val, hk11]
    wp_auto
    wp_apply (hLT hS3 γ c w.clients addr eps epsL w.maxTTL h0 h1) $$ [Hlt Hsh]
    · iframe #
      iframe Hlt
      isplitr [Hsh]
      · ipureintro; exact htb
      iunfold EtcdGrove.leasetiming.ltNodePreG at Hsh
      iunfold EtcdGrove.leasetiming.ltNodePre
      iexact Hsh
    iapply HΦ; ipureintro; trivial
  -- no client machine: `NodeCount` is `0`, `NodeMain` returns
  have hgn : w.goNodeCount = W64 0 := by
    unfold Workload.goNodeCount
    rw [if_neg (fun h => by
      rcases h with h | h | h
      · exact hk0 h
      · exact hk1 h
      · exact hk2 h), if_neg hk11, if_neg hk5]
  wp_start as ⟨%Hp, Hlt, #Heps, Hsh⟩
  wp_auto
  wp_if_destruct
  · iapply HΦ; ipureintro; trivial
  wp_apply hNC
  rw [hgn]
  wp_if_destruct
  · iapply HΦ; ipureintro; trivial
  exfalso
  word

end proofFull

end etcd_dist
end EtcdGrove
end Perennial
