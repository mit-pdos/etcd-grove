/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/MainReady.lean`. Lean-first.
- `MainReady.wp_proofKv` (N7-kv, M1): the kv arm, at `RunKV.spec OP`.
- `MainReady.wp_proof` (F8): every arm. The kv arm is `MainReady.specKv` at `kvOrchPre`; each other arm calls its
  workload's `Run*` at the share's parts (`wlShare_*`), the level-`0` token split off the thread token
  (`threadTok_level0`; `RunCache` takes it whole), and the pure facts; `auth` is `MainReadyAuth.spec`'s arm (F7 S14), `authLease` calls
  `RunAuthLease` at `authLeaseShare` (F7 fork), `authAdmin` calls `RunAuthAdmin` at `authAdminShare` (#101 item 6;
  `RunAuthAdmin.spec` a callee hypothesis). Maintenance dispatch uses the same hash
  agreement law for every member. MoveLeader uses the Maintenance share.
  Locks uses the single writer share. An unknown kind returns `ended`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MainReady
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunKV
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MainReadyAuth
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunAuthLease
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunAuthAdmin
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.NodeCount
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunCompact
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunMirror
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunSTM
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunKube
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunQuota
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunNaming
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunWatch
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunCache
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunPutGet
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunDurable
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunMaint
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunMoveLeader
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunHealth
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunDowngrade
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunLeaseRead
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunLeaseCatchup
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunLocks
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunRecipes
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunLeasing
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunLeaseExpiry
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.WellFormedLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NsOrch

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

theorem MainReady.wp_proofKv (OP : List GoString → List GoString → w64 → IProp GF)
    (hNC : NodeCount.spec (GF := GF) (hG := hG))
    (hRun : RunKV.spec (GF := GF) (hG := hG) OP) :
    MainReady.specKv (GF := GF) (hG := hG) OP := by
  intro w eps nodes heps stops epsL ns hepsL stsL ready
  wp_start as ⟨%Hk, #Heps, #Hnodes, -, -, #Hready, HOP⟩
  wp_auto
  wp_if_destruct
  · wp_func_call; wp_call; wp_auto
    iapply HΦ; ipureintro; trivial
  wp_apply hNC
  wp_if_destruct
  · -- `hasSetUp(KV)` is false: `ready()`
    wp_func_call; wp_call; wp_auto
    simp only [Workload.val, Hk]
    wp_auto
    iunfold readySpec at Hready
    wp_apply Hready
    -- the switch: kind 0, `RunKV`
    wp_apply (hRun eps nodes epsL ns w.ops ready) $$ [HOP] as %r -
    · iunfold readySpec; iframe #; iframe
    iapply HΦ; ipureintro; trivial
  · wp_func_call; wp_call; wp_auto
    iapply HΦ; ipureintro; trivial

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
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

set_option maxHeartbeats 1600000 in
theorem MainReady.wp_proof
    (hNC : NodeCount.spec (GF := GF) (hG := hG))
    (hKv : ∀ [π : NetProtoGS] [ρ : RemoteGS],
      MainReady.specKv (GF := GF) (hG := hG) (kvOrchRunPre (GF := GF) (ρ := ρ)))
    (hRW : RunWatch.spec (GF := GF) (hG := hG))
    (hRC : RunCache.spec (GF := GF) (hG := hG))
    (hCo : RunCompact.spec (GF := GF) (hG := hG))
    (hMi : RunMirror.spec (GF := GF) (hG := hG))
    (hKu : RunKube.spec (GF := GF) (hG := hG))
    (hQu : RunQuota.spec (GF := GF) (hG := hG))
    (hNa : RunNaming.spec (GF := GF) (hG := hG))
    (hST : RunSTM.spec (GF := GF) (hG := hG))
    (hPG : RunPutGet.spec (GF := GF) (hG := hG))
    (hDu : RunDurable.spec (GF := GF) (hG := hG))
    (hLR : RunLeaseRead.spec (GF := GF) (hG := hG))
    (hLC : RunLeaseCatchup.spec (GF := GF) (hG := hG))
    (hLocks : RunLocks.spec (GF := GF) (hG := hG))
    (hRecipes : RunRecipes.spec (GF := GF) (hG := hG))
    (hLeasing : RunLeasing.spec (GF := GF) (hG := hG))
    (hLE : RunLeaseExpiry.spec (GF := GF) (hG := hG))
    (hA : MainReadyAuth.spec (GF := GF) (hG := hG))
    (hAL : RunAuthLease.spec (GF := GF) (hG := hG))
    (hAA : RunAuthAdmin.spec (GF := GF) (hG := hG))
    (hMa : ∀ [_π : NetProtoGS] (Γ : DistView) (H : w64 → w64 → w32 → IProp GF),
      Γ.auth = false → RunMaint.spec (GF := GF) (hG := hG) (fun ep =>
        iprop(maintHashAgree H ∗ ∃ (mid : w64) (fl : Nat → IProp GF), etcdAddrAtMaintW ep Γ none mid H fl)))
    -- (#101 item 10) the moveLeader workload, at Maintenance's share
    (hML : ∀ [_π : NetProtoGS] (Γ : DistView) (H : w64 → w64 → w32 → IProp GF),
      Γ.auth = false → RunMoveLeader.spec (GF := GF) (hG := hG) (fun ep =>
        iprop(maintHashAgree H ∗ ∃ (mid : w64) (fl : Nat → IProp GF), etcdAddrAtMaintW ep Γ none mid H fl)))
    -- (#102 item 9) the health workload
    (hHe : ∀ [_π : NetProtoGS], RunHealth.spec (GF := GF) (hG := hG))
    -- (#102 item 10) the downgrade workload, at Maintenance's share
    (hDg : ∀ [_π : NetProtoGS] (Γ : DistView) (H : w64 → w64 → w32 → IProp GF),
      Γ.auth = false → RunDowngrade.spec (GF := GF) (hG := hG) (fun ep =>
        iprop(maintHashAgree H ∗ ∃ (mid : w64) (fl : Nat → IProp GF), etcdAddrAtMaintW ep Γ none mid H fl))) :
    MainReady.spec (GF := GF) (hG := hG) := by
  intro π ρ errA fmtA rpcA w eps nodes heps stops epsL ns hepsL stsL ready
  by_cases hk17 : w.kind = W64 17
  · -- health (#102 item 9)
    rw [wlShareH_health hk17]
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, #Hsh⟩
    obtain ⟨-, hpl, hV, htb, -, -⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    ihave %Hel := ownSlice_len _ _ _ $$ Heps
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    have hne : epsL ≠ [] := by
      intro h; rw [h] at Hel; simp at Hel; word
    wp_apply hNC
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk17]
      wp_auto
      iunfold readySpec at Hready
      wp_apply Hready
      icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
      wp_apply (hHe eps heps stops epsL hepsL stsL w.clients w.ops hV htb hne) $$ [Hlt] as %r -
      · iframe #; iframe
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
  rw [wlShareH_ne hk17]
  by_cases hk0 : w.kind = W64 0
  · -- kv: M1's arm
    rw [wlShare_kv hk0]
    wp_start_folded as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
    obtain ⟨-, hpl, hV, htb, -, hAs⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    wp_apply (hKv w eps nodes heps stops epsL ns hepsL stsL ready) $$ [Hsh Hlt] as %r -
    · iframe #
      isplitr [Hsh Hlt]
      · ipureintro; exact hk0
      iunfold kvOrchRunPre
      iframe Hsh Hlt
      ipureintro; exact ⟨hV, htb, hpl, hAs⟩
    iapply HΦ; ipureintro; trivial
  have hkk : kindKnown w.kind ∨ ¬ kindKnown w.kind := Classical.em _
  rcases hkk with hkn | hkn
  rotate_left
  · -- an unknown kind: `ended("unknown workload")`
    rw [wlShare_other hkn]
    have hd0 : decide (w.kind = W64 0) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd1 : decide (w.kind = W64 1) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd2 : decide (w.kind = W64 2) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd3 : decide (w.kind = W64 3) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd4 : decide (w.kind = W64 4) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd5 : decide (w.kind = W64 5) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd6 : decide (w.kind = W64 6) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd7 : decide (w.kind = W64 7) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd8 : decide (w.kind = W64 8) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd9 : decide (w.kind = W64 9) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd10 : decide (w.kind = W64 10) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd11 : decide (w.kind = W64 11) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd12 : decide (w.kind = W64 12) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd13 : decide (w.kind = W64 13) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd14 : decide (w.kind = W64 14) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd15 : decide (w.kind = W64 15) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd16 : decide (w.kind = W64 16) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd19 : decide (w.kind = W64 19) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd21 : decide (w.kind = W64 21) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd18 : decide (w.kind = W64 18) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd17 : decide (w.kind = W64 17) = false := decide_eq_false hk17
    have hd20 : decide (w.kind = W64 20) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd22 : decide (w.kind = W64 22) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    have hd23 : decide (w.kind = W64 23) = false :=
      decide_eq_false (fun he => hkn (by rw [he]; decide))
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    wp_apply hNC
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iterate 8 ((try simp only [hd1, hd2, hd5, hd6, hd8, hd12, hd15]); (try wp_auto))
      iunfold readySpec at Hready
      wp_apply Hready
      iterate 25 ((try simp only [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15, hd16, hd17, hd18, hd19, hd20, hd21, hd22, hd23]); (try wp_auto))
      wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
  rcases kindKnown_cases w.kind hkn with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  · exact absurd hk hk0
  · -- watch
    rw [wlShare_watch hk]
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨hpure, hpl, hV, htb, hrb, hAs⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    ihave %Hel := ownSlice_len _ _ _ $$ Heps
    ihave %Hnl := ownSlice_len _ _ _ $$ Hnodes
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    wp_apply hNC
    wp_if_destruct
    · have hlen : (ns.length : Int) = sint.Z w.goNodeCount := by word
      wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk]
      wp_auto
      have hgn : w.goNodeCount = w.clients := by simp [Workload.goNodeCount, hk]
      obtain ⟨hops, hmul⟩ := hpure.2.2.1 (Or.inl hk)
      have hmul' : (ns.length : Int) * sint.Z w.ops < 2 ^ 63 := by
        rw [hlen, hgn]; exact Int.lt_of_lt_of_le hmul (by decide)
      icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
      iunfold readySpec at Hready
      wp_apply (hRW eps nodes epsL ns w.ops ready hV htb hpl hops hmul' hrb) $$ [Hlt Hsh] as %r -
      · iframe #; iframe
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
  · -- cache
    rw [wlShare_cache hk]
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨hpure, hpl, hV, htb, hrb, hAs⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    ihave %Hel := ownSlice_len _ _ _ $$ Heps
    ihave %Hnl := ownSlice_len _ _ _ $$ Hnodes
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    wp_apply hNC
    wp_if_destruct
    · have hlen : (ns.length : Int) = sint.Z w.goNodeCount := by word
      wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk]
      wp_auto
      have hgn : w.goNodeCount = w.clients := by simp [Workload.goNodeCount, hk]
      obtain ⟨hops, hmul⟩ := hpure.2.2.1 (Or.inr hk)
      have hmul' : (ns.length : Int) * sint.Z w.ops < 2 ^ 63 := by
        rw [hlen, hgn]; exact Int.lt_of_lt_of_le hmul (by decide)
      iunfold readySpec at Hready
      have h2w : 2 * ns.length < 2 ^ 63 := by have := hpure.2.1; omega
      wp_apply (hRC eps nodes epsL ns w.ops ready hV htb hpl hops hmul' h2w hrb hAs) $$ [Htok Hsh] as %r -
      · iframe #; iframe
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
  · -- compact
    rw [wlShare_compact hk]
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨hpure, hpl, hV, htb, hrb, hAs⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    wp_apply hNC
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk]
      wp_auto
      iunfold readySpec at Hready
      wp_apply Hready
      icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
      wp_apply (hCo eps epsL hV htb hpl hAs) $$ [Hlt Hsh] as %r -
      · iframe #; iframe
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
  · -- putget
    rw [wlShare_putget hk]
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨hpure, hpl, hV, htb, hrb, hAs⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    ihave %Hel := ownSlice_len _ _ _ $$ Heps
    ihave %Hnl := ownSlice_len _ _ _ $$ Hnodes
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    wp_apply hNC
    wp_if_destruct
    · have hlen : (ns.length : Int) = sint.Z w.goNodeCount := by word
      wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk]
      wp_auto
      iunfold readySpec at Hready
      wp_apply Hready
      icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
      wp_apply (hPG eps epsL hV htb hpl hAs) $$ [Hlt Hsh] as %r -
      · iframe #; iframe
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
  · -- auth: `MainReadyAuth`'s arm (F7 S14), at `authShare`
    rw [wlShare_auth hk]
    wp_start_folded as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨-, -, hm⟩ := Hp
    wp_apply (hA w eps nodes heps stops epsL ns hepsL stsL ready) $$ [Htok Hsh] as %r -
    · iframe #
      iframe
      ipureintro; exact ⟨hk, hm⟩
    iapply HΦ; ipureintro; trivial
  · -- authLease: `RunAuthLease` at `authLeaseShare` (F7 fork): the guards as `MainReadyAuth`'s
    rw [wlShare_authLease hk]
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨hpure, hpl, hV, htb, hrb, hAs⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    ihave %Hel := ownSlice_len _ _ _ $$ Heps
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    have hne : epsL ≠ [] := by
      intro h; rw [h] at Hel; simp at Hel; word
    wp_apply hNC
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk]
      wp_auto
      iunfold authLeaseShare at Hsh
      icases Hsh with ⟨%Γ, %γR, %σ0, %Hq, #Hms, #HkvI, #HL0, HkV, Hview⟩
      obtain ⟨hauth, hlm, hγR, hau, hls, hσ0⟩ := Hq
      icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
      wp_apply (hAL Γ eps epsL ready γR σ0 hV htb hAs hne hauth hlm hγR hau hls hσ0)
        $$ [Hlt HkV Hview] as %r -
      · iframe #; iframe
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
  · -- leaseRead
    rw [wlShare_leaseRead hk]
    unfold leaseShare
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨hpure, hpl, hV, htb, hrb, hAs⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    ihave %Hel := ownSlice_len _ _ _ $$ Heps
    ihave %Hnl := ownSlice_len _ _ _ $$ Hnodes
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    wp_apply hNC
    wp_if_destruct
    · have hlen : (ns.length : Int) = sint.Z w.goNodeCount := by word
      wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk]
      wp_auto
      iunfold readySpec at Hready
      wp_apply Hready
      icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
      icases Hsh with ⟨%Γ, %HΓ, Hlm⟩
      wp_apply (hLR Γ eps epsL hV htb hAs HΓ.1) $$ [Hlt Hlm] as %r -
      · iframe #; iframe
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
  · -- leaseCatchup
    rw [wlShare_leaseCatchup hk]
    unfold leaseGrantShare
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨hpure, hpl, hV, htb, hrb, hAs⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    ihave %Hel := ownSlice_len _ _ _ $$ Heps
    ihave %Hnl := ownSlice_len _ _ _ $$ Hnodes
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    wp_apply hNC
    wp_if_destruct
    · have hlen : (ns.length : Int) = sint.Z w.goNodeCount := by word
      wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk]
      wp_auto
      icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
      icases Hsh with ⟨%Γ, %HΓ, #HKR, Hlm⟩
      wp_apply (hLC Γ eps epsL ready hV htb hAs HΓ.1 HΓ.2.1 HΓ.2.2 hpl.1) $$ [Hlt Hlm] as %r -
      · iframe #; iframe
        iintro %Ψ HΨ
        iunfold readySpec at Hready
        wp_apply Hready
        iexact HΨ
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
  · -- leaseExpiry
    rw [wlShare_leaseExpiry hk]
    unfold leaseGrantShare
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨hpure, hpl, hV, htb, hrb, hAs⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    ihave %Hel := ownSlice_len _ _ _ $$ Heps
    ihave %Hnl := ownSlice_len _ _ _ $$ Hnodes
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    wp_apply hNC
    wp_if_destruct
    · have hlen : (ns.length : Int) = sint.Z w.goNodeCount := by word
      wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk]
      wp_auto
      iunfold readySpec at Hready
      wp_apply Hready
      icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
      icases Hsh with ⟨%Γ, %HΓ, #HKR, Hlm⟩
      wp_apply (hLE Γ eps epsL hV htb hAs HΓ.1 HΓ.2.1 HΓ.2.2) $$ [Hlt Hlm] as %r -
      · iframe #; iframe
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
  · -- durable
    rw [wlShare_durable hk]
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨hpure, hpl, hV, htb, hrb, hAs⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    ihave %Hel := ownSlice_len _ _ _ $$ Heps
    ihave %Hnl := ownSlice_len _ _ _ $$ Hnodes
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    wp_apply hNC
    wp_if_destruct
    · have hlen : (ns.length : Int) = sint.Z w.goNodeCount := by word
      wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk]
      wp_auto
      iunfold readySpec at Hready
      wp_apply Hready
      icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
      have hcl : 0 ≤ sint.Z w.clients := hpure.2.2.2.1 hk
      wp_apply (hDu eps epsL w.clients hcl hV htb hpl hAs) $$ [Hlt Hsh] as %r -
      · iframe #; iframe
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
  · -- maint
    rw [wlShare_maint (Or.inl hk)]
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨hpure, hpl, hV, htb, hrb, hAs⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    ihave %Hel := ownSlice_len _ _ _ $$ Heps
    ihave %Hnl := ownSlice_len _ _ _ $$ Hnodes
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    wp_apply hNC
    wp_if_destruct
    · have hlen : (ns.length : Int) = sint.Z w.goNodeCount := by word
      wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk]
      wp_auto
      iunfold readySpec at Hready
      wp_apply Hready
      icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
      iunfold maintShare at Hsh
      icases Hsh with ⟨%Γ, %H, %hp, #Hag, #Hms⟩
      ihave #Hag := Hag $$ %hG.goose_localGS
      wp_apply (hMa Γ H hp.1 eps epsL w.clients w.ops hV htb hp.2.1 hp.2.2) $$ [Hlt] as %r -
      · iframe #; iframe
        iapply (BigSepL.bigSepL_impl (Ψ := fun _ ep =>
          iprop(maintHashAgree H ∗ ∃ (mid : w64) (fl : Nat → IProp GF), etcdAddrAtMaintW ep Γ none mid H fl))) $$ Hms
        imodintro
        iintro %k %ep %he Hm
        iframe # Hm
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
  · -- authAdmin: `RunAuthAdmin` at `authAdminShare` (#101 item 6): the guards as authLease's, no early `ready()`
    rw [wlShare_authAdmin hk]
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨hpure, hpl, hV, htb, hrb, hAs⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    ihave %Hel := ownSlice_len _ _ _ $$ Heps
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    have hne : epsL ≠ [] := by
      intro h; rw [h] at Hel; simp at Hel; word
    wp_apply hNC
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk]
      wp_auto
      iunfold authAdminShare at Hsh
      icases Hsh with ⟨%Γ, %γR, %σ0, %Hq, #Hms, #HkvI, #HL0, HkV, Hview⟩
      obtain ⟨hauth, hγR, hau, hch⟩ := Hq
      icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
      wp_apply (hAA Γ eps epsL ready γR σ0 hV htb hAs hne hauth hγR hau hch)
        $$ [Hlt HkV Hview] as %r -
      · iframe #; iframe
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
  · -- locks
    rw [wlShare_locks hk]
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨hpure, hpl, hV, htb, hrb, hAs⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    ihave %Hel := ownSlice_len _ _ _ $$ Heps
    ihave %Hnl := ownSlice_len _ _ _ $$ Hnodes
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    wp_apply hNC
    wp_if_destruct
    · have hlen : (ns.length : Int) = sint.Z w.goNodeCount := by word
      wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk]
      wp_auto
      iunfold readySpec at Hready
      wp_apply Hready
      icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
      wp_apply (hLocks eps epsL hV htb hpl hAs) $$ [$Hlt $Heps $Hsh] as %r -
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial

  · -- moveLeader (#101 item 10)
    rw [wlShare_maint (Or.inr (Or.inl hk))]
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨hpure, hpl, hV, htb, hrb, hAs⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    ihave %Hel := ownSlice_len _ _ _ $$ Heps
    ihave %Hnl := ownSlice_len _ _ _ $$ Hnodes
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    wp_apply hNC
    wp_if_destruct
    · have hlen : (ns.length : Int) = sint.Z w.goNodeCount := by word
      wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk]
      wp_auto
      iunfold readySpec at Hready
      wp_apply Hready
      icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
      iunfold maintShare at Hsh
      icases Hsh with ⟨%Γ, %H, %hp, #Hag, #Hms⟩
      ihave #Hag := Hag $$ %hG.goose_localGS
      wp_apply (hML Γ H hp.1 eps epsL w.clients w.ops hV htb hp.2.1 hp.2.2) $$ [Hlt] as %r -
      · iframe #; iframe
        iapply (BigSepL.bigSepL_impl (Ψ := fun _ ep =>
          iprop(maintHashAgree H ∗ ∃ (mid : w64) (fl : Nat → IProp GF), etcdAddrAtMaintW ep Γ none mid H fl))) $$ Hms
        imodintro
        iintro %k %ep %he Hm
        iframe # Hm
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
  · -- naming (#102 item 7)
    rw [wlShare_naming hk]
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨hpure, hpl, hV, htb, hrb, hAs⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    wp_apply hNC
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk]
      wp_auto
      iunfold readySpec at Hready
      icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
      wp_apply (hNa eps epsL ready hV htb hpl hAs) $$ [Hlt Hsh] as %r -
      · iframe Hlt Hsh Heps
        iintro !> %Ψ HΨ
        wp_apply Hready
        iexact HΨ
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
  · -- mirror (#102 item 8)
    rw [wlShare_mirror hk]
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨hpure, hpl, hV, htb, hrb, hAs⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    wp_apply hNC
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk]
      wp_auto
      iunfold readySpec at Hready
      wp_apply Hready
      icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
      wp_apply (hMi eps epsL hV htb hpl hAs) $$ [Hlt Hsh] as %r -
      · iframe #; iframe
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
  · exact absurd hk hk17
  · -- downgrade (#102 item 10)
    rw [wlShare_maint (Or.inr (Or.inr hk))]
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨hpure, hpl, hV, htb, hrb, hAs⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    ihave %Hel := ownSlice_len _ _ _ $$ Heps
    ihave %Hnl := ownSlice_len _ _ _ $$ Hnodes
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    wp_apply hNC
    wp_if_destruct
    · have hlen : (ns.length : Int) = sint.Z w.goNodeCount := by word
      wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk]
      wp_auto
      iunfold readySpec at Hready
      wp_apply Hready
      icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
      iunfold maintShare at Hsh
      icases Hsh with ⟨%Γ, %H, %hp, #Hag, #Hms⟩
      ihave #Hag := Hag $$ %hG.goose_localGS
      wp_apply (hDg Γ H hp.1 eps epsL w.ops hV htb hp.2.1 hp.2.2) $$ [Hlt] as %r -
      · iframe #; iframe
        iapply (BigSepL.bigSepL_impl (Ψ := fun _ ep =>
          iprop(maintHashAgree H ∗ ∃ (mid : w64) (fl : Nat → IProp GF), etcdAddrAtMaintW ep Γ none mid H fl))) $$ Hms
        imodintro
        iintro %k %ep %he Hm
        iframe # Hm
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
  · -- recipes
    rw [wlShare_recipes hk]
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨hpure, hpl, hV, htb, hrb, hAs⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    ihave %Hel := ownSlice_len _ _ _ $$ Heps
    ihave %Hnl := ownSlice_len _ _ _ $$ Hnodes
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    wp_apply hNC
    wp_if_destruct
    · have hlen : (ns.length : Int) = sint.Z w.goNodeCount := by word
      wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk]
      wp_auto
      iunfold readySpec at Hready
      wp_apply Hready
      icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
      wp_apply (hRecipes eps epsL hV htb hpl hAs) $$ [$Hlt $Heps $Hsh] as %r -
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
  · -- stm (#102 item 13)
    rw [wlShare_stm hk]
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨hpure, hpl, hV, htb, hrb, hAs⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    wp_apply hNC
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk]
      wp_auto
      iunfold readySpec at Hready
      wp_apply Hready
      icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
      wp_apply (hST eps epsL w.clients w.ops hV htb hrb hpl hAs) $$ [Hlt Hsh] as %r -
      · iframe #; iframe
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
  · -- leasing (#102 item 14)
    rw [wlShare_leasing hk]
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨hpure, hpl, hV, htb, hrb, hAs⟩ := Hp
    ihave %Hel := ownSlice_len _ _ _ $$ Heps
    ihave %Hnl := ownSlice_len _ _ _ $$ Hnodes
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    wp_apply hNC
    wp_if_destruct
    · have hlen : (ns.length : Int) = sint.Z w.goNodeCount := by word
      wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk]
      wp_auto
      iunfold readySpec at Hready
      wp_apply Hready
      icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
      wp_apply (hLeasing eps epsL w.clients w.ops hV htb hpl hAs (hpure.2.2.2.2 hk)) $$ [$Hlt $Heps $Hsh] as %r -
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
  · -- kube (#102 item 15)
    rw [wlShare_kube hk]
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨hpure, hpl, hV, htb, hrb, hAs⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    wp_apply hNC
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk]
      wp_auto
      iunfold readySpec at Hready
      wp_apply Hready
      icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
      wp_apply (hKu eps epsL hV htb hpl hAs) $$ [Hlt Hsh] as %r -
      · iframe #; iframe
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
  · -- quota (#102 item 16)
    rw [wlShare_quota hk]
    wp_start as ⟨%Hp, Htok, #Heps, #Hnodes, #Hheps, #Hstops, #Hready, Hsh⟩
    obtain ⟨hpure, hpl, hV, htb, hrb, hAs⟩ := Hp
    replace htb := Nat.le_trans htb (show 2 ^ 29 ≤ 2 ^ 30 by decide)
    wp_auto
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial
    wp_apply hNC
    wp_if_destruct
    · wp_func_call; wp_call; wp_auto
      simp only [Workload.val, hk]
      wp_auto
      iunfold readySpec at Hready
      wp_apply Hready
      icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, -⟩
      wp_apply (hQu eps epsL hV htb hpl hAs) $$ [Hlt Hsh] as %r -
      · iframe #; iframe
      iapply HΦ; ipureintro; trivial
    · wp_func_call; wp_call; wp_auto
      iapply HΦ; ipureintro; trivial

end proofFull

end etcd_dist
end EtcdGrove
end Perennial
