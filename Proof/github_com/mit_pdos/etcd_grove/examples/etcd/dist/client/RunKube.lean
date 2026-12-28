/- Lean-first (no Rocq counterpart); #102 item 15, 2026-12-24. The proof of `RunKube`: four Kubernetes clients, each starting at another member, and the rounds. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunKube
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KubeJoin
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KubeView
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RotateLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchClientDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.MembersDefs
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.kubeStep
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.kubeCheck
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Rotate
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.New
public import Spec.go_uber_org.zap.NewNop
public import Spec.google_golang_org.grpc.WithNoProxy
public import Spec.go_etcd_io.etcd.client.v3.Client__Close
public import Spec.strconv.Itoa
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
theorem RunKube.wp_proof
    (wp_Rotate : Rotate.spec (GF := GF) (hG := hG))
    (wp_kubeStep : kubeStep.spec (GF := GF) (hG := hG))
    (wp_kubeCheck : kubeCheck.spec (GF := GF) (hG := hG))
    (wp_ended : ended.spec (GF := GF) (hG := hG))
    (wp_kNew : kubernetes.New.spec (GF := GF) (hG := hG))
    (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (wp_WithNoProxy : grpc.WithNoProxy.spec (GF := GF) (hG := hG))
    (wp_Close : EtcdGrove.Client.Close.spec (GF := GF) (hG := hG))
    (wp_Itoa : EtcdGrove.strconv.Itoa.spec (GF := GF) (hG := hG)) :
    RunKube.spec (GF := GF) (hG := hG) := by
  intro π eps addrs hV Htb hpl hAs
  wp_start as ⟨Hlt, #Heps, Hsh⟩
  haveI : ThreadBoundLe GF (2 ^ 30) := ⟨Htb⟩
  iunfold kubeShare at Hsh
  icases Hsh with ⟨%Γ, %γv, %γh, %σ₀, %Hfacts, #Hms, #Hpfx, Hhalf⟩
  obtain ⟨Hauth, Hrev0⟩ := Hfacts
  imod (kubeKV_alloc Γ.kv γv γh σ₀ Hrev0 ⊤) $$ [Hhalf] with ⟨%γ, #HK, Hrec, Hslots⟩
  · iframe Hhalf; iframe #
  imod (auth.modeTag_alloc (GF := GF) auth.AuthMode.off) with ⟨%tg, #Htg⟩
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pkc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.kubernetes $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Pgrpc : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Pstr : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  ihave %Helen := ownSlice_len $$ Heps
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply (wp_slice_make2 (V := Loc) (W64 4)) as %clsl ⟨Hclsl, -⟩
  · ipureintro; word
  (try wp_auto)
  -- the clients: each made one is a client, and its `Close` is deferred
  ihave HI : (∃ (j : Nat) (cv : w64) (cs : List Loc) (dv : GoFunc),
      "i" ∷ i_ptr ↦ W64 (j : Int) ∗ "c" ∷ c_ptr ↦ cv ∗
      "Hlt" ∷ levelTok 0 ∗ "defer" ∷ defer ↦ dv ∗
      "#Hdv" ∷ □ (∀ Ψ : val → IProp GF, ▷ Ψ #() -∗ WP (App (Val #dv) (Val #())) {{ Ψ }}) ∗
      "Hclsl" ∷ clsl ↦* (cs ++ List.replicate (4 - cs.length) (zero_val Loc)) ∗
      "#Hcls" ∷ ([∗list] kc ∈ cs, kubeCl kc Γ) ∗
      "%Hj" ∷ ⌜j ≤ 4 ∧ cs.length = j ∧ (j ≠ 0 → (addrs.length : Int) < maxAddr)⌝ : IProp GF)
      $$ [i c Hlt defer Hclsl]
  · iexists 0, _, [], _
    simp only [named, List.length_nil, Nat.sub_zero, List.nil_append]
    iframe
    isplitr
    · iintro !> %Ψ HΨ
      wp_auto
      (try iexact HΨ)
    isplitl
    · iapply BigSepL.bigSepL_nil.2; itrivial
    ipureintro; exact ⟨Nat.zero_le _, by simp, fun h => absurd rfl h⟩
  wp_for HI
  ihave %Hcll := ownSlice_len $$ Hclsl
  have hrl : (cs ++ List.replicate (4 - cs.length) (zero_val Loc)).length = 4 := by simp; omega
  have hcl4 : sint.Z clsl.len = 4 := by rw [hrl] at Hcll; have := Hcll.1; have := Hcll.2; word
  have hjZ : sint.Z (W64 (j : Int)) = j := by word
  have hjn : (sint.Z (W64 (j : Int))).toNat = j := by rw [hjZ]; rfl
  have hjn' : sint.nat (W64 (j : Int)) = j := hjn
  by_cases hj : j < 4
  · have hc : sint.Z (W64 (j : Int)) < sint.Z clsl.len := by rw [hjZ, hcl4]; omega
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by rw [hjZ]; omega
    simp only [hc, _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    (try simp only [h0, hc, _root_.and_self, ↓reduceIte])
    wp_apply (wp_load_slice_index clsl (sint.Z (W64 (j : Int))) _ (DFrac.own 1) (zero_val Loc) h0) $$ [Hclsl]
      as Hclsl
    · iframe Hclsl; ipureintro
      rw [hjn, List.getElem?_append_right (by omega), List.getElem?_replicate]
      rw [ite_eq_left (by omega)]
    (try wp_auto)
    wp_apply (wp_Rotate eps DFrac.discard addrs (W64 (j : Int))) $$ [] as %rot ⟨-, Hrot⟩
    · iframe #; ipureintro
      intro _
      refine ⟨h0, ?_⟩
      rw [hjZ]
      by_cases hz : j = 0
      · have := Helen.1; have := Helen.2; word
      · have := Hj.2.2 hz; simp only [maxAddr] at this; omega
    ihave %hmx := ownSlice_string_length_lt_maxAddr rot _ $$ Hrot
    rw [rotateL_length] at hmx
    imod ownSlice_persist _ _ _ $$ Hrot with #Hrot
    (try wp_auto)
    wp_apply wp_NewNop as %lg #Hlg
    (try wp_auto)
    wp_apply wp_WithNoProxy as %o #Ho
    wp_apply wp_slice_literal (V := GoInterface) [o]
    try (isplitr; (ipureintro; rfl))
    iintro %dol ⟨Hdol, -⟩
    simp only [go.arrayLiteralSize, List.foldl]
    (try wp_auto)
    imod ownSlice_persist _ _ _ $$ Hdol with #Hdol
    have hpl' := etcd_dist.plainEndpoints_rotateL hpl (sint.nat (W64 (j : Int)))
    wp_apply (wp_kNew _ (rotateL addrs (sint.nat (W64 (j : Int))))
      (tableWEnv Γ (rotateL addrs (sint.nat (W64 (j : Int)))) tg (Classical.choice hV)) (fun _ => iprop(False)))
      $$ [$Hlt] as %kc %cerr ⟨Hlt, Hcl⟩
    · ihave #Htracing : tracingOff (GF := GF) $$ []
      · iapply _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.tracingOff_of_init
        iPkgInit
      iframe #
      iunfold clientCfgOk
      simp only
      iframe #
      isplitr
      · isplitr
        · iexists 1
          isplitl []; rotate_left
          · iapply clientDirect_noProxy
          iunfold noProxyOptsAt, dialOptsAt
          iexists [o]
          iframe Hdol
          (try simp only [List.replicate_succ, List.replicate_zero])
          iapply BigSepL2.bigSepL2_singleton.2
          iexact Ho
        ipureintro
        refine ⟨hpl', ?_⟩
        simp
      iapply clientAuthPre_anon; rfl
    icases Hcl with (⟨%Hcerr, %cl, #Hkc, #Hnc, -, #Hcfg⟩ | %Hcfail)
    rotate_left
    · cases cerr with
      | nil => exact absurd rfl Hcfail
      | ok ei =>
        (try wp_auto)
        wp_apply wp_ended as %r -
        (try wp_auto)
        wp_for_post
        (try wp_auto)
        wp_apply Hdv
        (try wp_auto)
        iapply HΦ; iframe Hlt
    subst Hcerr
    ihave #HNP : clientNoProxy (GF := GF) cl $$ []
    · iunfold clientNoProxy
      iexists _, 1
      isplitr
      · ipureintro; omega
      isplitr
      · iexact Hcfg
      iunfold noProxyOptsAt, dialOptsAt
      iexists [o]
      (try simp only)
      iframe Hdol
      (try simp only [List.replicate_succ, List.replicate_zero])
      iapply BigSepL2.bigSepL2_singleton.2
      iexact Ho
    ihave #Hms' := etcd_dist.membersAt_rotateL (Gg := hG.goose_globalGS) addrs Γ (sint.nat (W64 (j : Int))) $$ Hms
    ihave ⟨%api, #Hkv⟩ := kvClient_of_new cl _ _ Γ $$ [Hnc HNP Hms']
    · iframe #
    ihave #Hcalls := kvCallsAt_of_kvClientAt cl api _ _ Γ Hauth $$ Hkv
    ihave #HKC : kubeCl kc Γ $$ []
    · iunfold kubeCl
      iexists cl
      iframe Hkc
      simp only [kubeView]
      iexists api
      iexact Hcalls
    ihave #Hclose := isNewClient_close cl _ _ $$ Hnc
    iStructNamed Hkc
    (try wp_auto)
    (try simp only [h0, hc, _root_.and_self, ↓reduceIte])
    wp_apply (wp_store_slice_index clsl (sint.Z (W64 (j : Int))) _ kc) $$ [Hclsl] as Hclsl
    · iframe Hclsl; ipureintro; rw [hrl, hjZ]; omega
    (try wp_auto)
    ihave ⟨%dv', defer, #Hdv'⟩ : iprop(∃ dv' : GoFunc, defer ↦ dv' ∗
        □ (∀ Ψ : val → IProp GF, ▷ Ψ #() -∗ WP (App (Val #dv') (Val #())) {{ Ψ }})) $$ [defer]
    · iexists _
      iframe defer
      iintro !> %Ψ HΨ
      wp_auto
      wp_apply wp_Close as %ce -
      · iframe #
      (try wp_auto)
      iapply Hdv
      iexact HΨ
    iclear Hdv
    wp_for_post
    iframe
    iexists j+1, _, cs ++ [kc], dv'
    rw [show W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) by word]
    simp only [named]
    iframe; iframe #
    isplitl [Hclsl]
    · iExactEq Hclsl
      rw [hjn, ← Hj.2.1, etcdstart.set_replicate_snoc _ _ _ _ (by omega)]
      simp
    ipureintro
    exact ⟨by omega, by simp; omega, fun _ => hmx⟩
  -- the tally, and the ghost state of the rounds
  have hj4 : j = 4 := by omega
  have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z clsl.len := by rw [hjZ, hcl4]; omega
  simp only [hc, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
  (try wp_auto)
  have hcs4 : cs.length = 4 := by omega
  rw [hcs4, Nat.sub_self, List.replicate_zero, List.append_nil]
  ipersist Hclsl
  rename Loc => io_ptr
  irename : (io_ptr ↦ W64 0 : IProp GF) => io
  imod (kubeTally_alloc «$r0_ptr» γ ⊤) $$ [«$r0» Hrec] with ⟨%lk, #Hlk, Hfull, Hseen⟩
  · iframe
  ihave Hrest : kubeRest γ (fun _ => 0) $$ [Hslots]
  · iunfold kubeRest; iexact Hslots
  ipersist t
  ipersist clis
  ihave IR : (∃ (i : Nat) (tl : KTally) (n : Nat → Nat), "io" ∷ io_ptr ↦ W64 (i : Int) ∗ "Hlt" ∷ levelTok 0 ∗
      "Hfull" ∷ kubeFull «$r0_ptr» γ tl ∗ "Hseen" ∷ kubeSeen «$r0_ptr» ∗ "Hrest" ∷ kubeRest γ n ∗
      "%Hin" ∷ ⌜i ≤ 40 ∧ ∀ c < 4, n c ≤ i⌝ : IProp GF) $$ [io Hlt Hfull Hseen Hrest]
  · iexists 0, _, _
    simp only [named]
    iframe
    ipureintro; exact ⟨Nat.zero_le _, fun _ _ => Nat.le_refl _⟩
  wp_for IR
  have hiZ : sint.Z (W64 (i : Int)) = i := by word
  have h40 : sint.Z (W64 40) = 40 := by decide
  wp_if_destruct
  · -- a round
    have hi40 : i < 40 := by
      first
        | (have := Hif; simp only [decide_eq_true_eq] at this; rw [hiZ, h40] at this; omega)
        | (have := Hif; simp at this; omega)
    (try wp_auto)
    imod kubeJoin.init wg_ptr Htb $$ wg with Hwg
    imod (kubeRound_start «$r0_ptr» γ lk tl n i Hin.2) $$ [Hfull Hrest] with ⟨%ρ, %hρ, #Hrd, Htodo⟩
    · iframe
    subst hρ
    ihave IS : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 (j : Int) ∗ "Hlt" ∷ levelTok 0 ∗
        "Hwg" ∷ kubeJoin.adder wg_ptr j iprop([∗list] c ∈ List.range j, kubeDid ρ γ i c) ∗
        "Htodo" ∷ ([∗list] c ∈ (List.range 4).drop j, kubeTodo ρ γ i c) ∗ "%Hj4" ∷ ⌜j ≤ 4⌝ : IProp GF)
        $$ [i Hlt Hwg Htodo]
    · iexists 0
      simp only [named, List.drop_zero, List.range_zero]
      iframe
      isplitl
      · iapply sync.tokJoinLS.ownAdder_wand _ kubeJoin.kubeJoinN 0 1 wg_ptr 0 iprop(True) $$ [] Hwg
        iintro -
        iapply BigSepL.bigSepL_nil.2; itrivial
      ipureintro; omega
    wp_for IS
    have hjs : sint.Z (W64 (j : Int)) = j := by word
    have hjs' : (sint.Z (W64 (j : Int))).toNat = j := by rw [hjs]; rfl
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by rw [hjs]; omega
    by_cases hj : j < 4
    · have hc : sint.Z (W64 (j : Int)) < sint.Z clsl.len := by rw [hjs, hcl4]; omega
      simp only [hc, _root_.decide_true, ↓reduceIte]
      (try wp_auto)
      (try simp only [h0, hc, _root_.and_self, ↓reduceIte])
      obtain ⟨kc, hkc⟩ : ∃ kc, cs[j]? = some kc := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      wp_apply (wp_load_slice_index clsl (sint.Z (W64 (j : Int))) cs DFrac.discard kc h0) $$ [] as -
      · iframe #; ipureintro; rw [hjs']; exact hkc
      ihave #Hkc := BigSepL.bigSepL_lookup hkc $$ Hcls
      (try wp_auto)
      wp_apply (sync.tokJoinLS.WaitGroup.wp_Add_of sync.WaitGroup.wp_Add (kubeDid ρ γ i j) kubeJoin.kubeJoinN 0 1
        wg_ptr j iprop([∗list] c ∈ List.range j, kubeDid ρ γ i c)) $$ [$Hwg $Hlt] as ⟨Hwg, Hpend⟩
      (try wp_auto)
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      simp only [List.getElem_range]
      icases Htodo with ⟨Hme, Htodo⟩
      wp_apply (kubeJoin.wp_fork wg_ptr (kubeDid ρ γ i j)) $$ [$Hpend] [Hme kc] as Hlt
      · iintro Hdone Hlt
        (try wp_auto)
        iunfold kubeTodo at Hme
        icases Hme with ⟨%k, %hk, Hslot, Hsh⟩
        wp_apply (wp_kubeStep kc «$r0_ptr» j k Γ γ γh σ₀ ρ hAs hj (by omega)) $$ [$Hlt $Hslot $Hsh] as
          ⟨Hlt, Hsh, %k', %hk', Hslot⟩
        · iframe #
        (try wp_auto)
        wp_apply (kubeJoin.wp_Done wg_ptr (kubeDid ρ γ i j)) $$ [$Psync $Hdone $Hlt Hslot Hsh] as Hthread
        · iunfold kubeDid, kubeTodo
          iexists k'
          iframe
          ipureintro; omega
        iframe Hthread
      wp_for_post
      iframe
      iexists j+1
      rw [show W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) by word]
      simp only [named]
      iframe
      isplitl
      · iapply sync.tokJoinLS.ownAdder_wand _ kubeJoin.kubeJoinN 0 1 wg_ptr (j+1) _ $$ [] Hwg
        iintro ⟨Ha, Hb⟩
        rw [List.range_succ]
        iapply BigSepL.bigSepL_snoc.2
        iframe
      ipureintro; omega
    have hj4e : j = 4 := by omega
    subst hj4e
    have hc : ¬ sint.Z (W64 ((4 : Nat) : Int)) < sint.Z clsl.len := by rw [hjs, hcl4]; omega
    simp only [hc, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    wp_apply (sync.tokJoinLS.WaitGroup.wp_Wait_of sync.WaitGroup.wp_Wait kubeJoin.kubeJoinN 0 1 wg_ptr 4
      iprop([∗list] c ∈ List.range 4, kubeDid ρ γ i c)) $$ [$Psync $Hwg] as ⟨Hall, -⟩
    iclear Htodo
    imod (kubeRound_end «$r0_ptr» γ ρ (i + 1)) $$ [Hall] with ⟨%tl', %n', %hn', Hfull, Hrest⟩
    · iframe; iframe #
    have hm : sint.Z (BitVec.srem (W64 (i : Int)) (W64 4)) = ((i % 4 : Nat) : Int) :=
      (by decide : ∀ m : Nat, m < 40 → sint.Z (BitVec.srem (W64 (m : Int)) (W64 4)) = ((m % 4 : Nat) : Int)) i hi40
    have hm' : (sint.Z (BitVec.srem (W64 (i : Int)) (W64 4))).toNat = i % 4 := by rw [hm]; rfl
    have hm0 : 0 ≤ sint.Z (BitVec.srem (W64 (i : Int)) (W64 4)) := by rw [hm]; omega
    have hm4 : sint.Z (BitVec.srem (W64 (i : Int)) (W64 4)) < sint.Z clsl.len := by rw [hm, hcl4]; omega
    simp only [hm0, hm4, _root_.and_self, ↓reduceIte]
    obtain ⟨kc, hkc⟩ : ∃ kc, cs[i % 4]? = some kc := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    wp_apply (wp_load_slice_index clsl (sint.Z (BitVec.srem (W64 (i : Int)) (W64 4))) cs DFrac.discard kc hm0) $$ [] as -
    · iframe #; ipureintro; rw [hm']; exact hkc
    ihave #Hkc := BigSepL.bigSepL_lookup hkc $$ Hcls
    (try wp_auto)
    wp_apply (wp_kubeCheck kc «$r0_ptr» n' tl' Γ γ γh σ₀ hAs) $$ [$Hlt $Hfull $Hseen Hrest] as
      ⟨Hlt, Hfull, Hseen, Hrest⟩
    · iunfold kubeRest at Hrest; iframe; iframe #
    (try wp_auto)
    wp_for_post
    iframe
    iexists i+1, tl', n'
    rw [show W64 (i : Int) + W64 1 = W64 ((i + 1 : Nat) : Int) by word]
    simp only [named]
    iunfold kubeRest
    iframe
    ipureintro; exact ⟨by omega, hn'⟩
  -- the result
  iunfold kubeSeen at Hseen
  icases Hseen with ⟨%a, %b, %d, Ha, Hb, Hd⟩
  iunfold kubeFull at Hfull
  icases Hfull with ⟨Hcts, -⟩
  iunfold kubeCounts at Hcts
  icases Hcts with ⟨%rf, Hu, -, -, -, Hrf⟩
  (try wp_auto)
  wp_if_destruct
  · wp_apply wp_ended as %r -
    (try wp_auto)
    wp_apply Hdv
    (try wp_auto)
    iapply HΦ; iframe Hlt
  wp_apply wp_Itoa as %s1 -
  (try wp_auto)
  wp_apply wp_Itoa as %s2 -
  (try wp_auto)
  wp_apply wp_Itoa as %s3 -
  (try wp_auto)
  wp_apply wp_Itoa as %s4 -
  (try wp_auto)
  wp_apply wp_Itoa as %s5 -
  (try wp_auto)
  wp_apply Hdv
  (try wp_auto)
  iapply HΦ; iframe Hlt

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
