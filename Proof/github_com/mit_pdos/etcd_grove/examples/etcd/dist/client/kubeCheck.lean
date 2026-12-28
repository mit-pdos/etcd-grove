/- Lean-first (no Rocq counterpart); #102 item 15, 2026-12-24. The proof of `kubeCheck`: the List's sum is within the tally's bounds, a Count at its revision counts it, and
its pages at that revision are its pieces. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.kubeCheck
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KubePages
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KubeCalls
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.kubeValue
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.mirrorOf
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.pickInt
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__GetV
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__ListV
public import Spec.go_etcd_io.etcd.client.v3.kubernetes.Client__CountV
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
theorem kubeCheck.wp_proof
    (wp_kubeValue : kubeValue.spec (GF := GF) (hG := hG))
    (wp_mirrorOf : mirrorOf.spec (GF := GF) (hG := hG))
    (wp_pickInt : pickInt.spec (GF := GF) (hG := hG))
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (h_get : kubernetes.kvGetFuture.law (GF := GF) (hG := hG))
    (wp_List : kubernetes.Client.List.specV (GF := GF) (hG := hG))
    (wp_Count : kubernetes.Client.Count.specV (GF := GF) (hG := hG))
    (wp_Get : kubernetes.Client.Get.specV (GF := GF) (hG := hG)) :
    kubeCheck.spec (GF := GF) (hG := hG) := by
  intro kc t n tl Γ γ γh σ₀ hAs
  wp_start as ⟨Hlt, #Hkc, #HK, Hfull, Hseen, Hsl⟩
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pkc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.kubernetes $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #HKi := HK
  iunfold kubeKV at HKi
  icases HKi with ⟨%γv, -, #Hinv, -⟩
  iunfold kubeFull at Hfull
  icases Hfull with ⟨Hc, Hrec⟩
  imod (kubeInv_rec γ γv tl) $$ [Hrec] with ⟨Hrec, %F0, #HF0, %hF0⟩
  · iframe Hrec; iframe #
  obtain ⟨hF0, hb1, hb2, hb3, hb4⟩ := hF0
  imod (monoListLbOwn_nil (GF := GF) (A := List mvcc.Change) γh) with #Hl0
  ihave #Hau := kubeReadAu (Gg := hG.goose_globalGS) γ Γ.kv γh σ₀ [] F0 $$ []
  · iframe #
  iunfold kubeCounts at Hc
  icases Hc with ⟨%rf, Hup, Hmu, Hdn, Hmd, Hrf⟩
  iunfold kubeSeen at Hseen
  icases Hseen with ⟨%c1, %c2, %c3, Hs1, Hs2, Hs3⟩
  iunfold kubeCl at Hkc
  icases Hkc with ⟨%cl, #Hks, #Hh⟩
  iStructNamed Hks
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ [] as %ctx %cd %cancel ⟨#Hcancel, #Hctx, #Hce, -⟩
  (try wp_auto)
  -- the List of all the counters
  rw [method_unfold (t := go.GoType.PointerType go_etcd_io.etcd.client.v3.kubernetes.Client.ty) (m := go!"List")]
  wp_call
  (try wp_auto)
  rw [show (zero_val go_etcd_io.etcd.client.v3.kubernetes.ListOptions) =
    go_etcd_io.etcd.client.v3.kubernetes.ListOptions.mk (W64 0) (W64 0) [] from rfl]
  wp_apply (wp_List (kubeVal kc cl) (kubeView Γ) ctx cd kubePfx ⟨W64 0, W64 0, []⟩
      (fun _ => kubeSaw (Gg := hG.goose_globalGS) γ γh σ₀ [] F0) (kubeView_kvField Γ) (kubeView_rangeLaw h_get Γ) (by decide) (Nat.zero_le _)
      (show 0 ≤ sint.Z (W64 0) by decide) (show 0 ≤ sint.Z (W64 0) by decide) (Or.inl rfl)) $$ [$Hlt]
    as %all %aerr ⟨Hlt, Hout⟩
  · iframe #
    iintro %_
    imodintro
    imodintro
    simp only [kubeView]
    iapply BigAndL.bigAndL_singleton.2
    iright; iexact Hau
  icases Hout with (⟨%He, %σ, #Hsaw, %Hσ, Hall⟩ | ⟨%He, -⟩)
  rotate_left
  · cases aerr with
    | nil => exact absurd rfl He
    | ok ei =>
      (try wp_auto)
      wp_apply Hcancel
      (try wp_auto)
      iapply HΦ
      iunfold kubeFull
      iunfold kubeCounts
      iunfold kubeSeen
      iframe Hlt Hrec Hsl
      isplitl [Hup Hmu Hdn Hmd Hrf]
      · iexists _; iframe
      iexists _, _, _; iframe
  subst He
  iunfold kubeSaw at Hsaw
  icases Hsaw with ⟨#Hs, -, #Hsn⟩
  ihave Hall' : k8s.listRespIs all σ kubePfx true (W64 0) (W64 0) kubePfx $$ [Hall]
  · iexact Hall
  icases (kubeList_all all σ) $$ Hall' with ⟨%Harev, %ps, Hps, #Hkvs⟩
  ihave %Hσ1 : ⌜1 ≤ σ.rev⌝ $$ []
  · iunfold mirSeen at Hs
    icases Hs with ⟨%h, -⟩
    ipureintro; exact h.2
  have Hσ2 : σ.rev < 2 ^ 63 := by have := Hσ.2; unfold kvRevFits at this; omega
  ihave %HA : ⌜(∀ x ∈ pfxView kubePfx σ, kubeKvOk x) ∧ kubeSum (pfxView kubePfx σ) ≤ 160⌝ $$ []
  · iunfold kubeSnap at Hsn
    icases Hsn with ⟨%es, %F, -, -, %h⟩
    ipureintro
    exact ⟨h.2.2.1.2, by rw [h.2.2.1.1]; exact h.2.2.2⟩
  generalize hA : pfxView kubePfx σ = A at *
  obtain ⟨hok, h160⟩ := HA
  have hpos : ∀ x ∈ A, 0 < kubeNum x.value := fun x hx => (hok x hx).num.2.2
  ihave %Hlen := BigSepL2.bigSepL2_length $$ Hkvs
  ihave %Hsll := ownSlice_len _ _ _ $$ Hps
  ipersist Hps
  (try wp_auto)
  -- their sum
  ihave IH : (∃ (j : w64) (k0 : Loc), "i" ∷ i_ptr ↦ j ∗ "kv" ∷ kv_ptr ↦ k0 ∗
      "sum" ∷ sum_ptr ↦ W64 (kubeSum (A.take (sint.nat j))) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z all.Kvs'.len⌝ : IProp GF) $$ [i kv sum]
  · iexists W64 0, _
    simp only [named]
    iframe
    ipureintro; word
  wp_for IH
  wp_if_destruct
  · (try wp_auto)
    have Hjl : sint.nat j < ps.length := by have := Hsll.1; word
    obtain ⟨p, hp⟩ : ∃ p, ps[sint.nat j]? = some p := ⟨_, List.getElem?_eq_getElem Hjl⟩
    obtain ⟨x, hx⟩ : ∃ x, A[sint.nat j]? = some x := ⟨_, List.getElem?_eq_getElem (by rw [← Hlen]; exact Hjl)⟩
    have Hbnd : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z all.Kvs'.len := ⟨Hj.1, by word⟩
    simp only [Hbnd, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index all.Kvs' (sint.Z j) ps DFrac.discard p Hj.1 $$ [Hps] as -
    · iframe #; ipureintro; exact hp
    ihave #Hkvi := BigSepL2.bigSepL2_lookup hp hx $$ Hkvs
    have hxo := (hok x (List.mem_of_getElem? hx)).num
    (try wp_auto)
    wp_apply (wp_kubeValue p (some x) hxo.1) $$ []
    · iapply kubernetes.kvOut_some; iframe #
    have hj1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
    have hsum : (W64 (kubeSum (A.take (sint.nat j))) : w64) + W64 (kubeN (some x) : Int) =
        W64 (kubeSum (A.take (sint.nat (j + W64 1)))) := by
      rw [hj1, kubeSum_take_succ A _ x hx, ← hxo.2.1]; word
    (try wp_auto)
    wp_for_post
    iframe
    iexists j + W64 1, p
    simp only [named]
    rw [hsum]
    iframe
    ipureintro; word
  have hjA : A.take (sint.nat j) = A := List.take_of_length_le (by have := Hsll.1; word)
  rw [hjA]
  imod (kubeInv_bounds γ γv A tl F0 n hF0) $$ [Hrec Hsl] with ⟨Hrec, Hsl, %hbd⟩
  · iframe Hrec Hsl; iframe #
  have hnn : 0 ≤ kubeSum A := by have := kubeSum_take_le A hpos 0; omega
  (try wp_auto)
  have hd1 : ¬ sint.Z (W64 (kubeSum A)) <
      sint.Z ((W64 (tl.1 : Int) : w64) - W64 (tl.2.2.1 : Int) - W64 (tl.2.2.2.1 : Int)) := by word
  have hd2 : ¬ sint.Z ((W64 (tl.1 : Int) : w64) + W64 (tl.2.1 : Int) - W64 (tl.2.2.1 : Int)) <
      sint.Z (W64 (kubeSum A)) := by word
  simp only [hd1, _root_.decide_false]
  (try wp_auto)
  simp only [hd2, _root_.decide_false]
  (try wp_auto)
  -- the Count, and the Get for its revision
  ihave #Hs' := Hs
  iunfold mirSeen at Hs'
  icases Hs' with ⟨-, #Hl1⟩
  ihave #Hau1 := kubeReadAu (Gg := hG.goose_globalGS) γ Γ.kv γh σ₀ σ.changes F0 $$ []
  · iframe #
  rw [method_unfold (t := go.GoType.PointerType go_etcd_io.etcd.client.v3.kubernetes.Client.ty) (m := go!"Count")]
  wp_call
  (try wp_auto)
  wp_apply (wp_Count (kubeVal kc cl) (kubeView Γ) ctx cd kubePfx _ (kubeSaw (Gg := hG.goose_globalGS) γ γh σ₀ σ.changes F0)
      (kubeView_kvField Γ) (kubeView_rangeLaw h_get Γ) (by decide)) $$ [$Hlt] as %cn %cerr ⟨Hlt, Hout⟩
  · iframe #
    imodintro
    simp only [kubeView]
    iapply BigAndL.bigAndL_singleton.2
    iright; iexact Hau1
  icases Hout with (⟨%He, %σc, #Hsawc, %Hσc⟩ | ⟨%He, -⟩)
  rotate_left
  · cases cerr with
    | nil => exact absurd rfl He.1
    | ok ei =>
      (try wp_auto)
      wp_apply Hcancel
      (try wp_auto)
      iapply HΦ
      iunfold kubeFull
      iunfold kubeCounts
      iunfold kubeSeen
      iframe Hlt Hrec Hsl
      isplitl [Hup Hmu Hdn Hmd Hrf]
      · iexists _; iframe
      iexists _, _, _; iframe
  subst He
  iunfold kubeSaw at Hsawc
  icases Hsawc with ⟨#Hsc, %hp1, -⟩
  ihave #Hs' := Hsc
  iunfold mirSeen at Hs'
  icases Hs' with ⟨-, #Hl2⟩
  ihave #Hau2 := kubeReadAu (Gg := hG.goose_globalGS) γ Γ.kv γh σ₀ σc.changes F0 $$ []
  · iframe #
  (try wp_auto)
  rw [method_unfold (t := go.GoType.PointerType go_etcd_io.etcd.client.v3.kubernetes.Client.ty) (m := go!"Get")]
  wp_call
  (try wp_auto)
  rw [show (zero_val go_etcd_io.etcd.client.v3.kubernetes.GetOptions) =
    go_etcd_io.etcd.client.v3.kubernetes.GetOptions.mk (W64 0) from rfl]
  wp_apply (wp_Get (kubeVal kc cl) (kubeView Γ) ctx cd kubePfx ⟨W64 0⟩
      (fun _ _ => kubeSaw (Gg := hG.goose_globalGS) γ γh σ₀ σc.changes F0)
      (kubeView_kvField Γ) (kubeView_rangeLaw h_get Γ) (show 0 ≤ sint.Z (W64 0) by decide) (by decide)) $$ [$Hlt]
    as %g %gerr ⟨Hlt, Hout⟩
  · iframe #
    iintro %_ %_
    imodintro
    imodintro
    simp only [kubeView]
    iapply BigAndL.bigAndL_singleton.2
    iright; iexact Hau2
  icases Hout with (⟨%He, %σg, #Hsawg, %Hσg, -⟩ | ⟨%He, -⟩)
  rotate_left
  · cases gerr with
    | nil => exact absurd rfl He
    | ok ei =>
      (try wp_auto)
      wp_apply Hcancel
      (try wp_auto)
      iapply HΦ
      iunfold kubeFull
      iunfold kubeCounts
      iunfold kubeSeen
      iframe Hlt Hrec Hsl
      isplitl [Hup Hmu Hdn Hmd Hrf]
      · iexists _; iframe
      iexists _, _, _; iframe
  subst He
  iunfold kubeSaw at Hsawg
  icases Hsawg with ⟨#Hsg, %hp2, -⟩
  (try wp_auto)
  wp_join iprop(∃ c : w64, structFieldRef client.kubeTally go!"counts" t ↦ c ∗ t_ptr ↦ t ∗ all_ptr ↦ all ∗ n_ptr ↦ cn)
    at next with [Hs3 t all n] as ⟨%c3', Hs3, t, all, n⟩
  · wp_if_destruct
    · have hge := Hif
      have hre : σg.rev = σ.rev := by
        have h1 := Hσg.1; have h2 := Hσg.2.2.1; unfold kvRevFits at h2
        rw [Harev, h1] at hge; word
      ihave %hst := kubeSeen_mid γh σ₀ σ σc σg hp1 hp2 hre $$ []
      · iframe #
      have hcn : cn = W64 (A.length : Int) := by
        have h := Hσc.2
        rw [hst, k8s.fromL_kp, scopeL_view, hA] at h; exact h
      have hcl : cn = all.Kvs'.len := by rw [hcn, ← Hlen]; have := Hsll.1; word
      (try wp_auto)
      simp only [hcl, _root_.decide_true, Bool.not_true]
      (try wp_auto)
      wp_join_done
    · wp_join_done
  wp_apply wp_pickInt as %x %Hx
  (try wp_auto)
  -- the pages
  obtain ⟨m, hm, hxm⟩ : ∃ m : Nat, (1 ≤ m ∧ m ≤ 5) ∧ (W64 1 : w64) + x = W64 (m : Int) := by
    refine ⟨1 + sint.nat x, ?_, ?_⟩
    · have h1 := Hx.1; have h2 := Hx.2.1 (by decide)
      have : sint.Z (W64 5) = 5 := by decide
      word
    · have h1 := Hx.1; have h2 := Hx.2.1 (by decide)
      have : sint.Z (W64 5) = 5 := by decide
      word
  rw [hxm]
  have hAl : A.length < 2 ^ 63 := by have := Hsll.1; have := Hsll.2; rw [← Hlen]; word
  have hallen : all.Kvs'.len = W64 (A.length : Int) := by rw [← Hlen]; have := Hsll.1; word
  ihave IH : (∃ (s : Nat) (nx : GoString) (c : w64), "seen" ∷ seen_ptr ↦ W64 (s : Int) ∗ "next" ∷ next_ptr ↦ nx ∗
      "Hs2" ∷ structFieldRef client.kubeTally go!"pages" t ↦ c ∗
      "%Hin" ∷ ⌜s ≤ A.length ∧ k8s.fromL σ.store kubePfx true (if nx = [] then kubePfx else nx) = A.drop s ∧
        nx.length ≤ opKeyMax ∧ (nx = [] ∨ kubePfx <+: nx)⌝ : IProp GF) $$ [seen next Hs2]
  · iexists 0, [], _
    simp only [named]
    iframe
    ipureintro
    refine ⟨Nat.zero_le _, ?_, by simp, by simp⟩
    simp only [↓reduceIte, k8s.fromL_kp, scopeL_view, hA, List.drop_zero]
  have hmin : (#(functions go.min [go.int, go.int]) : val) = min.impl go.int 2 :=
    FuncUnfold.func_unfold (f := go.min) (type_args := [go.int, go.int])
  wp_for IH
  obtain ⟨hs, hfr, hnl, hnp⟩ := Hin
  have hcond : sint.Z (W64 (s : Int)) < sint.Z all.Kvs'.len ↔ s < A.length := by
    have h1 : sint.Z (W64 (s : Int)) = s := by word
    have h2 : sint.Z (W64 (A.length : Int)) = A.length := by word
    rw [hallen, h1, h2]; omega
  wp_if_destruct
  rotate_left
  · -- all seen
    (try wp_auto)
    wp_apply Hcancel
    (try wp_auto)
    iapply HΦ
    iunfold kubeFull
    iunfold kubeCounts
    iunfold kubeSeen
    iframe Hlt Hrec Hsl
    isplitl [Hup Hmu Hdn Hmd Hrf]
    · iexists _; iframe
    iexists _, _, _; iframe
  have hsA : s < A.length := hcond.1 Hif
  (try wp_auto)
  rw [method_unfold (t := go.GoType.PointerType go_etcd_io.etcd.client.v3.kubernetes.Client.ty) (m := go!"List")]
  wp_call
  (try wp_auto)
  wp_apply (wp_List (kubeVal kc cl) (kubeView Γ) ctx cd kubePfx ⟨all.Revision', W64 (m : Int), nx⟩
      (fun _ => kubeSaw (Gg := hG.goose_globalGS) γ γh σ₀ [] F0) (kubeView_kvField Γ) (kubeView_rangeLaw h_get Γ) (by decide) hnl
      (show 0 ≤ sint.Z all.Revision' by rw [Harev]; word) (show 0 ≤ sint.Z (W64 (m : Int)) by word) hnp) $$ [$Hlt]
    as %pg %perr ⟨Hlt, Hout⟩
  · iframe #
    iintro %_
    imodintro
    imodintro
    simp only [kubeView]
    iapply BigAndL.bigAndL_singleton.2
    iright; iexact Hau
  icases Hout with (⟨%He, %σ', #Hsaw', %Hσ', Hpg⟩ | ⟨%He, -⟩)
  rotate_left
  · cases perr with
    | nil => exact absurd rfl He
    | ok ei =>
      (try wp_auto)
      wp_for_post
      (try wp_auto)
      wp_apply Hcancel
      (try wp_auto)
      iapply HΦ
      iunfold kubeFull
      iunfold kubeCounts
      iunfold kubeSeen
      iframe Hlt Hrec Hsl
      isplitl [Hup Hmu Hdn Hmd Hrf]
      · iexists _; iframe
      iexists _, _, _; iframe
  subst He
  iunfold kubeSaw at Hsaw'
  icases Hsaw' with ⟨#Hs', -, -⟩
  rw [Harev] at Hσ'
  isimp only [Harev] at Hpg
  icases (kubeList_page γh σ₀ σ σ' pg m s _ ⟨hm.1, by omega⟩ ⟨Hσ1, Hσ2⟩ Hσ'.1 (by rw [hA]; exact hfr)) $$ [Hpg]
    with ⟨%Hcnt, %ps2, Hps2, #Hkvs2⟩
  · iframe Hpg; iframe #
  rw [hA] at Hcnt
  isimp only [hA] at Hkvs2
  ihave %Hlen2 := BigSepL2.bigSepL2_length $$ Hkvs2
  ihave %Hsll2 := ownSlice_len _ _ _ $$ Hps2
  ipersist Hps2
  rw [List.length_take, List.length_drop] at Hlen2
  rw [List.length_drop] at Hcnt
  have hpl : pg.Kvs'.len = W64 ((min m (A.length - s) : Nat) : Int) := by rw [← Hlen2]; have := Hsll2.1; word
  have hleft : all.Kvs'.len - W64 (s : Int) = W64 ((A.length - s : Nat) : Int) := by rw [hallen]; word
  (try wp_auto)
  simp only [Hcnt, hleft, _root_.decide_true, Bool.not_true]
  (try wp_auto)
  simp only [hmin]
  (try wp_auto)
  have hmd : sint.Z (W64 (m : Int)) < sint.Z (W64 ((A.length - s : Nat) : Int)) ↔ m < A.length - s := by
    have h1 : sint.Z (W64 (m : Int)) = m := by word
    have h2 : sint.Z (W64 ((A.length - s : Nat) : Int)) = (A.length - s : Nat) := by word
    rw [h1, h2]; omega
  wp_join iprop(True) with [] as -
  · have hpe : pg.Kvs'.len = W64 ((m : Int)) := by
      rw [hpl, Nat.min_eq_left (Nat.le_of_lt (hmd.1 Hif))]
    simp only [hpe, _root_.decide_true, Bool.not_true]
    (try wp_auto)
    wp_join_done
    itrivial
  · have hpe : pg.Kvs'.len = W64 (((A.length - s : Nat) : Int)) := by
      rw [hpl, Nat.min_eq_right (Nat.le_of_not_lt fun h => Hif (hmd.2 h))]
    simp only [hpe, _root_.decide_true, Bool.not_true]
    (try wp_auto)
    wp_join_done
    itrivial
  (try wp_auto)
  have hmin1 : 1 ≤ min m (A.length - s) := by omega
  have hmin2 : min m (A.length - s) ≤ 5 := by omega
  ihave IH2 : (∃ (j : w64) (k0 : Loc), "i" ∷ i_ptr ↦ j ∗ "kv" ∷ kv_ptr ↦ k0 ∗
      "seen" ∷ seen_ptr ↦ W64 ((s + sint.nat j : Nat) : Int) ∗
      "next" ∷ next_ptr ↦ (if sint.nat j = 0 then nx else
        (((A.drop s)[sint.nat j - 1]?.map EtcdKv.key).getD []) ++ [W8 0]) ∗
      "%Hj2" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ (min m (A.length - s) : Nat)⌝ : IProp GF) $$ [i kv seen next]
  · iexists W64 0, _
    simp only [named]
    iframe
    ipureintro; word
  wp_for IH2
  have hpZ : sint.Z (W64 ((min m (A.length - s) : Nat) : Int)) = (min m (A.length - s) : Nat) := by word
  wp_if_destruct
  · -- one of the page's
    have hjm : sint.nat j < min m (A.length - s) := by rw [hpl, hpZ] at Hif; have := Hj2.1; word
    obtain ⟨p, hp⟩ : ∃ p, ps2[sint.nat j]? = some p := ⟨_, List.getElem?_eq_getElem (by rw [Hlen2]; exact hjm)⟩
    obtain ⟨y, hy⟩ : ∃ y, A[s + sint.nat j]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hyd : (A.drop s)[sint.nat j]? = some y := by rw [List.getElem?_drop]; exact hy
    have hyt : ((A.drop s).take m)[sint.nat j]? = some y := by rw [List.getElem?_take_of_lt (by omega)]; exact hyd
    obtain ⟨q, hq⟩ : ∃ q, ps[s + sint.nat j]? = some q := ⟨_, List.getElem?_eq_getElem (by rw [Hlen]; omega)⟩
    have hsj : sint.Z (W64 ((s + sint.nat j : Nat) : Int)) = (s + sint.nat j : Nat) := by word
    have hsjn : sint.nat (W64 ((s + sint.nat j : Nat) : Int)) = s + sint.nat j := by word
    have hAZ : sint.Z all.Kvs'.len = A.length := by rw [hallen]; word
    (try wp_auto)
    have Hbnd : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z pg.Kvs'.len := ⟨Hj2.1, Hif⟩
    have Hbnd2 : 0 ≤ sint.Z (W64 ((s + sint.nat j : Nat) : Int)) ∧
        sint.Z (W64 ((s + sint.nat j : Nat) : Int)) < sint.Z all.Kvs'.len := by rw [hsj, hAZ]; omega
    simp only [Hbnd, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index pg.Kvs' (sint.Z j) ps2 DFrac.discard p Hj2.1 $$ [Hps2] as -
    · iframe #; ipureintro; exact hp
    ihave #Hkp := BigSepL2.bigSepL2_lookup hp hyt $$ Hkvs2
    ihave #Hkq := BigSepL2.bigSepL2_lookup hq hy $$ Hkvs
    ihave #Hvp := kvValAt_of_kvIs p y $$ Hkp
    ihave #Hvq := kvValAt_of_kvIs q y $$ Hkq
    iunfold txn.kvIs at Hkp
    icases Hkp with ⟨%kp1, %vp1, #Hkp1, #Hkp2, -⟩
    iunfold txn.kvIs at Hkq
    icases Hkq with ⟨%kq1, %vq1, #Hkq1, #Hkq2, -⟩
    (try wp_auto)
    wp_apply wp_bytes_to_string kp1 y.key DFrac.discard $$ [Hkp2] as -
    · iframe #
    (try wp_auto)
    simp only [Hbnd2, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index all.Kvs' (sint.Z (W64 ((s + sint.nat j : Nat) : Int))) ps DFrac.discard q Hbnd2.1
      $$ [Hps] as -
    · iframe #; ipureintro
      exact (congrArg (ps[·]?) hsjn).trans hq
    (try wp_auto)
    wp_apply wp_bytes_to_string kq1 y.key DFrac.discard $$ [Hkq2] as -
    · iframe #
    (try wp_auto)
    wp_apply wp_mirrorOf p y $$ [Hvp]
    · iframe #
    (try wp_auto)
    simp only [Hbnd2, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index all.Kvs' (sint.Z (W64 ((s + sint.nat j : Nat) : Int))) ps DFrac.discard q Hbnd2.1
      $$ [Hps] as -
    · iframe #; ipureintro
      exact (congrArg (ps[·]?) hsjn).trans hq
    (try wp_auto)
    wp_apply wp_mirrorOf q y $$ [Hvq]
    · iframe #
    (try wp_auto)
    wp_apply wp_bytes_to_string kp1 y.key DFrac.discard $$ [Hkp2] as -
    · iframe #
    (try wp_auto)
    have hj1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
    wp_for_post
    iframe
    iexists j + W64 1, p
    simp only [named]
    rw [hj1, ite_eq_right (by omega), Nat.add_sub_cancel, hyd,
      show (W64 ((s + sint.nat j : Nat) : Int) : w64) + W64 1 = W64 ((s + (sint.nat j + 1) : Nat) : Int) by word]
    simp only [Option.map_some, Option.getD_some]
    iframe
    ipureintro; word
  -- after the page
  have hjn : sint.nat j = min m (A.length - s) := by rw [hpl, hpZ] at Hif; have := Hj2; word
  obtain ⟨y, hy⟩ : ∃ y, (A.drop s)[min m (A.length - s) - 1]? = some y :=
    ⟨_, List.getElem?_eq_getElem (by rw [List.length_drop]; omega)⟩
  have hyA : y ∈ A := List.mem_of_mem_drop (List.mem_of_getElem? hy)
  have hyp : kubePfx <+: y.key := by
    rw [← hA] at hyA; exact of_decide_eq_true (List.mem_filter.1 hyA).2
  rw [hjn, ite_eq_right (by omega), hy]
  simp only [Option.map_some, Option.getD_some]
  (try wp_auto)
  wp_for_post
  iframe
  iexists s + min m (A.length - s), y.key ++ [W8 0], _
  simp only [named]
  iframe
  ipureintro
  refine ⟨by omega, ?_, ?_, Or.inr (hyp.trans (List.prefix_append _ _))⟩
  · rw [ite_eq_right (by simp)]
    exact kubePage_next σ.store _ A s _ hfr (by omega) y hy
  · rw [List.length_append]
    have := (hok y hyA).1
    simp only [opKeyMax, List.length_cons, List.length_nil]; omega

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
