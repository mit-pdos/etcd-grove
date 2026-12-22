/-
Proof of `namingWrites.spec`.
Lean-first (no Rocq counterpart); #102 item 7.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingWrites
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingFinal
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingAdd
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingDel
public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.endpointManager__Update
public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.endpointManager__AddEndpoint
public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.endpointManager__DeleteEndpoint
public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.endpointManager__List
public import Spec.strconv.Itoa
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

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver naming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

set_option maxHeartbeats 3200000 in
theorem namingWrites.wp_proof
    (wp_namingAdd : namingAdd.spec (GF := GF) (hG := hG)) (wp_namingDel : namingDel.spec (GF := GF) (hG := hG))
    (wp_Update : naming.endpointManager.Update.spec (GF := GF) (hG := hG))
    (wp_AddEndpoint : naming.endpointManager.AddEndpoint.spec (GF := GF) (hG := hG))
    (wp_DeleteEndpoint : naming.endpointManager.DeleteEndpoint.spec (GF := GF) (hG := hG))
    (wp_List : naming.endpointManager.List.spec (GF := GF) (hG := hG))
    (wp_Itoa : strconv.Itoa.spec (GF := GF) (hG := hG))
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG)) :
    namingWrites.spec (GF := GF) (hG := hG) := by
  intro cl api m N γr γk hAs
  wp_start as ⟨Hlt, #Hem, #Hcli, #Henv, #Hlaw, Hsent⟩
  iunfold nmEnv at Henv
  icases Henv with ⟨%γ, %γh, %σ₀, %h0, #Hkv, #Hpfx, #Hnm, #Hl0⟩
  wp_auto
  wp_func_lits
  ipersist em
  irename «do» => Hdp
  irename list => Hlp
  ihave ⟨%fdo, Hdp, #Hdo⟩ : ∃ f : GoFunc, do_ptr ↦ f ∗ □ ∀ (sl osl : GoSlice) (d : NmId) (ops : List (NmId × Bool))
      (Φ : val → IProp GF), (⌜d ∉ ops.map Prod.fst ∧ ∀ e ∈ d.pre, e ∈ nmOks ops⌝ ∗ upsAt sl d.upMs ∗ levelTok 0 ∗
      ops_ptr ↦ osl ∗ nmOps osl N ops) -∗
      ▷ (∀ (ok : Bool) (osl' : GoSlice), (levelTok 0 ∗ ops_ptr ↦ osl' ∗ nmOps osl' N (ops ++ [(d, ok)])) -∗ Φ #ok) -∗
      WP (App (Val #f) (Val #sl)) {{ Φ }} $$ [Hdp]
  · iexists _
    iframe Hdp
    iintro !> %sl %osl %d %ops %Φ' ⟨%Hd, #Hups, Hlt, Hops, Hst⟩ HΦ
    wp_auto
    wp_apply wp_with_defer as %defer defer
    (try wp_auto)
    wp_apply wp_Background
    (try wp_auto)
    wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
      as %pctx %pcd %pcancel ⟨#Hpcancel, #Hpctx, #Hpce, -⟩
    (try wp_auto)
    iunfold nmOps at Hst
    icases Hst with ⟨%vs, Hosl, Hocap, #Hovs, Hsent1⟩
    imod (nm_send N γk γ γh σ₀ h0 ops d Hd.1 Hd.2) $$ Hpfx Hnm Hsent1 Hl0 with ⟨Hau, Hsent1⟩
    have htx := nmTxnOk d
    ihave #Hups' := Hups
    iunfold upsAt at Hups'
    icases Hups' with ⟨%uls, #Huls, #Huv⟩
    ihave %Hulen := BigSepL2.bigSepL2_length $$ Huv
    ihave %Hull := ownSlice_len $$ Huls
    ihave #Hnil := optsAt_nil (GF := GF)
    ipersist ups
    wp_join iprop(∃ e : GoInterface, err_ptr ↦ e ∗ levelTok 0 ∗ nmSent N (ops ++ [(d, decide (e = GoInterface.nil))]))
      at next with [err Hlt Hau Hsent1 ctx] as ⟨%e, err, Hlt, Hsent1⟩
    · rcases d.upMs_cases with hn | ⟨k, a, hu⟩ | ⟨k, hu⟩
      · have hl1 : ¬ sl.len = W64 1 := by intro h; apply hn; rw [← Hulen, Hull.1, h]; rfl
        simp only [hl1, decide_false, Bool.not_false]
        (try wp_auto)
        wp_apply (wp_Update m cl api go!"nm/svc" γk false pctx pcd sl d.upMs d.ops _ htx) $$ [Hlt Hau] as %e ⟨Hlt, Hout⟩
        · iframe Hlt Hau
          iframe #
        ihave Hsent1 := nmSent_out N d ops e $$ Hsent1 Hout
        (try wp_auto)
        wp_join_done
      · rw [hu] at Hulen htx ⊢
        obtain ⟨l, rfl⟩ := List.length_eq_one_iff.1 Hulen
        have hl1 : sl.len = W64 1 := by have := Hull.1; have := Hull.2; simp only [List.length_singleton] at *; word
        ihave #Hu := BigSepL2.bigSepL2_singleton.1 $$ Huv
        iunfold isUp at Hu
        icases Hu with ⟨%uosl, #Hu, -⟩
        iStructNamed Hu
        ihave #Hpu := Update
        iStructNamed Hpu
        simp only [hl1, decide_true, Bool.not_true]
        (try wp_auto)
        have hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := by rw [hl1]; decide
        simp only [hb0, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index sl (sint.Z (W64 0)) [l] DFrac.discard l hb0.1 $$ [Huls] as -
        · iframe #; ipureintro; rfl
        (try wp_auto)
        simp only [hb0, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index sl (sint.Z (W64 0)) [l] DFrac.discard l hb0.1 $$ [Huls] as -
        · iframe #; ipureintro; rfl
        (try wp_auto)
        simp only [hb0, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index sl (sint.Z (W64 0)) [l] DFrac.discard l hb0.1 $$ [Huls] as -
        · iframe #; ipureintro; rfl
        (try wp_auto)
        wp_apply (wp_AddEndpoint m cl api go!"nm/svc" γk false pctx pcd k a _ [] d.ops _ htx) $$ [Hlt Hau] as %e ⟨Hlt, Hout⟩
        · iframe Hlt Hau
          iframe #
        ihave Hsent1 := nmSent_out N d ops e $$ Hsent1 Hout
        (try wp_auto)
        wp_join_done
      · rw [hu] at Hulen htx ⊢
        obtain ⟨l, rfl⟩ := List.length_eq_one_iff.1 Hulen
        have hl1 : sl.len = W64 1 := by have := Hull.1; have := Hull.2; simp only [List.length_singleton] at *; word
        ihave #Hu := BigSepL2.bigSepL2_singleton.1 $$ Huv
        iunfold isUp at Hu
        icases Hu with ⟨%uosl, #Hu, -⟩
        iStructNamed Hu
        ihave #Hpu := Update
        iStructNamed Hpu
        simp only [hl1, decide_true, Bool.not_true]
        (try wp_auto)
        have hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := by rw [hl1]; decide
        simp only [hb0, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index sl (sint.Z (W64 0)) [l] DFrac.discard l hb0.1 $$ [Huls] as -
        · iframe #; ipureintro; rfl
        (try wp_auto)
        simp only [hb0, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index sl (sint.Z (W64 0)) [l] DFrac.discard l hb0.1 $$ [Huls] as -
        · iframe #; ipureintro; rfl
        (try wp_auto)
        wp_apply (wp_DeleteEndpoint m cl api go!"nm/svc" γk false pctx pcd k _ [] d.ops _ htx) $$ [Hlt Hau] as %e ⟨Hlt, Hout⟩
        · iframe Hlt Hau
          iframe #
        ihave Hsent1 := nmSent_out N d ops e $$ Hsent1 Hout
        (try wp_auto)
        wp_join_done
    rcases e with _ | ie
    all_goals
      simp only [reduceCtorEq, decide_true, decide_false]
      wp_apply wp_slice_literal (V := client.namingOp)
      isplitr
      · ipureintro; rfl
      iintro %l1 ⟨Hl1, -⟩
      (try wp_auto)
      wp_apply wp_slice_append $$ [$Hosl $Hocap $Hl1] as %osl' ⟨Hosl, Hocap, -⟩
      (try wp_auto)
      wp_apply Hpcancel
      (try wp_auto)
      iapply HΦ
      iframe Hlt Hops
      iunfold nmOps
      iexists _
      iframe Hosl Hocap Hsent1
      iintro !>
      iapply BigSepL2.bigSepL2_snoc.2
      iframe Hovs
      isplitl
      · iexact Hups
      · ipureintro; rfl
  ihave ⟨%flist, Hlp, #Hlist⟩ : ∃ f : GoFunc, list_ptr ↦ f ∗ □ ∀ (lsl osl : GoSlice) (ops : List (NmId × Bool)) (Φ : val → IProp GF),
      (⌜NmId.last ∉ ops.map Prod.fst⌝ ∗ levelTok 0 ∗ nmOps osl N ops ∗ lists_ptr ↦ lsl ∗ nmLists lsl γk) -∗
      ▷ (∀ lsl' : GoSlice, (levelTok 0 ∗ nmOps osl N ops ∗ lists_ptr ↦ lsl' ∗ nmLists lsl' γk) -∗ Φ #()) -∗
      WP (App (Val #f) (Val #())) {{ Φ }} $$ [Hlp]
  · iexists _
    iframe Hlp
    iintro !> %lsl %osl %ops %Φ' ⟨%hnl, Hlt, Hops, Hlists, Hls⟩ HΦ
    wp_auto
    wp_apply wp_with_defer as %defer defer
    (try wp_auto)
    wp_apply wp_Background
    (try wp_auto)
    wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
      as %pctx %pcd %pcancel ⟨#Hpcancel, #Hpctx, #Hpce, -⟩
    (try wp_auto)
    wp_apply (wp_List m cl api go!"nm/svc" γk false pctx pcd nmSizeOk) $$ [Hlt] as %mref %e ⟨Hlt, Hout⟩
    · iframe Hlt
      iframe #
    (try wp_auto)
    icases Hout with (⟨%he, %σ, #Hp, %hσ, Hm⟩ | ⟨%he, -⟩)
    · subst he
      iunfold nmOps at Hops
      icases Hops with ⟨%vs, Hosl, Hocap, #Hovs, Hsent⟩
      imod (nm_now N γk γ γh σ₀ h0 γr [σ] ops) $$ Hpfx Hnm Hkv [Hp] Hsent with ⟨Hsent, %σn, %is, %hnow⟩
      · iintro !>
        iapply BigSepL.bigSepL_singleton.2
        iexact Hp
      have hout := hnow.1.noLast (hnow.2 σ (by simp)) hnl
      (try wp_auto)
      iunfold nmLists at Hls
      icases Hls with ⟨%ms, %σs, Hsl, Hcap, Hmσ⟩
      wp_apply wp_slice_literal (V := Loc)
      isplitr
      · ipureintro; rfl
      iintro %l1 ⟨Hl1, -⟩
      (try wp_auto)
      wp_apply wp_slice_append $$ [$Hsl $Hcap $Hl1] as %lsl' ⟨Hsl, Hcap, -⟩
      (try wp_auto)
      wp_apply Hpcancel
      (try wp_auto)
      iapply HΦ
      iframe Hlt Hlists
      isplitl [Hosl Hocap Hsent]
      · iunfold nmOps
        iexists _
        iframe Hosl Hocap Hovs Hsent
      iunfold nmLists
      iexists _, (σs ++ [σ])
      iframe Hsl Hcap
      iapply BigSepL2.bigSepL2_snoc.2
      iframe Hmσ Hm Hp
      ipureintro; exact hout
    · rcases e with ie | _
      rotate_left
      · exact absurd rfl he
      (try wp_auto)
      wp_apply Hpcancel
      (try wp_auto)
      iapply HΦ
      iframe
  imod nmOps_nil N $$ Hsent with Hsent
  ihave HI : (∃ (i : w64) (osl lsl : GoSlice) (ops : List (NmId × Bool)),
      "i" ∷ i_ptr ↦ i ∗ "ops" ∷ ops_ptr ↦ osl ∗ "lists" ∷ lists_ptr ↦ lsl ∗ "Hlt" ∷ levelTok 0 ∗
      "Hops" ∷ nmOps osl N ops ∗ "Hls" ∷ nmLists lsl γk ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ 20 ∧ nmBefore ops (sint.nat i)⌝ : IProp GF)
    $$ [i ops lists Hlt Hsent]
  · iexists (W64 0), slice.nil, slice.nil, []
    iframe i ops lists Hlt Hsent
    isplitr
    · iapply nmLists_nil
    ipureintro
    exact ⟨by decide, by decide, fun o ho => by simp at ho⟩
  ipersist Hdp
  ipersist Hlp
  simp only [← recv_eq_func_mk]
  wp_for HI
  by_cases hlt : sint.Z i < sint.Z (W64 20)
  · simp only [hlt, _root_.decide_true, ↓reduceIte]
    have hlt' : sint.nat i < 20 := by word
    obtain ⟨ix, hix⟩ : ∃ ix : Fin 20, ix.val = sint.nat i := ⟨⟨sint.nat i, hlt'⟩, rfl⟩
    have hiw : W64 (ix.val : Int) = i := by rw [hix]; word
    have hta : go!"a" ++ fmtInt i (W64 10) = NmAd.str (.a ix) := by rw [NmAd.str, hiw]
    have htb : go!"b" ++ fmtInt i (W64 10) = NmAd.str (.b ix) := by rw [NmAd.str, hiw]
    have hb := Hi.2.2
    have hi1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
    (try wp_auto)
    wp_apply (wp_Itoa i) as %s1 %hs1
    subst hs1
    (try wp_auto)
    wp_apply (wp_Itoa i) as %s1 %hs1
    subst hs1
    (try wp_auto)
    simp only [hta, htb]
    wp_apply (wp_namingAdd (NmAd.a ix).str) as %p1 #Hp1
    wp_apply wp_slice_literal (V := Loc)
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    imod ownSlice_persist $$ Hsl1 with #Hsl1
    (try wp_auto)
    wp_apply Hdo $$ %_ %_ %(NmId.add ix) %(ops) [Hlt ops Hops] as %ok1 %osl1 ⟨Hlt, ops, Hops⟩
    · iframe Hlt ops Hops
      isplitr
      · ipureintro
        exact ⟨hb.fresh (by simp [NmId.round, hix]), by simp [NmId.pre]⟩
      · rw [show (NmId.add ix).upMs = [⟨W8 0, nmDir ++ NmAd.str (.a ix), NmAd.str (.a ix), []⟩] from rfl]; iapply upsAt_one $$ Hsl1 Hp1
    have hb1 : ∀ ok, nmBefore (ops ++ [(NmId.add ix, ok)]) (sint.nat i + 1) :=
      fun ok => (hb.mono (by omega)).snoc (by simp [NmId.round, hix])
    have hb2 : ∀ ok, nmBefore ((ops ++ [(NmId.add ix, true)]) ++ [(NmId.repl ix, ok)]) (sint.nat i + 1) :=
      fun ok => (hb1 true).snoc (by simp [NmId.round, hix])
    have hb3 : ∀ ok, nmBefore (((ops ++ [(NmId.add ix, true)]) ++ [(NmId.repl ix, true)]) ++ [(NmId.del ix, ok)])
        (sint.nat i + 1) := fun ok => (hb2 true).snoc (by simp [NmId.round, hix])
    have hf2 : NmId.repl ix ∉ (ops ++ [(NmId.add ix, true)]).map Prod.fst := by
      have := hb.fresh (d := .repl ix) (by simp [NmId.round, hix])
      simpa using this
    have hf3 : NmId.del ix ∉ ((ops ++ [(NmId.add ix, true)]) ++ [(NmId.repl ix, true)]).map Prod.fst := by
      have := hb.fresh (d := .del ix) (by simp [NmId.round, hix])
      simpa using this
    rcases ok1 with _ | _
    · (try wp_auto)
      wp_for_post
      iframe HΦ «$res0» «$res1»
      iexists _, _, _, (ops ++ [(NmId.add ix, false)])
      iframe i ops lists Hlt Hops Hls
      ipureintro
      exact ⟨by word, by word, hi1 ▸ hb1 false⟩
    (try wp_auto)
    wp_apply Hlist $$ %_ %_ %(ops ++ [(NmId.add ix, true)]) [Hlt Hops lists Hls] as %lsl' ⟨Hlt, Hops, lists, Hls⟩
    · iframe
      ipureintro
      exact (hb1 true).fresh (d := .last) (by simp only [NmId.round]; omega)
    (try wp_auto)
    wp_apply (wp_namingDel (NmAd.a ix).str) as %p1 #Hp1
    wp_apply (wp_namingAdd (NmAd.b ix).str) as %p2 #Hp2
    wp_apply wp_slice_literal (V := Loc)
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    have h2 : ([p1, zero_val Loc].set (sint.nat (W64 (0 + 1))) p2) = [p1, p2] := by
      rw [show sint.nat (W64 (0 + 1)) = 1 from by decide]; rfl
    simp only [h2]
    imod ownSlice_persist $$ Hsl1 with #Hsl1
    (try wp_auto)
    wp_apply Hdo $$ %_ %_ %(NmId.repl ix) %(ops ++ [(NmId.add ix, true)]) [Hlt ops Hops] as %ok2 %osl2 ⟨Hlt, ops, Hops⟩
    · iframe Hlt ops Hops
      isplitr
      · ipureintro
        exact ⟨hf2, by simp [NmId.pre, mem_nmOks]⟩
      · rw [show (NmId.repl ix).upMs = [⟨W8 1, nmDir ++ NmAd.str (.a ix), [], []⟩,
          ⟨W8 0, nmDir ++ NmAd.str (.b ix), NmAd.str (.b ix), []⟩] from rfl]; iapply upsAt_two $$ Hsl1 Hp1 Hp2
    rcases ok2 with _ | _
    · (try wp_auto)
      wp_for_post
      iframe HΦ «$res0» «$res1»
      iexists _, _, _, (ops ++ [(NmId.add ix, true)] ++ [(NmId.repl ix, false)])
      iframe i ops lists Hlt Hops Hls
      ipureintro
      exact ⟨by word, by word, hi1 ▸ hb2 false⟩
    (try wp_auto)
    wp_apply Hlist $$ %_ %_ %(ops ++ [(NmId.add ix, true)] ++ [(NmId.repl ix, true)]) [Hlt Hops lists Hls] as %lsl' ⟨Hlt, Hops, lists, Hls⟩
    · iframe
      ipureintro
      exact (hb2 true).fresh (d := .last) (by simp only [NmId.round]; omega)
    (try wp_auto)
    by_cases hev : BitVec.srem i (W64 2) = W64 0
    · simp only [hev, _root_.decide_true]
      (try wp_auto)
      wp_apply (wp_namingDel (NmAd.b ix).str) as %p1 #Hp1
      wp_apply wp_slice_literal (V := Loc)
      isplitr
      · ipureintro; rfl
      iintro %sl1 ⟨Hsl1, -⟩
      imod ownSlice_persist $$ Hsl1 with #Hsl1
      (try wp_auto)
      wp_apply Hdo $$ %_ %_ %(NmId.del ix) %(ops ++ [(NmId.add ix, true)] ++ [(NmId.repl ix, true)]) [Hlt ops Hops] as %ok3 %osl3 ⟨Hlt, ops, Hops⟩
      · iframe Hlt ops Hops
        isplitr
        · ipureintro
          exact ⟨hf3, by simp [NmId.pre, mem_nmOks]⟩
        · rw [show (NmId.del ix).upMs = [⟨W8 1, nmDir ++ NmAd.str (.b ix), [], []⟩] from rfl]; iapply upsAt_one $$ Hsl1 Hp1
      rcases ok3 with _ | _
      · (try wp_auto)
        wp_for_post
        iframe HΦ «$res0» «$res1»
        iexists _, _, _, ((ops ++ [(NmId.add ix, true)] ++ [(NmId.repl ix, true)]) ++ [(NmId.del ix, false)])
        iframe i ops lists Hlt Hops Hls
        ipureintro
        exact ⟨by word, by word, hi1 ▸ hb3 false⟩
      (try wp_auto)
      wp_apply Hlist $$ %_ %_ %((ops ++ [(NmId.add ix, true)] ++ [(NmId.repl ix, true)]) ++ [(NmId.del ix, true)]) [Hlt Hops lists Hls] as %lsl'' ⟨Hlt, Hops, lists, Hls⟩
      · iframe
        ipureintro
        exact (hb3 true).fresh (d := .last) (by simp only [NmId.round]; omega)
      (try wp_auto)
      wp_for_post
      iframe HΦ «$res0» «$res1»
      iexists _, _, _, ((ops ++ [(NmId.add ix, true)] ++ [(NmId.repl ix, true)]) ++ [(NmId.del ix, true)])
      iframe i ops lists Hlt Hops Hls
      ipureintro
      exact ⟨by word, by word, hi1 ▸ hb3 true⟩
    · simp only [hev, _root_.decide_false]
      (try wp_auto)
      wp_for_post
      iframe HΦ «$res0» «$res1»
      iexists _, _, _, (ops ++ [(NmId.add ix, true)] ++ [(NmId.repl ix, true)])
      iframe i ops lists Hlt Hops Hls
      ipureintro
      exact ⟨by word, by word, hi1 ▸ hb2 true⟩
  · simp only [hlt, _root_.decide_false, if_decide_bool_eq_true, if_decide_bool_eq_false, Bool.false_eq_true, ↓reduceIte, false_neq_true, true_neq_false, _root_.decide_true, _root_.decide_false]
    (try wp_auto)
    wp_apply (wp_namingAdd go!"last") as %p1 #Hp1
    wp_apply wp_slice_literal (V := Loc)
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    imod ownSlice_persist $$ Hsl1 with #Hsl1
    (try wp_auto)
    wp_apply Hdo $$ %_ %_ %(NmId.last) %(ops) [Hlt ops Hops] as %ok1 %osl1 ⟨Hlt, ops, Hops⟩
    · iframe Hlt ops Hops
      isplitr
      · ipureintro
        exact ⟨Hi.2.2.fresh (by simp only [NmId.round]; word), by simp [NmId.pre]⟩
      · rw [show (NmId.last).upMs = [⟨W8 0, nmDir ++ go!"last", go!"last", []⟩] from rfl]; iapply upsAt_one $$ Hsl1 Hp1
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iexists ops, ok1
    iframe

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
