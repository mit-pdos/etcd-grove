/-
Proof of `Spec/go_etcd_io/etcd/client/v3/naming/endpoints/endpointManager__Update.lean` (#102 item 7, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.endpointManager__Update
public import Spec.encoding.json.MarshalUpdatePtr
public import Spec.go_etcd_io.etcd.client.v3.OpPut
public import Spec.go_etcd_io.etcd.client.v3.OpDelete
public import Spec.go_etcd_io.etcd.client.v3.kv__Txn
public import Spec.go_etcd_io.etcd.client.v3.txn__Then
public import Spec.go_etcd_io.etcd.client.v3.txn__Commit
public import Proof.go_etcd_io.etcd.client.v3.namespace.KVViewRaw
public import Perennial.Spec.strings.HasPrefix

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace naming

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.client.v3.naming go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.endpoints.Assumptions]

/-- What the loop's `append` adds for the update `u`. -/
theorem opListAtC_snoc (vs : List go_etcd_io.etcd.client.v3.Op) (us : List UpM)
    (v : go_etcd_io.etcd.client.v3.Op) (u : UpM) (h : u.opM.t ≠ W64 4) :
    opListAtC (GF := GF) false vs (us.map fun u => .leaf u.opM) ∗ opFullAt v u.opM ⊢
      opListAtC false (vs ++ [v]) ((us ++ [u]).map fun u => .leaf u.opM) := by
  rw [List.map_append]
  iintro ⟨H1, H2⟩
  iapply opListAtC_append
  iframe H1
  simp only [List.map_cons, List.map_nil, opListAtC]
  isplitl
  · iapply opTAtC_leaf
    iframe H2
    ipureintro; exact h
  · itrivial

theorem endpointManager.Update.wp_proof (wp_Marshal : encoding.json.MarshalUpdatePtr.spec (GF := GF) (hG := hG))
    (wp_HasPrefix : _root_.Perennial.strings.HasPrefix.spec (GF := GF) (hG := hG))
    (wp_OpPut : EtcdGrove.OpPut.spec (GF := GF) (hG := hG))
    (wp_OpDelete : EtcdGrove.OpDelete.spec (GF := GF) (hG := hG))
    (wp_Txn : EtcdGrove.kv.Txn.spec (GF := GF) (hG := hG))
    (wp_Then : EtcdGrove.txn.Then.spec (GF := GF) (hG := hG))
    (wp_Commit : EtcdGrove.txn.Commit.spec (GF := GF) (hG := hG)) :
    endpointManager.Update.spec (GF := GF) (hG := hG) := by
  intro m cl api target γ dup ci cd sl us ops Q hok
  obtain ⟨hus, hops, hdepth, hnest, hro, hplain, hsz⟩ := hok
  wp_start as ⟨Hlt, #Hm, #Hcli, #Hctx, #Hce, #Hups, HAU⟩
  ihave #Hcv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  iunfold isEM at Hm
  icases Hm with ⟨#Hmc, #Hmt⟩
  iunfold namingCli at Hcli
  icases Hcli with ⟨#Hkvf, #Hkv⟩
  iunfold upsAt at Hups
  icases Hups with ⟨%ls, #Hls, #Hus⟩
  ihave %Hl := ownSlice_len $$ Hls
  ihave %Hlu := BigSepL2.bigSepL2_length $$ Hus
  wp_auto
  wp_apply wp_slice_make3 (V := go_etcd_io.etcd.client.v3.Op) (W64 0) sl.len ⟨by word, by word⟩
    as %o0 ⟨Ho, Hocap, -⟩
  rw [List.replicate_zero]
  (try wp_auto)
  ihave HI : (∃ (j : w64) (l1 : Loc) (e1 : GoInterface) (os : GoSlice) (vs : List go_etcd_io.etcd.client.v3.Op),
      "i" ∷ i_ptr ↦ j ∗ "update" ∷ update_ptr ↦ l1 ∗ "err" ∷ err_ptr ↦ e1 ∗ "ops" ∷ ops_ptr ↦ os ∗
      "Hos" ∷ os ↦* vs ∗ "Hoscap" ∷ ownSliceCap go_etcd_io.etcd.client.v3.Op os (DFrac.own 1) ∗
      "#Hel" ∷ opListAtC false vs ((us.take (sint.nat j)).map fun u => .leaf u.opM) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len⌝ : IProp GF)
    $$ [i update err ops Ho Hocap]
  · iexists W64 0, _, _, o0, []
    iframe
    isplitl
    · rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.map_nil]
      simp only [opListAtC]; itrivial
    · ipureintro; exact ⟨by word, by word⟩
  wp_for HI
  by_cases Hif : sint.Z j < sint.Z sl.len
  · (try simp only [decide_eq_true Hif]); wp_pures; cleanup_bool_decide
    (try wp_auto); cleanup_bool_decide
    obtain ⟨l, hl⟩ : ∃ l, ls[sint.nat j]? = some l := ⟨_, List.getElem?_eq_getElem (by rw [Hl.1]; word)⟩
    obtain ⟨u, hu⟩ : ∃ u, us[sint.nat j]? = some u :=
      ⟨_, List.getElem?_eq_getElem (by rw [← Hlu, Hl.1]; word)⟩
    ihave #Hu : isUp l u $$ []
    · iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ l u => isUp (GF := GF) l u) hl hu) $$ Hus
    obtain ⟨hpfx, huop⟩ := hus u (List.mem_of_getElem? hu)
    have hut : u.opM.t ≠ W64 4 :=
      txnOps_leaf (us.map UpM.opM) ops (by rw [List.map_map]; exact hops) _
        (List.mem_map_of_mem (List.mem_of_getElem? hu))
    have htk : us.take (sint.nat (j + W64 1)) = us.take (sint.nat j) ++ [u] := by
      rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one, hu]; rfl
    iunfold isUp at Hu
    icases Hu with ⟨%osl, #Hul, #Hopts⟩
    rw [if_pos (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len from ⟨Hj.1, Hif⟩)]
    wp_apply wp_load_slice_index sl (sint.Z j) ls DFrac.discard l Hj.1 $$ [Hls] as -
    · iframe #; ipureintro; exact hl
    iunfold UpM.val at Hul
    iStructNamed Hul
    iStructNamed Update
    iStructNamed Endpoint
    (try wp_auto)
    wp_apply wp_HasPrefix
    simp only [decide_eq_true hpfx]
    (try wp_auto)
    rcases huop with ⟨hop, hnp⟩ | ⟨hop, hnp⟩
    · -- a registration: a put of the endpoint's JSON
      rw [hop]
      (try wp_auto)
      wp_apply (wp_Marshal _ (DFrac.own 1) { Op' := W8 0, Addr' := u.addr, Metadata' := GoInterface.nil } rfl) $$ [«$r0»] as %vsl ⟨Hv, -, -⟩
      · iexact «$r0»
      (try wp_auto)
      wp_apply wp_bytes_to_string $$ [Hv] as Hv
      · iframe Hv
      (try wp_auto)
      wp_apply (wp_OpPut u.key _ osl u.gs) as %v #Hv'
      · iframe #; ipureintro; exact hnp
      wp_apply wp_slice_literal (l := [v])
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hl1, _⟩
      wp_apply wp_slice_append $$ [$Hos $Hoscap $Hl1] as %os' ⟨Hos, Hoscap, -⟩
      wp_for_post
      iframe
      iexists j + W64 1, _, _, os', vs ++ [v]
      iframe
      isplitl
      · rw [htk]
        iapply opListAtC_snoc _ _ _ _ hut
        iframe #
        rw [UpM.opM, if_pos hop]
        iexact Hv'
      · ipureintro; word
    · -- a deletion
      rw [hop]
      (try wp_auto)
      wp_apply (wp_OpDelete u.key osl u.gs) as %v #Hv'
      · iframe #; ipureintro; exact hnp
      wp_apply wp_slice_literal (l := [v])
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hl1, _⟩
      wp_apply wp_slice_append $$ [$Hos $Hoscap $Hl1] as %os' ⟨Hos, Hoscap, -⟩
      wp_for_post
      iframe
      iexists j + W64 1, _, _, os', vs ++ [v]
      iframe
      isplitl
      · rw [htk]
        iapply opListAtC_snoc _ _ _ _ hut
        iframe #
        rw [UpM.opM, if_neg (by rw [hop]; decide)]
        iexact Hv'
      · ipureintro; word
  · (try simp only [decide_eq_false Hif, Bool.false_eq_true, ↓reduceIte]); wp_pures
    cleanup_bool_decide; (try wp_auto); cleanup_bool_decide
    have hall : us.take (sint.nat j) = us := List.take_of_length_le (by rw [← Hlu, Hl.1]; word)
    rw [hall]
    ipersist Hos
    ihave #Hts := opsTAt_of_list _ _ _ $$ [$Hos $Hel]
    ihave ⟨%addrs, #Hko⟩ := isKvW_obj api γ none dup $$ [Hkv]
    · iapply client.isKv_W; iexact Hkv
    (try wp_auto)
    wp_apply (wp_Txn api addrs ci cd) as %tv ⟨%tp, %Htv, Hobj, #Hkt⟩
    · iframe #
    subst Htv
    (try wp_auto)
    wp_apply (wp_Then tp addrs ci cd TxnBuild.empty os _ ops) $$ [Hobj] as Hobj
    · iframe #
      iframe Hobj
      ipureintro
      exact ⟨hops, rfl, rfl⟩
    ihave Hobj : txnObjAt (GF := GF) tp addrs ci cd ⟨opsTxn ops, false, true, false⟩ $$ [Hobj]
    · iExactEq Hobj
      simp [TxnModel.empty, opsTxn, TxnBuild.empty]
    (try wp_auto)
    ihave #HkvW := client.isKv_W api γ none dup $$ Hkv
    wp_apply (wp_Commit tp addrs api γ none dup ci cd ⟨opsTxn ops, false, true, false⟩ Q) $$
        [Hlt Hobj HAU]
      as %resp %cerr ⟨Hlt, Hout⟩
    · iframe Hlt Hobj
      iframe #
      isplitl []
      · ipureintro; exact ⟨hdepth, fun _ => ⟨hnest, fun h => by rw [hro] at h; cases h⟩⟩
      isplitl []
      · ipureintro; exact fun _ => KVOp.inWO_none _
      isplitl [HAU]
      · iunfold upsAU at HAU
        iright
        cases dup
        · simp only [intuitionisticallyIf, Bool.false_eq_true, ↓reduceIte]
          iright; iright; ileft
          iframe HAU
          ipureintro; exact ⟨hro, hplain⟩
        · simp only [intuitionisticallyIf, ↓reduceIte]
          icases HAU with #HAU
          imodintro
          iright; iright; ileft
          iframe HAU
          ipureintro; exact ⟨hro, hplain⟩
      ipureintro; exact hsz
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iunfold upsOut
    icases Hout with (⟨%Herr, %mr, %σ, -, HQ, %Hσ, -⟩ | ⟨%Herr, #Hke, -⟩)
    · obtain ⟨-, -, -, -, hlog, -, hnr, -, -⟩ := Hσ
      simp only [hro, Bool.false_eq_true, ↓reduceIte]
      ileft
      isplitr
      · ipureintro; exact Herr
      iexists σ
      iframe HQ
      ipureintro; exact ⟨hnr, hlog⟩
    · iright
      iframe Hke
      ipureintro; exact Herr.1

end proof

end naming
end EtcdGrove
end Perennial
