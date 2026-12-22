/-
Ported from dsverify-lab examples/paxos/proof/Paxos/Proof/DeployProof.lean (lab master 7a84fb35; notes/dsv-paxos.md).

The deployment's proofs (`netcluster.go`): `RunServer`, `NewNetCluster`, `NetCluster.Propose`,
from the transport's specs (`Net.lean`) and the agents' (`Agents.lean`), taken as hypotheses.

Internal: `agentAddrs`, `acceptorIds`, `learnerIds`, the ids, `decision`, `runLearner`,
`announce`, and the paxos package's initialization.
-/
module

public import Paxos.Proof.github_com.xiang90.paxos.Deploy

@[expose] public section

variable [Perennial.github_com.xiang90.paxos.PaxosNs]

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net

namespace github_com.xiang90.paxos

attribute [local instance] GooseGlobalGS.gooseInvGS

set_option linter.unusedSectionVars false

/-! ## Pure facts about the ids -/

section pure
variable {addrs : List GoString}

theorem box_ids (c : w64) (hc : uint.nat c < nC) :
    W64 3001 + c ∉ accIds ∧ W64 3001 + c ∉ propIds ∧ W64 3001 + c ∉ lrnIds ∧
      W64 3001 + c ∈ boxIds ∧ W64 3001 + c ∈ clientIds c := by
  have hb := box_id_mem c hc
  exact ⟨box_not_acc hb, box_not_prop hb, box_not_lrn hb, hb, by simp [clientIds]⟩

theorem prop_ids (c : w64) (hc : uint.nat c < nC) :
    W64 1001 + c ∈ propIds ∧ W64 1001 + c ∈ clientIds c :=
  ⟨prop_id_mem c hc, by simp [clientIds]⟩

theorem accIds_take_succ (i : w64) (h1 : 1 ≤ uint.nat i) (h2 : uint.nat i ≤ nA) :
    accIds.take (uint.nat i - 1) ++ [i] = accIds.take (uint.nat (i + W64 1) - 1) := by
  have hnA := nA_bounds
  rw [show uint.nat (i + W64 1) - 1 = (uint.nat i - 1) + 1 by word]
  unfold accIds
  rw [idRange_take _ _ _ (by omega), idRange_take _ _ _ (by omega), idRange_succ,
    show 1 + (uint.nat i - 1) = uint.nat i by omega, w64_to_nat_id]

theorem lrnIds_take_succ (j : w64) (h : uint.nat j < nL) :
    lrnIds.take (uint.nat j) ++ [W64 2001 + j] = lrnIds.take (uint.nat (j + W64 1)) := by
  have hnL := nL_bound
  rw [show uint.nat (j + W64 1) = uint.nat j + 1 by word]
  unfold lrnIds
  rw [idRange_take _ _ _ (by omega), idRange_take _ _ _ (by omega), idRange_succ,
    show (W64 ((2001 + uint.nat j : Nat) : Int) : w64) = W64 2001 + j by word]

theorem getD_mem {k : Nat} (h : k < addrs.length) : addrs.getD k [] ∈ addrs := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem accM_step (i : w64) (a : GoString) (h1 : 1 ≤ uint.nat i) (hn : uint.nat i ≤ nA)
    (ha : addrs[uint.nat i - 1]? = some a) :
    <[i := a]> (accM addrs (uint.nat i - 1)) = accM addrs (uint.nat (i + W64 1) - 1) := by
  have hnA := nA_bounds
  rw [show uint.nat (i + W64 1) - 1 = (uint.nat i - 1) + 1 by word]
  simp only [accM]
  rw [show uint.nat i - 1 + 1 = uint.nat i by omega, w64_to_nat_id,
    show addrs.getD (uint.nat i - 1) [] = a by simp [List.getD_eq_getElem?_getD, ha]]

theorem lrnM_step (j : w64) (h : uint.nat j < nL) :
    <[W64 2001 + j := addrs.getD (nA + uint.nat j) []]> (lrnM addrs (uint.nat j)) =
      lrnM addrs (uint.nat (j + W64 1)) := by
  have hnL := nL_bound
  rw [show uint.nat (j + W64 1) = uint.nat j + 1 by word]
  simp only [lrnM]
  rw [show (W64 (2001 + ((uint.nat j : Nat) : Int)) : w64) = W64 2001 + j by word]

theorem cliM_step (c : w64) (h : uint.nat c < nC) :
    <[W64 3001 + c := addrs.getD (nA + nL + uint.nat c) []]>
      (<[W64 1001 + c := addrs.getD (nA + nL + uint.nat c) []]> (cliM addrs (uint.nat c))) =
      cliM addrs (uint.nat (c + W64 1)) := by
  have hnC := nC_bounds
  rw [show uint.nat (c + W64 1) = uint.nat c + 1 by word]
  simp only [cliM]
  rw [show (W64 (3001 + ((uint.nat c : Nat) : Int)) : w64) = W64 3001 + c by word,
    show (W64 (1001 + ((uint.nat c : Nat) : Int)) : w64) = W64 1001 + c by word]

/-- Every value of `m` is one of the node addresses. -/
def MapIn (addrs : List GoString) (m : GMap w64 GoString) : Prop :=
  ∀ k a, m !! k = some a → a ∈ addrs

theorem mapIn_empty : MapIn addrs ∅ := by
  intro k a h; simp at h

theorem mapIn_insert {m : GMap w64 GoString} (hm : MapIn addrs m) (i : w64) {x : GoString}
    (hx : x ∈ addrs) : MapIn addrs (<[i := x]> m) := by
  intro k a h
  rw [GMap.lookup_insert_Some] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, h⟩
  · exact hx
  · exact hm k a h

theorem accM_in (hal : addrs.length = nA + nL + nC) : ∀ n, n ≤ nA → MapIn addrs (accM addrs n)
  | 0, _ => mapIn_empty
  | n + 1, h => mapIn_insert (accM_in hal n (by omega)) _ (getD_mem (by omega))

theorem lrnM_in (hal : addrs.length = nA + nL + nC) : ∀ n, n ≤ nL → MapIn addrs (lrnM addrs n)
  | 0, _ => accM_in hal nA (Nat.le_refl _)
  | n + 1, h => mapIn_insert (lrnM_in hal n (by omega)) _ (getD_mem (by omega))

theorem cliM_in (hal : addrs.length = nA + nL + nC) : ∀ n, n ≤ nC → MapIn addrs (cliM addrs n)
  | 0, _ => lrnM_in hal nL (Nat.le_refl _)
  | n + 1, h => mapIn_insert (mapIn_insert (cliM_in hal n (by omega)) _ (getD_mem (by omega))) _
      (getD_mem (by omega))

theorem agentMap_in (hal : addrs.length = nA + nL + nC) : MapIn addrs (agentMap addrs) :=
  cliM_in hal nC (Nat.le_refl _)

end pure

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : paxos.Assumptions]
  [sync.Assumptions]

local notation "pkg" => pkg_id.github_com.xiang90.paxos

set_option goose.wp.extras true

/-! ## The ids -/

theorem netProposerId.wp_proof (c : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (Val (@! netProposerId)) (Val #c))
    {{ RET #(W64 1001 + c); True }} := by
  wp_start
  wp_auto
  wp_end

theorem netLearnerId.wp_proof (j : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (Val (@! netLearnerId)) (Val #j))
    {{ RET #(W64 2001 + j); True }} := by
  wp_start
  wp_auto
  wp_end

theorem netBoxId.wp_proof (c : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (Val (@! netBoxId)) (Val #c))
    {{ RET #(W64 3001 + c); True }} := by
  wp_start
  wp_auto
  wp_end

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] 
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- What a message to client `c`'s box means. -/
theorem msgOK_box (Γ : Names) (c : w64) (hc : uint.nat c < nC) (m : message)
    (hto : m.to' = W64 3001 + c) :
    msgOK (GF := GF) Γ m ⊣⊢ ⌜m.typ' = W64 5⌝ ∗ chosenW Γ m.value' := by
  obtain ⟨h1, h2, h3, h4, -⟩ := box_ids c hc
  unfold msgOK
  rw [hto, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
  exact .rfl

instance allProtos_persistent' (Γ : Names) addrs : Persistent (allProtos (GF := GF) Γ addrs) := by
  unfold allProtos; infer_instance


end ghost

/-! ## `acceptorIds`, `learnerIds` -/

theorem acceptorIds.wp_proof :
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (Val (@! acceptorIds)) (Val #(W64 (nA : Int))))
    {{ (sl : GoSlice), RET #sl; sl ↦* accIds }} := by
  have hnA := nA_bounds
  wp_start
  wp_auto
  wp_apply (wp_slice_make3 (V := w64) (W64 0) (W64 (nA : Int)) (by word)) as %sl ⟨Hsl, Hcap, -⟩
  ihave HI : (∃ (i : w64) (ids : GoSlice), "i" ∷ i_ptr ↦ i ∗ "ids" ∷ ids_ptr ↦ ids ∗
      "Hsl" ∷ ids ↦* accIds.take (uint.nat i - 1) ∗ "Hcap" ∷ ownSliceCap w64 ids (DFrac.own 1) ∗
      "%Hi" ∷ ⌜1 ≤ uint.nat i ∧ uint.nat i ≤ nA + 1⌝ : IProp GF) $$ [i ids Hsl Hcap]
  · iexists W64 1, sl
    iframe
    ipureintro; word
  wp_for HI
  wp_if_destruct
  · wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Htmp, -⟩
    wp_auto
    wp_apply wp_slice_append (V := w64) $$ [$Hsl $Hcap $Htmp] as %ids' ⟨Hsl, Hcap, -⟩
    wp_for_post
    iframe
    iexists i + W64 1, ids'
    rw [← accIds_take_succ i Hi.1 (by word)]
    iframe
    ipureintro; word
  have h4 : accIds.take (uint.nat i - 1) = accIds := by
    rw [show uint.nat i - 1 = nA by word]
    exact List.take_of_length_le (by rw [accIds_length]; exact Nat.le_refl _)
  rw [h4]
  wp_end

theorem learnerIds.wp_proof :
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (Val (@! learnerIds)) (Val #(W64 (nL : Int))))
    {{ (sl : GoSlice), RET #sl; sl ↦* lrnIds }} := by
  have hnL := nL_bound
  wp_start
  wp_auto
  wp_apply (wp_slice_make3 (V := w64) (W64 0) (W64 (nL : Int)) (by word)) as %sl ⟨Hsl, Hcap, -⟩
  ihave HI : (∃ (j : w64) (ids : GoSlice), "j" ∷ j_ptr ↦ j ∗ "ids" ∷ ids_ptr ↦ ids ∗
      "Hsl" ∷ ids ↦* lrnIds.take (uint.nat j) ∗ "Hcap" ∷ ownSliceCap w64 ids (DFrac.own 1) ∗
      "%Hj" ∷ ⌜uint.nat j ≤ nL⌝ : IProp GF) $$ [j ids Hsl Hcap]
  · iexists W64 0, sl
    iframe
    ipureintro; word
  wp_for HI
  wp_if_destruct
  · wp_apply netLearnerId.wp_proof
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Htmp, -⟩
    wp_auto
    wp_apply wp_slice_append (V := w64) $$ [$Hsl $Hcap $Htmp] as %ids' ⟨Hsl, Hcap, -⟩
    wp_for_post
    iframe
    iexists j + W64 1, ids'
    rw [← lrnIds_take_succ j (by word)]
    iframe
    ipureintro; word
  have h2 : lrnIds.take (uint.nat j) = lrnIds := by
    rw [show uint.nat j = nL by word]
    exact List.take_of_length_le (by rw [lrnIds_length]; exact Nat.le_refl _)
  rw [h2]
  wp_end

/-! ## `agentAddrs` -/

theorem agentAddrs.wp_proof (sl : GoSlice) (addrs : List GoString) (hal : addrs.length = nA + nL + nC) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ sl ↦*□ addrs }}
      (App (App (App (App (Val (@! agentAddrs)) (Val #sl)) (Val #(W64 (nA : Int))))
        (Val #(W64 (nL : Int)))) (Val #(W64 (nC : Int))))
    {{ (m : Loc), RET #m; m ↦$ agentMap addrs }} := by
  have hnA := nA_bounds; have hnL := nL_bound; have hnC := nC_bounds
  wp_start as #Hsl
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  wp_auto
  wp_apply (wp_map_make1 (K := w64) (V := GoString)) as %m Hm
  ihave HI : (∃ (i : w64), "i" ∷ i_ptr ↦ i ∗ "Hm" ∷ m ↦$ accM addrs (uint.nat i - 1) ∗
      "%Hi" ∷ ⌜1 ≤ uint.nat i ∧ uint.nat i ≤ nA + 1⌝ : IProp GF) $$ [i Hm]
  · iexists W64 1
    iframe
    ipureintro; word
  wp_for HI
  wp_if_destruct
  · have hb : 0 ≤ sint.Z (i - W64 1) ∧ sint.Z (i - W64 1) < sint.Z sl.len := by word
    simp only [hb, _root_.and_self, ↓reduceIte]
    list_elem addrs (uint.nat i - 1) as a
    wp_apply wp_load_slice_index sl (sint.Z (i - W64 1)) addrs DFrac.discard a hb.1 $$ [$Hsl] with -
    · ipureintro; rw [show (sint.Z (i - W64 1)).toNat = uint.nat i - 1 by word]; exact Ha_lookup
    wp_apply wp_mapInsert $$ Hm as Hm
    wp_for_post
    iframe
    iexists i + W64 1
    rw [← accM_step i a Hi.1 (by word) Ha_lookup]
    iframe
    ipureintro; word
  have h4 : uint.nat i - 1 = nA := by word
  ihave HJ : (∃ (j : w64), "j" ∷ j_ptr ↦ j ∗ "Hm" ∷ m ↦$ lrnM addrs (uint.nat j) ∗
      "%Hj" ∷ ⌜uint.nat j ≤ nL⌝ : IProp GF) $$ [j Hm]
  · iexists W64 0
    rw [show lrnM addrs (uint.nat (W64 0)) = accM addrs (uint.nat i - 1) by rw [h4]; rfl]
    iframe
    ipureintro; word
  wp_for HJ
  wp_if_destruct
  · have hb : 0 ≤ sint.Z (W64 (nA : Int) + j) ∧ sint.Z (W64 (nA : Int) + j) < sint.Z sl.len := by
      word
    simp only [hb, _root_.and_self, ↓reduceIte]
    list_elem addrs (nA + uint.nat j) as a
    wp_apply wp_load_slice_index sl (sint.Z (W64 (nA : Int) + j)) addrs DFrac.discard a hb.1
      $$ [$Hsl] with -
    · ipureintro; rw [show (sint.Z (W64 (nA : Int) + j)).toNat = nA + uint.nat j by word]
      exact Ha_lookup
    wp_apply netLearnerId.wp_proof
    wp_apply wp_mapInsert $$ Hm as Hm
    wp_for_post
    iframe
    iexists j + W64 1
    have ha : a = addrs.getD (nA + uint.nat j) [] := by
      simp [List.getD_eq_getElem?_getD, Ha_lookup]
    subst ha
    rw [← lrnM_step j (by word)]
    iframe
    ipureintro; word
  have h2 : uint.nat j = nL := by word
  ihave HC : (∃ (c : w64), "c" ∷ c_ptr ↦ c ∗ "Hm" ∷ m ↦$ cliM addrs (uint.nat c) ∗
      "%Hc" ∷ ⌜uint.nat c ≤ nC⌝ : IProp GF) $$ [c Hm]
  · iexists W64 0
    rw [show cliM addrs (uint.nat (W64 0)) = lrnM addrs (uint.nat j) by rw [h2]; rfl]
    iframe
    ipureintro; word
  wp_for HC
  wp_if_destruct
  · have hb : 0 ≤ sint.Z (W64 (nA : Int) + W64 (nL : Int) + c) ∧
        sint.Z (W64 (nA : Int) + W64 (nL : Int) + c) < sint.Z sl.len := by word
    simp only [hb, _root_.and_self, ↓reduceIte]
    list_elem addrs (nA + nL + uint.nat c) as a
    wp_apply wp_load_slice_index sl (sint.Z (W64 (nA : Int) + W64 (nL : Int) + c)) addrs
      DFrac.discard a hb.1 $$ [$Hsl] with -
    · ipureintro
      rw [show (sint.Z (W64 (nA : Int) + W64 (nL : Int) + c)).toNat = nA + nL + uint.nat c by word]
      exact Ha_lookup
    wp_apply netProposerId.wp_proof
    wp_apply wp_mapInsert $$ Hm as Hm
    simp only [hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z (W64 (nA : Int) + W64 (nL : Int) + c)) addrs
      DFrac.discard a hb.1 $$ [$Hsl] with -
    · ipureintro
      rw [show (sint.Z (W64 (nA : Int) + W64 (nL : Int) + c)).toNat = nA + nL + uint.nat c by word]
      exact Ha_lookup
    wp_apply netBoxId.wp_proof
    wp_apply wp_mapInsert $$ Hm as Hm
    wp_for_post
    iframe
    iexists c + W64 1
    have ha : a = addrs.getD (nA + nL + uint.nat c) [] := by
      simp [List.getD_eq_getElem?_getD, Ha_lookup]
    subst ha
    rw [← cliM_step c (by word)]
    iframe
    ipureintro; word
  have h4 : uint.nat c = nC := by word
  rw [h4]
  wp_end

/-! ## The address protocols of the agents' map -/

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] 
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

theorem allProtos_map (Γ : Names) (addrs : List GoString) (m : GMap w64 GoString)
    (hm : MapIn addrs m) :
    allProtos (GF := GF) Γ addrs ⊢ [∗map] _id ↦ a ∈ m, addrProto a (wireProto (msgOK Γ)) noProto := by
  iintro #H
  iapply BigSepM.bigSepM_forall_elim
  iintro %k %a %h
  unfold allProtos
  iapply BigSepL.bigSepL_mem (hm k a h) $$ H

theorem allProtos_addr (Γ : Names) (addrs : List GoString) (a : GoString) (ha : a ∈ addrs) :
    allProtos (GF := GF) Γ addrs ⊢ addrProto a (wireProto (msgOK Γ)) noProto := by
  iintro #H
  unfold allProtos
  iapply BigSepL.bigSepL_mem ha $$ H

theorem clientTok_lock (Γ : Names) (c : w64) (hc : uint.nat c < nC) :
    clientTok (GF := GF) Γ c ⊢
      if (List.replicate nC false)[uint.nat c]? = some false then clientTok Γ c else iprop(True) := by
  rw [show (List.replicate nC false)[uint.nat c]? = some false by
    rw [List.getElem?_replicate]; simp [hc]]
  simp only [↓reduceIte]
  exact .rfl

end ghost

/-! ## `NewNetCluster` -/

theorem NewNetCluster.wp_proof
    (wp_newTCPNode : newTCPNode.spec (GF := GF) (hG := hG))
    (wp_serve : tcpNode.serve.spec (GF := GF) (hG := hG)) :
    NewNetCluster.spec (GF := GF) (hG := hG) := fun Γ sl addrs c hal hc => by
  have hnA := nA_bounds; have hnL := nL_bound; have hnC := nC_bounds
  wp_start as ⟨#Hpx, #Hsl, #Hprotos, Htoks⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  wp_auto
  wp_apply netProposerId.wp_proof
  wp_apply netBoxId.wp_proof
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %ids ⟨Hlsl, -⟩
  rw [show ([W64 1001 + c, zero_val w64].set (sint.nat (W64 (0 + 1))) (W64 3001 + c)) = clientIds c
    from rfl]
  wp_auto
  wp_apply agentAddrs.wp_proof sl addrs hal $$ [$Hsl] as %am Ham
  ihave #Hmap := allProtos_map Γ addrs (agentMap addrs) (agentMap_in hal) $$ Hprotos
  wp_apply wp_newTCPNode (msgOK Γ) am (agentMap addrs) _ (clientIds c) (DFrac.own 1)
    $$ [$Ham $Hlsl $Hmap] as %nd ⟨#Hnode, Hlsl⟩
  have hb : 0 ≤ sint.Z (W64 (nA : Int) + W64 (nL : Int) + c) ∧
      sint.Z (W64 (nA : Int) + W64 (nL : Int) + c) < sint.Z sl.len := by word
  simp only [hb, _root_.and_self, ↓reduceIte]
  list_elem addrs (nA + nL + uint.nat c) as a
  wp_apply wp_load_slice_index sl (sint.Z (W64 (nA : Int) + W64 (nL : Int) + c)) addrs DFrac.discard
    a hb.1 $$ [$Hsl] with -
  · ipureintro
    rw [show (sint.Z (W64 (nA : Int) + W64 (nL : Int) + c)).toNat = nA + nL + uint.nat c by word]
    exact Ha_lookup
  ihave #Hp0 := allProtos_addr Γ addrs a (List.mem_of_getElem? Ha_lookup) $$ Hprotos
  wp_apply wp_serve (msgOK Γ) nd (agentMap addrs) (clientIds c) a (W64 50) $$ [$Hnode $Hp0]
    as %ok -
  wp_apply acceptorIds.wp_proof as %asl Hasl
  wp_apply +noauto (wp_slice_make2 (V := Bool) (W64 (nC : Int))) as %usl ⟨Husl, -⟩
  · ipureintro; word
  iapply fupd_wp
  imod sync.init_Mutex (clusterLock Γ c usl) ⊤ «$v2_ptr» $$ «$v2» [Husl Htoks] with #Hlock
  · inext
    unfold clusterLock
    iexists _
    iframe Husl
    isplitr
    · ipureintro; simp only [List.length_replicate]; word
    rw [show List.replicate (sint.nat (W64 (nC : Int))) (zero_val Bool) = List.replicate nC false by
      rw [show sint.nat (W64 (nC : Int)) = nC by word]; rfl]
    iapply clientTok_lock Γ c hc $$ Htoks
  imod ownSlice_persist _ _ _ $$ Hasl with #Hasl
  imodintro
  wp_pures
  wp_alloc cl as Hcl
  iStructNamed Hcl
  ipersist node
  ipersist acceptors
  ipersist mu
  ipersist used
  wp_auto
  iapply HΦ
  unfold is_cluster
  iexists nd, asl, «$v2_ptr», usl
  iframe Hpx Hnode Hlock Hasl node acceptors mu used

/-! ## `decision` -/

/-- `decision`'s lock invariant: the latest learned value, if known, is chosen. -/
def decisionInv (Γ : Names) (dp : Loc) : IProp GF :=
  iprop(∃ (v : GoString) (k : Bool) (n : w64),
    dp.[decision, go!"value"] ↦ v ∗ dp.[decision, go!"known"] ↦ k ∗
    dp.[decision, go!"changes"] ↦ n ∗
    (if k then chosenW Γ v ∗ ⌜(v.length : Int) < 2 ^ 48⌝ else True))

/-- A learner's decision (persistent). -/
def is_decision (Γ : Names) (dp : Loc) : IProp GF :=
  iprop(∃ mu : Loc, dp.[decision, go!"mu"] ↦□ mu ∗ (∃ γm, sync.isMutex γm mu (decisionInv Γ dp)))

instance is_decision_persistent (Γ : Names) (dp : Loc) :
    Persistent (is_decision (GF := GF) Γ dp) := by
  unfold is_decision; infer_instance

theorem decision.set.wp_proof (Γ : Names) (dp : Loc) (v : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ is_decision Γ dp ∗ chosenW Γ v ∗
        ⌜(v.length : Int) < 2 ^ 48⌝ }}
      (App (Val (dp @!! go.GoType.PointerType decision.ty @!! go!"set")) (Val #v))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hd, #Hch, %Hv⟩
  unfold is_decision
  icases Hd with ⟨%mu, #Hmu, #Hlock⟩
  wp_auto
  icases Hlock with ⟨%γHlock, #Hlock⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, HR⟩
  unfold decisionInv
  icases HR with ⟨%v0, %k, %n, Hval, Hknown, Hch0, -⟩
  wp_auto
  cases k
  all_goals (wp_auto)
  all_goals (try wp_if_destruct)
  all_goals (
    wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked Hval Hknown Hch0]
    · iexists _, _, _; iframe; simp only [↓reduceIte]; iframe Hch; ipureintro; exact Hv
    wp_end)

theorem decision.get.wp_proof (Γ : Names) (dp : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ is_decision Γ dp }}
      (App (Val (dp @!! go.GoType.PointerType decision.ty @!! go!"get")) (Val #()))
    {{ (v : GoString) (k : Bool) (n : w64), RET (PairV (PairV #v #k) #n);
        if k then chosenW Γ v ∗ ⌜(v.length : Int) < 2 ^ 48⌝ else True }} := by
  wp_start as #Hd
  unfold is_decision
  icases Hd with ⟨%mu, #Hmu, #Hlock⟩
  wp_auto
  icases Hlock with ⟨%γHlock, #Hlock⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, HR⟩
  unfold decisionInv
  icases HR with ⟨%v0, %k, %n, Hval, Hknown, Hch0, Hif⟩
  wp_auto
  ihave Hdup : (if k then chosenW Γ v0 ∗ ⌜(v0.length : Int) < 2 ^ 48⌝ else True) ∗
      (if k then chosenW Γ v0 ∗ ⌜(v0.length : Int) < 2 ^ 48⌝ else True) $$ [Hif]
  · cases k
    · simp only [Bool.false_eq_true, ↓reduceIte]; iframe
    · simp only [↓reduceIte]; icases Hif with ⟨#Hc, %Hl⟩; iframe Hc; ipureintro; exact ⟨Hl, Hl⟩
  icases Hdup with ⟨Hif, Hif2⟩
  wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked Hval Hknown Hch0 Hif]
  · iexists _, _, _; iframe
  wp_end

/-! ## `announce`, `runLearner` -/

theorem own_net_me (nt : Loc) (Φ : message → IProp GF) (nd : Loc) (me : w64) :
    own_net nt Φ nd me ⊢ own_net nt Φ nd me ∗ nt.[tcpNetwork, go!"me"] ↦□ me := by
  iintro H
  unfold own_net
  icases H with ⟨%cm, %conns, #H1, #H2, #H3, Hcm, Hconns⟩
  isplitl [Hcm Hconns]
  · iexists cm, conns
    isplitr; · iexact H1
    isplitr; · iexact H2
    isplitr; · iexact H3
    iframe
  · iexact H2

theorem announce.wp_proof (wp_send : tcpNetwork.send.spec (GF := GF) (hG := hG)) (Γ : Names)
    (nt nd : Loc) (amap : GMap w64 GoString) (ids : List w64) (dp : Loc) (meId : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ is_node nd (msgOK Γ) amap ids ∗
        own_net nt (msgOK Γ) nd meId ∗ is_decision Γ dp }}
      (App (App (App (Val (@! announce)) (Val #nt)) (Val #dp)) (Val #(W64 (nC : Int))))
    {{ RET #(); False }} := by
  have hnC := nC_bounds
  wp_start as ⟨#Hnode, Hnet, #Hd⟩
  icases own_net_me nt _ nd meId $$ Hnet with ⟨Hnet, #Hme⟩
  wp_auto
  ihave HI : (∃ (s t : w64), "sent" ∷ sent_ptr ↦ s ∗ "ticks" ∷ ticks_ptr ↦ t : IProp GF)
    $$ [sent ticks]
  · iexists _, _; iframe
  wp_for HI
  wp_apply decision.get.wp_proof Γ dp $$ [$Hd] as %v %k %n Hif
  cases k
  case false =>
    wp_auto
    wp_apply time.wp_Sleep
    wp_for_post
    iframe; iexists _, _; iframe
  simp only [↓reduceIte]
  icases Hif with ⟨#Hch, %Hvl⟩
  wp_auto
  wp_if_destruct
  · wp_if_destruct
    · ihave HC : (∃ c : w64, "c" ∷ c_ptr ↦ c ∗ "%Hc" ∷ ⌜uint.nat c ≤ nC⌝ : IProp GF) $$ [c]
      · iexists _; iframe; ipureintro; word
      wp_for HC
      wp_if_destruct
      · wp_apply netBoxId.wp_proof
        have hc4 : uint.nat c < nC := by have := nC_bounds; word
        wp_apply wp_send (msgOK Γ) nt nd amap ids meId _ $$ [$Hnode $Hnet] as Hnet
        · isplitr
          · iapply (msgOK_box Γ c hc4
              { from' := meId, to' := W64 3001 + c, typ' := W64 5, n' := 0, prevn' := 0,
                value' := v } rfl).2
            iframe Hch
            ipureintro; rfl
          · ipureintro; exact Hvl
        wp_for_post
        iframe
        iexists _; iframe; ipureintro; word
      wp_apply time.wp_Sleep
      wp_for_post
      iframe; iexists _, _; iframe
    · wp_apply time.wp_Sleep
      wp_for_post
      iframe; iexists _, _; iframe
  · ihave HC : (∃ c : w64, "c" ∷ c_ptr ↦ c ∗ "%Hc" ∷ ⌜uint.nat c ≤ nC⌝ : IProp GF) $$ [c]
    · iexists _; iframe; ipureintro; word
    wp_for HC
    wp_if_destruct
    · wp_apply netBoxId.wp_proof
      have hc4 : uint.nat c < nC := by have := nC_bounds; word
      wp_apply wp_send (msgOK Γ) nt nd amap ids meId _ $$ [$Hnode $Hnet] as Hnet
      · isplitr
        · iapply (msgOK_box Γ c hc4
            { from' := meId, to' := W64 3001 + c, typ' := W64 5, n' := 0, prevn' := 0,
              value' := v } rfl).2
          iframe Hch
          ipureintro; rfl
        · ipureintro; exact Hvl
      wp_for_post
      iframe
      iexists _; iframe; ipureintro; word
    wp_apply time.wp_Sleep
    wp_for_post
    iframe; iexists _, _; iframe

theorem runLearner.wp_proof (wp_send : tcpNetwork.send.spec (GF := GF) (hG := hG))
    (wp_learn : learner.learn.spec (GF := GF) (hG := hG)) (Γ : Names)
    (lp nt nd : Loc) (amap : GMap w64 GoString) (ids : List w64) (id : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ own_learner Γ lp id ∗ is_node nd (msgOK Γ) amap ids ∗
        own_net nt (msgOK Γ) nd id }}
      (App (App (App (Val (@! runLearner)) (Val #lp)) (Val #nt)) (Val #(W64 (nC : Int))))
    {{ RET #(); False }} := by
  wp_start as ⟨Hl, #Hnode, Hnet⟩
  wp_auto
  iStructNamed «$r0»
  iapply fupd_wp
  imod sync.init_Mutex (decisionInv Γ «$r0_ptr») ⊤ «$v0_ptr» $$ «$v0» [value known changes] with #Hlock
  · inext
    unfold decisionInv
    iexists _, _, _
    iframe
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  ipersist mu
  imodintro
  ihave #Hd : is_decision Γ «$r0_ptr» $$ []
  · unfold is_decision; iexists «$v0_ptr»; iframe mu Hlock
  irename : (iprop("_" ∷ True) : IProp GF) => Hjunk
  iclear Hjunk
  wp_apply wp_fork $$ [Hnet]
  · wp_apply announce.wp_proof wp_send Γ nt nd amap ids «$r0_ptr» id $$ [$Hnode $Hnet $Hd] as %hf
    exact hf.elim
  wp_for
  wp_apply wp_learn Γ lp id $$ [$Hl] as %v ⟨Hl, #Hch, %Hv⟩
  wp_apply decision.set.wp_proof Γ «$r0_ptr» v $$ [$Hd $Hch]
  · ipureintro; exact Hv
  wp_for_post
  iframe

/-! ## `RunServer` -/

theorem RunServer.wp_proof
    (wp_newTCPNode : newTCPNode.spec (GF := GF) (hG := hG))
    (wp_serve : tcpNode.serve.spec (GF := GF) (hG := hG))
    (wp_network : tcpNode.network.spec (GF := GF) (hG := hG))
    (wp_send : tcpNetwork.send.spec (GF := GF) (hG := hG))
    (wp_newAcceptor : newAcceptor.spec (GF := GF) (hG := hG))
    (wp_acc_run : acceptor.run.spec (GF := GF) (hG := hG))
    (wp_newLearner : newLearner.spec (GF := GF) (hG := hG))
    (wp_learn : learner.learn.spec (GF := GF) (hG := hG)) :
    RunServer.spec (GF := GF) (hG := hG) := fun Γ sl addrs me hal hme => by
  have hnA := nA_bounds; have hnL := nL_bound; have hnC := nC_bounds
  wp_start as ⟨#Hpx, #Hsl, #Hprotos, Hst⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  wp_auto
  wp_apply agentAddrs.wp_proof sl addrs hal $$ [$Hsl] as %am Ham
  ihave #Hmap := allProtos_map Γ addrs (agentMap addrs) (agentMap_in hal) $$ Hprotos
  have hb : 0 ≤ sint.Z (me - W64 1) ∧ sint.Z (me - W64 1) < sint.Z sl.len := by word
  have ham : addrs[(sint.Z (me - W64 1)).toNat]? = some (addrs.getD (uint.nat me - 1) []) := by
    rw [show (sint.Z (me - W64 1)).toNat = uint.nat me - 1 by word]
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show uint.nat me - 1 < addrs.length by word)]
  have hmem : addrs.getD (uint.nat me - 1) [] ∈ addrs := getD_mem (by word)
  ihave #Hpme := allProtos_addr Γ addrs _ hmem $$ Hprotos
  wp_if_destruct
  · -- an acceptor
    have h3 : uint.nat me ≤ nA := by word
    simp only [h3, ↓reduceIte]
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %isl ⟨Hisl, -⟩
    wp_auto
    wp_apply wp_newTCPNode (msgOK Γ) am (agentMap addrs) _ [me] (DFrac.own 1) $$ [$Ham $Hisl $Hmap]
      as %nd ⟨#Hnode, -⟩
    wp_for
    simp only [hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z (me - W64 1)) addrs DFrac.discard _ hb.1 $$ [$Hsl] with -
    · ipureintro; exact ham
    wp_apply wp_serve (msgOK Γ) nd (agentMap addrs) [me] _ (W64 10) $$ [$Hnode $Hpme] as %ok -
    cases ok
    case false =>
      simp only [Bool.not_false]
      cleanup_bool_decide
      wp_auto
      wp_for_post
      iframe
    simp only [Bool.not_true]
    cleanup_bool_decide
    wp_auto
    wp_apply wp_network (msgOK Γ) nd (agentMap addrs) [me] me $$ [$Hnode] as %nt Hnt
    wp_apply learnerIds.wp_proof as %lsl Hlsl
    iapply fupd_wp
    imod ownSlice_persist _ _ _ $$ Hlsl with #Hlsl
    imodintro
    have hacc : me ∈ accIds := (mem_accIds me).2 ⟨hme.1, h3⟩
    wp_apply wp_newAcceptor Γ me nt nd (agentMap addrs) [me] lsl hacc $$ [Hnt Hst] as %ap Hap
    · unfold agentEnv
      iframe Hpx Hnode Hnt Hst Hlsl
      ipureintro; simp
    wp_apply wp_acc_run Γ ap me $$ [$Hap] as %hf
    exact hf.elim
  -- a learner
  have h45 : nA < uint.nat me := by word
  simp only [show ¬ uint.nat me ≤ nA by omega, ↓reduceIte]
  wp_if_destruct
  · wp_if_destruct
    · have hlid : W64 2001 + (me - W64 (nA : Int) - W64 1) ∈ lrnIds :=
        lrn_id_mem _ (by word)
      wp_apply netLearnerId.wp_proof
      generalize hl : W64 2001 + (me - W64 (nA : Int) - W64 1) = lid at hlid
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %isl ⟨Hisl, -⟩
      wp_auto
      wp_apply wp_newTCPNode (msgOK Γ) am (agentMap addrs) _ [lid] (DFrac.own 1)
        $$ [$Ham $Hisl $Hmap] as %nd ⟨#Hnode, -⟩
      wp_for
      simp only [hb, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index sl (sint.Z (me - W64 1)) addrs DFrac.discard _ hb.1 $$ [$Hsl] with -
      · ipureintro; exact ham
      wp_apply wp_serve (msgOK Γ) nd (agentMap addrs) [lid] _ (W64 10) $$ [$Hnode $Hpme]
        as %ok -
      cases ok
      case false =>
        simp only [Bool.not_false]
        cleanup_bool_decide
        wp_auto
        wp_for_post
        iframe
      simp only [Bool.not_true]
      cleanup_bool_decide
      wp_auto
      wp_apply wp_network (msgOK Γ) nd (agentMap addrs) [lid] lid $$ [$Hnode] as %nt Hnt
      wp_apply acceptorIds.wp_proof as %asl Hasl
      iapply fupd_wp
      imod ownSlice_persist _ _ _ $$ Hasl with #Hasl
      imodintro
      wp_apply wp_newLearner Γ lid nt nd (agentMap addrs) [lid] asl hlid $$ [Hnt] as %lp Hlp
      · unfold agentEnv
        iframe Hpx Hnode Hnt Hasl
        ipureintro; simp
      wp_apply wp_network (msgOK Γ) nd (agentMap addrs) [lid] lid $$ [$Hnode] as %nt2 Hnt2
      wp_apply runLearner.wp_proof wp_send wp_learn Γ lp nt2 nd (agentMap addrs) [lid] lid
        $$ [$Hlp $Hnode $Hnt2] as %hf
      exact hf.elim
    · exfalso; word
  · exfalso; word

/-! ## `Propose` -/

theorem NetCluster.Propose.wp_proof
    (wp_network : tcpNode.network.spec (GF := GF) (hG := hG))
    (wp_poll : tcpNetwork.poll.spec (GF := GF) (hG := hG))
    (wp_recv : tcpNetwork.recv.spec (GF := GF) (hG := hG))
    (wp_newProposer : newProposer.spec (GF := GF) (hG := hG))
    (wp_run : proposer.run.spec (GF := GF) (hG := hG)) :
    NetCluster.Propose.spec (GF := GF) (hG := hG) := fun Γ addrs clp c waitMs v Q hc hv => by
  have hnC := nC_bounds
  iintro #Hpkg #Hcl HAU
  unfold is_cluster
  icases Hcl with ⟨%nd, %asl, %mu, %usl, #Hnd, #Hasl, #Hmu, #Hu, #Haccs, #Hpx, #Hnode, #Hlock⟩
  wp_method_call
  wp_call
  wp_auto
  icases Hlock with ⟨%γHlock, #Hlock⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, HR⟩
  unfold clusterLock
  icases HR with ⟨%used, Husl, %Hlen, Htoks⟩
  ihave %HuslLen := ownSlice_len _ _ _ $$ Husl
  have hb : 0 ≤ sint.Z c ∧ sint.Z c < sint.Z usl.len := by word
  simp only [hb, _root_.and_self, ↓reduceIte]
  list_elem used (uint.nat c) as u
  wp_apply wp_load_slice_index usl (sint.Z c) used _ u hb.1 $$ [Husl] with Husl
  · iframe; ipureintro; rw [show (sint.Z c).toNat = uint.nat c by word]; exact Hu_lookup
  simp only [hb, _root_.and_self, ↓reduceIte]
  wp_apply wp_store_slice_index usl (sint.Z c) used true $$ [Husl] with Husl
  · iframe; ipureintro; word
  rw [show (sint.Z c).toNat = uint.nat c by word]
  wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked Husl]
  · iexists _
    iframe Husl
    isplitr
    · ipureintro; simpa using Hlen
    rw [List.getElem?_set_self (by omega)]
    simp only [Option.some.injEq, Bool.true_eq_false, ↓reduceIte]
    itrivial
  rw [Hu_lookup]
  cases u
  case true =>
    wp_auto
    iright; ipureintro; exact ⟨_, rfl⟩
  simp only [↓reduceIte]
  unfold clientTok
  icases Htoks with ⟨Hrtok, Hptok, Hdtok⟩
  wp_auto
  wp_apply netBoxId.wp_proof
  wp_apply wp_network (msgOK Γ) nd (agentMap addrs) (clientIds c) (W64 3001 + c) $$ [$Hnode] as %box Hbox
  have hbox : W64 3001 + c ∈ clientIds c := (box_ids c hc).2.2.2.2
  wp_for
  wp_apply wp_poll (msgOK Γ) box nd (agentMap addrs) (clientIds c) (W64 3001 + c) hbox $$ [$Hnode $Hbox]
    as %m %ok ⟨Hbox, -⟩
  cases ok
  case true =>
    wp_auto
    wp_for_post
    iframe
  wp_auto
  wp_for_post
  wp_apply netProposerId.wp_proof
  wp_apply netProposerId.wp_proof
  wp_apply wp_network (msgOK Γ) nd (agentMap addrs) (clientIds c) (W64 1001 + c) $$ [$Hnode] as %nt Hnt
  obtain ⟨hpid, hpc⟩ := prop_ids c hc
  wp_apply wp_newProposer Γ (W64 1001 + c) v nt nd (agentMap addrs) (clientIds c) asl hpid hv
    $$ [Hnt] as %pp Hpp
  · unfold agentEnv
    iframe Hpx Hnode Hnt Haccs
    ipureintro; exact hpc
  iapply fupd_wp
  imod inv_alloc (slotN c) ⊤ (slotContent Γ c v Q) $$ [HAU] with #Hslot
  · inext; unfold slotContent; ileft; iexact HAU
  imod inv_register Γ ⊤ c v Q CoPset.subseteq_top $$ Hpx Hrtok Hslot with #Hreg
  imodintro
  wp_apply wp_fork $$ [Hpp Hptok]
  · wp_apply wp_run Γ pp (W64 1001 + c) v c $$ [$Hpp $Hptok $Hreg]
    itrivial
  ihave HI : (∃ j : w64, "i" ∷ i_ptr ↦ j : IProp GF) $$ [i]
  · iexists _; iframe
  wp_for HI
  wp_if_destruct
  · wp_apply (lc := 2) wp_recv (msgOK Γ) box nd (agentMap addrs) (clientIds c) (W64 3001 + c) _ hbox
      $$ [$Hnode $Hbox] as %m %ok ⟨Hbox, Hm⟩
    cases ok
    case false =>
      wp_auto
      wp_for_post
      iframe
      iexists _; iframe
    simp only [↓reduceIte]
    unfold inboxP
    icases Hm with ⟨Hok, %Hto, %Hwf⟩
    ihave Hok := (msgOK_box Γ c hc m Hto).1 $$ Hok
    icases Hok with ⟨%Htyp, #Hch⟩
    iapply fupd_wp
    ihave Hlc := lc_split.2 $$ [$Hlc1 $Hlc2]
    imod inv_return Γ c v m.value' Q $$ Hpx Hlc Hslot Hdtok Hch with HQ
    imodintro
    wp_auto
    simp only [Htyp, _root_.decide_true]
    wp_auto
    wp_for_post
    ileft
    iexists m.value'
    isplitr
    · ipureintro; exact ⟨rfl, Hwf⟩
    iexact HQ
  iright; ipureintro; exact ⟨_, rfl⟩

end proofs

end github_com.xiang90.paxos

end Perennial
