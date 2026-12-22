/-
`epaxos.ValidateOK`'s `Marshal` (internal to the wire package; EPaxos*'s, the part's own): the 16-byte
header, then the three `[]int32` slices (`Epaxos/`'s `PreAcceptReply` proof's slice loop, three times).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.wire.Marshal.EpaxosCommon

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode github_com.imdea_software.swiftpaxos_epaxos.kvs wmsg

attribute [local instance] GooseGlobalGS.gooseInvGS

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [epaxos.Assumptions] [bufio.Assumptions] [io.Assumptions]
variable [EpBufioDeps GF]

set_option goose.wp.extras true

theorem epaxos.ValidateOK.Marshal.wp_proof (l : Loc) (dq dq1 dq2 : DFrac)
    (m : wmsg.ValidateOK) :
    marshalTriple (pkgInit_epaxos (GF := GF)) (l @!! go.GoType.PointerType epaxos.ValidateOK.ty @!! go!"Marshal")
      (ownValidateOK l m dq dq1 dq2) (wmsg.encValidateOK m) := by
  intro bw wr sent pend err
  wp_start as ⟨Hown, HQ, Hl⟩
  ihave Hw := wprog_start bw wr sent pend err (wmsg.encValidateOK m) $$ [$Hown $HQ]
  iunfold ownValidateOK at Hl
  icases Hl with ⟨%rs, %is, %ss, Hl, Hrs, His, Hss⟩
  ihave ⟨Hl, %Hnn⟩ := typedPointsto_not_null_dup $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨AcceptorId, Replica, Instance, Ballot, IReplica, IInstance, IStatus, -⟩
  wp_auto
  ihave Hb := zero_array b_ptr (W64 16) 16 rfl 16 rfl $$ b
  ihave ⟨Hbs, Hback⟩ := array_slice_acc b_ptr _ (W64 16) (W64 16) 16 rfl
    (by simp only [List.length_replicate]; rfl) (by simp) (by simp) $$ Hb
  wstore; wstore; wstore; wstore; wstore; wstore; wstore; wstore
  wstore; wstore; wstore; wstore; wstore; wstore; wstore; wstore
  wbytes
  wp_apply wp_wprog_Write bw wr sent pend err [] _
    (u32Le m.acceptorId ++ (u32Le m.replica ++ (u32Le m.inst ++ u32Le m.ballot)))
    (encDeps m.iReplica ++ (encDeps m.iInstance ++ encDeps m.iStatus)) _ _
    (by simp [encValidateOK]) $$ [$Hpkg2 $Hw $Hbs] as %nn %e ⟨Hbs, Hw⟩
  ihave Hb := Hback $$ %_ %(by simp [u32Le_length]) Hbs
  ihave Harr := arrBytes_intro b_ptr (W64 16) _ (by blen) $$ Hb
  (try wp_auto)
  iunfold ownDeps at Hrs His Hss
  -- the slice `iReplica`
  ihave %hrsl := ownSlice_len _ _ _ $$ Hrs
  have hrsZ := slice_len_int _ _ hrsl
  obtain ⟨hvr, hrslen63⟩ := slice_len_varint rs m.iReplica.length hrsZ
  wvarintN 16 rs.len (encDeps m.iReplica ++ (encDeps m.iInstance ++ encDeps m.iStatus))
    ((m.iReplica.map u32Le).flatten ++ (encDeps m.iInstance ++ encDeps m.iStatus)) (by simp [encDeps, hvr])
  ihave HL0 : (∃ (j : Nat) (sv : GoSlice) (tv : w32), "i" ∷ i_ptr ↦ W64 (j : Int) ∗
      "bs" ∷ bs_ptr ↦ sv ∗ "tmp32" ∷ tmp32_ptr ↦ tv ∗ "Harr" ∷ arrBytes b_ptr (W64 16) ∗
      "Hw" ∷ wprog bw wr sent pend err
        ([] ++ (u32Le m.acceptorId ++ (u32Le m.replica ++ (u32Le m.inst ++ u32Le m.ballot))) ++ varintEnc rs.len ++ ((m.iReplica.take j).map u32Le).flatten)
        (((m.iReplica.drop j).map u32Le).flatten ++ (encDeps m.iInstance ++ encDeps m.iStatus)) ∗
      "%Hj" ∷ ⌜j ≤ m.iReplica.length⌝ : IProp GF) $$ [i bs tmp32 Harr Hw]
  · iexists 0, _, _
    simp
    iframe
  wp_for HL0
  have hjZ : sint.Z (W64 (j : Int)) = j := sint_Z_W64_length (by omega)
  by_cases hlt : j < m.iReplica.length
  · rw [decide_eq_true (by rw [hjZ]; omega)]
    simp only [ite_true]
    ihave ⟨%L4, %hL4, Hbs, Hback⟩ := arrBytes_slice b_ptr (W64 4) (W64 16) 4 rfl (by decide)
      (by decide) $$ Harr
    obtain ⟨a0, a1, a2, a3, rfl⟩ := list4 L4 hL4
    wp_auto
    rw [show sint.Z (W64 (j : Int)) = (j : Int) from hjZ]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
    have hdj : m.iReplica[j]? = some (m.iReplica[j]'hlt) := List.getElem?_eq_getElem hlt
    wp_apply wp_load_slice_index rs (j : Int) _ dq1 (m.iReplica[j]'hlt) (by omega) $$ [Hrs] as Hrs
    · iframe Hrs; ipureintro; simpa using hdj
    (try wp_auto)
    wstore; wstore; wstore; wstore
    wbytes
    have hdrop : (m.iReplica.drop j) = m.iReplica[j] :: m.iReplica.drop (j + 1) :=
      List.drop_eq_getElem_cons (by omega)
    have htake : m.iReplica.take (j + 1) = m.iReplica.take j ++ [m.iReplica[j]] := by
      rw [List.take_succ, hdj]; rfl
    wp_apply wp_wprog_Write bw wr sent pend err _ (((m.iReplica.drop j).map u32Le).flatten ++ (encDeps m.iInstance ++ encDeps m.iStatus))
      (u32Le m.iReplica[j])
      (((m.iReplica.drop (j + 1)).map u32Le).flatten ++ (encDeps m.iInstance ++ encDeps m.iStatus)) _ _
      (by rw [hdrop, List.map_cons, List.flatten_cons]; try rw [List.append_assoc])
      $$ [$Hpkg2 $Hw $Hbs] as %nn3 %e3 ⟨Hbs, Hw⟩
    ihave Harr := Hback $$ %_ %(by simp [u32Le_length]) Hbs
    wp_for_post
    rw [w64_succ]
    iframe
    iexists j + 1, _, _
    rw [htake]
    simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] at *
    iframe
    ipureintro; omega
  · rw [decide_eq_false (by rw [hjZ]; omega)]
    have hjn : j = m.iReplica.length := by omega
    subst hjn
    simp only [Bool.false_eq_true, ↓reduceIte, ]
    wp_auto
    simp only [List.take_length, List.drop_length, List.map_nil, List.flatten_nil,
      List.nil_append, List.append_nil]
    -- the slice `iInstance`
    ihave %hisl := ownSlice_len _ _ _ $$ His
    have hisZ := slice_len_int _ _ hisl
    obtain ⟨hvi, hislen63⟩ := slice_len_varint is m.iInstance.length hisZ
    wvarintN 16 is.len (encDeps m.iInstance ++ (encDeps m.iStatus))
      ((m.iInstance.map u32Le).flatten ++ (encDeps m.iStatus)) (by simp [encDeps, hvi])
    ihave HL1 : (∃ (j : Nat) (sv : GoSlice) (tv : w32), "i" ∷ i_ptr ↦ W64 (j : Int) ∗
        "bs" ∷ bs_ptr ↦ sv ∗ "tmp32" ∷ tmp32_ptr ↦ tv ∗ "Harr" ∷ arrBytes b_ptr (W64 16) ∗
        "Hw" ∷ wprog bw wr sent pend err
          ([] ++ (u32Le m.acceptorId ++ (u32Le m.replica ++ (u32Le m.inst ++ u32Le m.ballot))) ++ varintEnc rs.len ++ (m.iReplica.map u32Le).flatten ++ varintEnc is.len ++ ((m.iInstance.take j).map u32Le).flatten)
          (((m.iInstance.drop j).map u32Le).flatten ++ (encDeps m.iStatus)) ∗
        "%Hj" ∷ ⌜j ≤ m.iInstance.length⌝ : IProp GF) $$ [i bs tmp32 Harr Hw]
    · iexists 0, _, _
      simp
      iframe
    wp_for HL1
    have hjZ : sint.Z (W64 (j : Int)) = j := sint_Z_W64_length (by omega)
    by_cases hlt : j < m.iInstance.length
    · rw [decide_eq_true (by rw [hjZ]; omega)]
      simp only [ite_true]
      ihave ⟨%L4, %hL4, Hbs, Hback⟩ := arrBytes_slice b_ptr (W64 4) (W64 16) 4 rfl (by decide)
        (by decide) $$ Harr
      obtain ⟨a0, a1, a2, a3, rfl⟩ := list4 L4 hL4
      wp_auto
      rw [show sint.Z (W64 (j : Int)) = (j : Int) from hjZ]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
      have hdj : m.iInstance[j]? = some (m.iInstance[j]'hlt) := List.getElem?_eq_getElem hlt
      wp_apply wp_load_slice_index is (j : Int) _ dq2 (m.iInstance[j]'hlt) (by omega) $$ [His] as His
      · iframe His; ipureintro; simpa using hdj
      (try wp_auto)
      wstore; wstore; wstore; wstore
      wbytes
      have hdrop : (m.iInstance.drop j) = m.iInstance[j] :: m.iInstance.drop (j + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have htake : m.iInstance.take (j + 1) = m.iInstance.take j ++ [m.iInstance[j]] := by
        rw [List.take_succ, hdj]; rfl
      wp_apply wp_wprog_Write bw wr sent pend err _ (((m.iInstance.drop j).map u32Le).flatten ++ (encDeps m.iStatus))
        (u32Le m.iInstance[j])
        (((m.iInstance.drop (j + 1)).map u32Le).flatten ++ (encDeps m.iStatus)) _ _
        (by rw [hdrop, List.map_cons, List.flatten_cons]; try rw [List.append_assoc])
        $$ [$Hpkg2 $Hw $Hbs] as %nn3 %e3 ⟨Hbs, Hw⟩
      ihave Harr := Hback $$ %_ %(by simp [u32Le_length]) Hbs
      wp_for_post
      rw [w64_succ]
      iframe
      iexists j + 1, _, _
      rw [htake]
      simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] at *
      iframe
      ipureintro; omega
    · rw [decide_eq_false (by rw [hjZ]; omega)]
      have hjn : j = m.iInstance.length := by omega
      subst hjn
      simp only [Bool.false_eq_true, ↓reduceIte, ]
      wp_auto
      simp only [List.take_length, List.drop_length, List.map_nil, List.flatten_nil,
        List.nil_append, List.append_nil]
      -- the slice `iStatus`
      ihave %hssl := ownSlice_len _ _ _ $$ Hss
      have hssZ := slice_len_int _ _ hssl
      obtain ⟨hvs, hsslen63⟩ := slice_len_varint ss m.iStatus.length hssZ
      wvarintN 16 ss.len (encDeps m.iStatus)
        ((m.iStatus.map u32Le).flatten) (by simp [encDeps, hvs])
      ihave HL2 : (∃ (j : Nat) (sv : GoSlice) (tv : w32), "i" ∷ i_ptr ↦ W64 (j : Int) ∗
          "bs" ∷ bs_ptr ↦ sv ∗ "tmp32" ∷ tmp32_ptr ↦ tv ∗ "Harr" ∷ arrBytes b_ptr (W64 16) ∗
          "Hw" ∷ wprog bw wr sent pend err
            ([] ++ (u32Le m.acceptorId ++ (u32Le m.replica ++ (u32Le m.inst ++ u32Le m.ballot))) ++ varintEnc rs.len ++ (m.iReplica.map u32Le).flatten ++ varintEnc is.len ++ (m.iInstance.map u32Le).flatten ++ varintEnc ss.len ++ ((m.iStatus.take j).map u32Le).flatten)
            (((m.iStatus.drop j).map u32Le).flatten) ∗
          "%Hj" ∷ ⌜j ≤ m.iStatus.length⌝ : IProp GF) $$ [i bs tmp32 Harr Hw]
      · iexists 0, _, _
        simp
        iframe
      wp_for HL2
      have hjZ : sint.Z (W64 (j : Int)) = j := sint_Z_W64_length (by omega)
      by_cases hlt : j < m.iStatus.length
      · rw [decide_eq_true (by rw [hjZ]; omega)]
        simp only [ite_true]
        ihave ⟨%L4, %hL4, Hbs, Hback⟩ := arrBytes_slice b_ptr (W64 4) (W64 16) 4 rfl (by decide)
          (by decide) $$ Harr
        obtain ⟨a0, a1, a2, a3, rfl⟩ := list4 L4 hL4
        wp_auto
        rw [show sint.Z (W64 (j : Int)) = (j : Int) from hjZ]
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
        have hdj : m.iStatus[j]? = some (m.iStatus[j]'hlt) := List.getElem?_eq_getElem hlt
        wp_apply wp_load_slice_index ss (j : Int) _ dq2 (m.iStatus[j]'hlt) (by omega) $$ [Hss] as Hss
        · iframe Hss; ipureintro; simpa using hdj
        (try wp_auto)
        wstore; wstore; wstore; wstore
        wbytes
        have hdrop : (m.iStatus.drop j) = m.iStatus[j] :: m.iStatus.drop (j + 1) :=
          List.drop_eq_getElem_cons (by omega)
        have htake : m.iStatus.take (j + 1) = m.iStatus.take j ++ [m.iStatus[j]] := by
          rw [List.take_succ, hdj]; rfl
        wp_apply wp_wprog_Write bw wr sent pend err _ (((m.iStatus.drop j).map u32Le).flatten)
          (u32Le m.iStatus[j])
          (((m.iStatus.drop (j + 1)).map u32Le).flatten) _ _
          (by rw [hdrop, List.map_cons, List.flatten_cons]; try rw [List.append_assoc])
          $$ [$Hpkg2 $Hw $Hbs] as %nn3 %e3 ⟨Hbs, Hw⟩
        ihave Harr := Hback $$ %_ %(by simp [u32Le_length]) Hbs
        wp_for_post
        rw [w64_succ]
        iframe
        iexists j + 1, _, _
        rw [htake]
        simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil,
          List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] at *
        iframe
        ipureintro; omega
      · rw [decide_eq_false (by rw [hjZ]; omega)]
        have hjn : j = m.iStatus.length := by omega
        subst hjn
        simp only [Bool.false_eq_true, ↓reduceIte, ]
        wp_auto
        simp only [List.take_length, List.drop_length, List.map_nil, List.flatten_nil,
          List.nil_append, List.append_nil]
        iapply HΦ
        isplitl [AcceptorId Replica Instance Ballot IReplica IInstance IStatus Hrs His Hss]
        · iunfold ownValidateOK
          iexists rs, is, ss
          isplitl [AcceptorId Replica Instance Ballot IReplica IInstance IStatus]
          · iapply typedPointsto_combine _ _ _ Hnn
            simp only [TypedPointsto.typedPointstoDef]
            iframe AcceptorId Replica Instance Ballot IReplica IInstance IStatus
          isplitl [Hrs]
          · iunfold ownDeps
            iexact Hrs
          isplitl [His]
          · iunfold ownDeps
            iexact His
          iunfold ownDeps
          iexact Hss
        iapply wprog_finish _ _ _ _ _ _ _ (by simp [encValidateOK, encDeps, hvr, hvi, hvs])
          $$ Hw

theorem epaxos.Marshal.spec_validateOK : epaxos.Marshal.spec (GF := GF) MsgKind.validateOK := by
  intro l dq dq1 dq2 m hk
  cases m <;> simp [Msg.kind] at hk
  exact epaxos.ValidateOK.Marshal.wp_proof l dq dq1 dq2 _

end heap
end Perennial.github_com.imdea_software.swiftpaxos_epaxos
