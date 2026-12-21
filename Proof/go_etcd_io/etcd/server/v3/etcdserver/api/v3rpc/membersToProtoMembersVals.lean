/- Convert one owned clone per iteration. The loop owns the unread input suffix
and the output slice, with the converted prefix frozen at its protobuf values. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.membersToProtoMembersVals

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

private theorem take_set_next (ps : List Loc) (n : Nat) (p : Loc) (hn : n < ps.length) :
    (ps.set n p).take (n + 1) = ps.take n ++ [p] := by
  rw [List.take_add_one, List.take_set, List.set_eq_of_length_le (by simp; omega)]
  simp [hn]

theorem v3rpc.membersToProtoMembers.wp_proofVals :
    v3rpc.membersToProtoMembers.specVals (GF := GF) (hG := hG) := by
  intro sl l
  wp_start as ⟨Hsl, Hown⟩
  ihave %Hsll := ownSlice_len $$ Hsl
  simp only [List.length_map] at Hsll
  wp_auto
  wp_apply (wp_slice_make2 (V := Loc) sl.len) as %psl ⟨Hpsl, -⟩
  · ipureintro; word
  ihave %Hpl := ownSlice_len $$ Hpsl
  rename_i iu_ptr
  irename : (iu_ptr ↦ zero_val w64 : IProp GF) => Hiu
  ihave IH : iprop(∃ (n k : w64) (ps : List Loc),
      "i" ∷ i_ptr ↦ n ∗ "Hiu" ∷ iu_ptr ↦ k ∗ "Hsl" ∷ sl ↦* l.map Prod.fst ∗
      "Hown" ∷ ([∗list] m ∈ l.drop (sint.nat n), membership.memberOwnV m.1 m.2) ∗
      "Hdone" ∷ ([∗list] p;v ∈ ps.take (sint.nat n);
        (l.take (sint.nat n)).map (fun x => v3rpc.protoMember x.2), memberRoC p v) ∗
      "Hpsl" ∷ psl ↦* ps ∗ "%Hps" ∷ ⌜ps.length = l.length⌝ ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ (l.length : Int)⌝) $$ [i Hiu Hsl Hown Hpsl]
  · iexists W64 0, _, _
    simp only [named, show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.drop_zero, List.map_nil]
    iframe
    isplitr
    · iapply BigSepL2.bigSepL2_nil.2; itrivial
    ipureintro
    simp only [List.length_replicate]
    exact ⟨by word, by word, by word⟩
  wp_for IH
  wp_if_destruct
  · have Hlt : sint.nat n < l.length := by word
    obtain ⟨x, hx⟩ : ∃ x, l[sint.nat n]? = some x := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hm0 : (l.map Prod.fst)[sint.nat n]? = some x.1 := by rw [List.getElem?_map, hx]; rfl
    have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len := ⟨Hn.1, Hif⟩
    rw [List.drop_eq_getElem_cons Hlt, (List.getElem?_eq_some_iff.1 hx).2]
    icases BigSepL.bigSepL_cons.1 $$ Hown with ⟨Hm, Hown⟩
    iunfold membership.memberOwnV at Hm
    icases Hm with ⟨%Hmn, %pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus⟩
    -- The range and five field selections read the same slice element.
    iterate 6 (
      rw [ite_eq_left Hbnd]
      wp_apply wp_load_slice_index sl (sint.Z n) _ (DFrac.own 1) x.1 Hn.1 $$ [Hsl] as Hsl
      · iframe; ipureintro; exact Hm0
      try wp_auto)
    have hpl : sint.Z n < (ps.length : Int) := by rw [Hps]; word
    have Hbp : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z psl.len := by
      simp only [List.length_replicate] at Hpl; exact ⟨Hn.1, by word⟩
    rw [ite_eq_left Hbp]
    -- Freeze the new literal and the two slices shared with the source clone.
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ «$r0»
    iStructNamed «$r0»
    ipersist ID; ipersist Name; ipersist PeerURLs; ipersist ClientURLs; ipersist IsLearner
    ipersist Hpus; ipersist Hcus
    ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
    · iapply ownSlice_nil
    imod pbMsg_alloc etcdserverpb.Member «$r0_ptr» _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [state sizeCache unknownFields Hnil] with #Hpb
    · iframe
    ihave #Hnew : memberRoC «$r0_ptr» (v3rpc.protoMember x.2) $$ []
    · unfold memberRoC memberCells memberFields v3rpc.protoMember
      isplitr
      · ipureintro; exact Hnn
      isplitr
      · iexists pu, cu
        iframe #
      iframe Hpb
      ipureintro; exact ufWire_nil _
    wp_apply (wp_store_slice_index psl (sint.Z n) ps _) $$ [$Hpsl] as Hpsl
    · ipureintro; exact ⟨Hn.1, hpl⟩
    (try wp_auto)
    wp_for_post
    iframe
    iexists n + W64 1, _, _
    simp only [named]
    iframe
    have hnext : sint.nat (n + W64 1) = sint.nat n + 1 := by word
    rw [hnext, take_set_next ps (sint.nat n) _ (by omega), List.take_add_one (l := l),
      hx, List.map_append, Option.toList_some, List.map_singleton]
    iframe Hown
    isplitl [Hdone]
    · iapply BigSepL2.bigSepL2_snoc.2
      iframe Hdone Hnew
    ipureintro
    exact ⟨by simpa using Hps, by word, by word⟩
  · have hn : sint.nat n = l.length := by word
    iapply HΦ
    iunfold v3rpc.protoMembersAt
    simp only [List.map_map, Function.comp_def]
    iexists ps
    iframe Hpsl
    rw [hn, List.take_length, List.take_of_length_le (by omega : ps.length ≤ l.length)]
    iexact Hdone
end proof

end EtcdGrove
end Perennial
