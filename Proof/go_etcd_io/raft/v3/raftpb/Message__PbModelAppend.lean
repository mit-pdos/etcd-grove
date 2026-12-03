/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/Message__PbModelAppend.lean`, by induction over the message's
responses (a response is a smaller content: `MsgC.sizeOf_resp`), each appended by the method itself: each
field appends its part of `msgEncC` in field-number order (`msgEncParts`, `msgEncC_unfold`), each step
joined (`wp_join`) into the bytes so far (`msgEncPart2`, `msgEncLoopStep`): a scalar its tag and varint, each
entry (frozen, `entRoC`) its tag, its size `k` (`Entry.PbModelSize(cached)`) as a varint, its encoding
(`Entry.PbModelAppend`) and the check that it has `k` bytes; the snapshot likewise by its own methods
(its error returned as is), `Context` its tag and bytes, each response likewise by `Message.PbModelSize`
and this method (the induction hypothesis; its error returned as is); then the unknown fields. Uncached
every check passes (the size premise makes every `k` exact); cached a mismatch is the size-mismatch
error. As `Snapshot`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.Message__PbModelAppend
public import Spec.go_etcd_io.raft.v3.raftpb.Message__PbModelSize
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__PbModelSize
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__PbModelAppend
public import Spec.go_etcd_io.raft.v3.raftpb.Snapshot__PbModelSize
public import Spec.go_etcd_io.raft.v3.raftpb.Snapshot__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Net.Spec.models_lab.pbcodec.AppendBytes
public import Net.Spec.models_lab.pbcodec.EncodeBool
public import Batteries.Tactic.PermuteGoals

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3 Wire

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

set_option goose.wp.extras true

-- The field blocks are generated text: each `try` covers the cases where a step is or is not needed.
set_option linter.unreachableTactic false in
set_option maxHeartbeats 16000000 in
theorem raftpb.Message.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendVarint : models_lab.pbcodec.AppendVarint.spec (GF := GF) (hG := hG))
    (wp_AppendBytes : models_lab.pbcodec.AppendBytes.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_SizeE : raftpb.Entry.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_AppendE : raftpb.Entry.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_SizeS : raftpb.Snapshot.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_AppendS : raftpb.Snapshot.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_Size : raftpb.Message.PbModelSize.spec (GF := GF) (hG := hG)) :
    raftpb.Message.PbModelAppend.spec (GF := GF) (hG := hG) := by
  have key : ∀ (N : Nat) (c : MsgC), sizeOf c < N → ∀ (l : Loc) (dq dqe : DFrac) (cap : Bool)
      (b : GoSlice) (bs : List w8) (cached : Bool), msgSize c < 2 ^ 63 →
      {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ msgOwnCC (GF := GF) l dq dqe cap c ∗ b ↦* bs ∗
          ownSliceCap w8 b (DFrac.own 1) }}
        (App (App (Val (l @!! go.GoType.PointerType raftpb.Message.ty @!! go!"PbModelAppend"))
          (Val #b)) (Val #cached))
      {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
          msgOwnCC l dq dqe cap c ∗
          ((⌜err = GoInterface.nil⌝ ∗ b' ↦* (bs ++ msgEncC c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
              sliceKeep w8 b b') ∨
            ⌜cached = true ∧ err ≠ GoInterface.nil⌝) }} := by
    intro N
    induction N with
    | zero => intro c hc; omega
    | succ N IH =>
    intro c hc l dq dqe cap b bs cached hsz
    wp_start as ⟨Hm, Hb, Hbc⟩
    ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
    ihave Hk := sliceKeep_refl (V := w8) b Hwf
    ihave ⟨Hm, Hrs⟩ := (msgOwnCC_unfold l dq dqe cap c).1 $$ Hm
    iunfold msgPtsCC at Hm
    icases Hm with ⟨%pty, %pto, %pfr, %pte, %plt, %pix, %pco, %pvo, %prj, %prh, %es, %els, %ps, %cs, %rsl,
      %Hl, HTy, #CTy, HTo, #CTo, HFr, #CFr, HTe, #CTe, HLt, #CLt, HIx, #CIx, HCo, #CCo, HVo, #CVo,
      HRj, #CRj, HRh, #CRh, HE, He, #Hents, Hcap, HS, Hs, HC, #Cc, HR, Hr, #Hpb⟩
    ihave #Hpb0 := Hpb
    iunfold pbMsg at Hpb0
    icases Hpb0 with ⟨#Hinv, ⟨%us, #HU, #HUs⟩, %Huf⟩
    ihave %Hll := BigSepL2.bigSepL2_length $$ Hents
    ihave %Hel := ownSlice_len _ _ _ $$ He
    ihave %Hrl := ownSlice_len _ _ _ $$ Hr
    wp_auto
    simp only [decide_eq_false Hl]
    wp_auto
    have Hacc0 : bs = bs ++ ((msgEncParts c).take 0).flatten := by simp
    -- `Type` (part 0)
    wp_join iprop(∃ (bc : GoSlice) (acc : List w8), "b" ∷ b_ptr ↦ bc ∗ "m" ∷ m_ptr ↦ l ∗
          "HTy" ∷ l.[raftpb.Message, go!"Type"] ↦{dq} pty ∗ "Hb" ∷ bc ↦* acc ∗
          "Hbc" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc ∗
          "%Hacc" ∷ ⌜acc = bs ++ ((msgEncParts c).take 1).flatten⌝)
      at next with [b m HTy Hb Hbc Hk] as ⟨%bc1, %acc1, b, m, HTy, Hb, Hbc, Hk, %Hacc1⟩
    · rcases ho : c.f.type with _ | v
      · ihave #Hc := CTy
        iunfold optCell at Hc
        try simp only
        icases Hc with %Hp; subst Hp
        wp_auto
        wp_join_done
        iexists _, _
        iframe
        try (isplitr; · iexact Hk)
        ipureintro
        exact msgEncPartNil c 0 _ rfl (by rw [ho]; rfl) bs _ Hacc0
      · ihave #Hc := CTy
        iunfold optCell at Hc
        try simp only
        ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
        try wp_auto
        simp only [decide_eq_false Hp, Bool.not_false]
        wp_auto
        wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hbc] as %b1 ⟨Hb, Hbc, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
        wp_apply wp_AppendVarint $$ [$Hb $Hbc] as %b2 ⟨Hb, Hbc, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
        wp_join_done
        iexists _, _
        iframe
        try (isplitr; · iexact Hk)
        ipureintro
        refine msgEncPart2 c 0 _ rfl bs _ _ _ Hacc0 ?_
        rw [ho]; refine msgEncEnum v _ _ _ ?_ ?_ (enumNat_eq v) <;> first | rfl | decide | simp
    -- `To` (part 1)
    wp_join iprop(∃ (bc : GoSlice) (acc : List w8), "b" ∷ b_ptr ↦ bc ∗ "m" ∷ m_ptr ↦ l ∗
          "HTo" ∷ l.[raftpb.Message, go!"To"] ↦{dq} pto ∗ "Hb" ∷ bc ↦* acc ∗
          "Hbc" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc ∗
          "%Hacc" ∷ ⌜acc = bs ++ ((msgEncParts c).take 2).flatten⌝)
      at next with [b m HTo Hb Hbc Hk] as ⟨%bc2, %acc2, b, m, HTo, Hb, Hbc, Hk, %Hacc2⟩
    · rcases ho : c.f.to with _ | v
      · ihave #Hc := CTo
        iunfold optCell at Hc
        try simp only
        icases Hc with %Hp; subst Hp
        wp_auto
        wp_join_done
        iexists _, _
        iframe
        try (isplitr; · iexact Hk)
        ipureintro
        exact msgEncPartNil c 1 _ rfl (by rw [ho]; rfl) bs _ Hacc1
      · ihave #Hc := CTo
        iunfold optCell at Hc
        try simp only
        ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
        try wp_auto
        simp only [decide_eq_false Hp, Bool.not_false]
        wp_auto
        wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hbc] as %b1 ⟨Hb, Hbc, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
        wp_apply wp_AppendVarint $$ [$Hb $Hbc] as %b2 ⟨Hb, Hbc, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
        wp_join_done
        iexists _, _
        iframe
        try (isplitr; · iexact Hk)
        ipureintro
        refine msgEncPart2 c 1 _ rfl bs _ _ _ Hacc1 ?_
        rw [ho]; refine msgEncW64 2 _ _ v ?_ ?_ <;> first | rfl | decide | simp
    -- `From` (part 2)
    wp_join iprop(∃ (bc : GoSlice) (acc : List w8), "b" ∷ b_ptr ↦ bc ∗ "m" ∷ m_ptr ↦ l ∗
          "HFr" ∷ l.[raftpb.Message, go!"From"] ↦{dq} pfr ∗ "Hb" ∷ bc ↦* acc ∗
          "Hbc" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc ∗
          "%Hacc" ∷ ⌜acc = bs ++ ((msgEncParts c).take 3).flatten⌝)
      at next with [b m HFr Hb Hbc Hk] as ⟨%bc3, %acc3, b, m, HFr, Hb, Hbc, Hk, %Hacc3⟩
    · rcases ho : c.f.frm with _ | v
      · ihave #Hc := CFr
        iunfold optCell at Hc
        try simp only
        icases Hc with %Hp; subst Hp
        wp_auto
        wp_join_done
        iexists _, _
        iframe
        try (isplitr; · iexact Hk)
        ipureintro
        exact msgEncPartNil c 2 _ rfl (by rw [ho]; rfl) bs _ Hacc2
      · ihave #Hc := CFr
        iunfold optCell at Hc
        try simp only
        ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
        try wp_auto
        simp only [decide_eq_false Hp, Bool.not_false]
        wp_auto
        wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hbc] as %b1 ⟨Hb, Hbc, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
        wp_apply wp_AppendVarint $$ [$Hb $Hbc] as %b2 ⟨Hb, Hbc, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
        wp_join_done
        iexists _, _
        iframe
        try (isplitr; · iexact Hk)
        ipureintro
        refine msgEncPart2 c 2 _ rfl bs _ _ _ Hacc2 ?_
        rw [ho]; refine msgEncW64 3 _ _ v ?_ ?_ <;> first | rfl | decide | simp
    -- `Term` (part 3)
    wp_join iprop(∃ (bc : GoSlice) (acc : List w8), "b" ∷ b_ptr ↦ bc ∗ "m" ∷ m_ptr ↦ l ∗
          "HTe" ∷ l.[raftpb.Message, go!"Term"] ↦{dq} pte ∗ "Hb" ∷ bc ↦* acc ∗
          "Hbc" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc ∗
          "%Hacc" ∷ ⌜acc = bs ++ ((msgEncParts c).take 4).flatten⌝)
      at next with [b m HTe Hb Hbc Hk] as ⟨%bc4, %acc4, b, m, HTe, Hb, Hbc, Hk, %Hacc4⟩
    · rcases ho : c.f.term with _ | v
      · ihave #Hc := CTe
        iunfold optCell at Hc
        try simp only
        icases Hc with %Hp; subst Hp
        wp_auto
        wp_join_done
        iexists _, _
        iframe
        try (isplitr; · iexact Hk)
        ipureintro
        exact msgEncPartNil c 3 _ rfl (by rw [ho]; rfl) bs _ Hacc3
      · ihave #Hc := CTe
        iunfold optCell at Hc
        try simp only
        ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
        try wp_auto
        simp only [decide_eq_false Hp, Bool.not_false]
        wp_auto
        wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hbc] as %b1 ⟨Hb, Hbc, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
        wp_apply wp_AppendVarint $$ [$Hb $Hbc] as %b2 ⟨Hb, Hbc, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
        wp_join_done
        iexists _, _
        iframe
        try (isplitr; · iexact Hk)
        ipureintro
        refine msgEncPart2 c 3 _ rfl bs _ _ _ Hacc3 ?_
        rw [ho]; refine msgEncW64 4 _ _ v ?_ ?_ <;> first | rfl | decide | simp
    -- `LogTerm` (part 4)
    wp_join iprop(∃ (bc : GoSlice) (acc : List w8), "b" ∷ b_ptr ↦ bc ∗ "m" ∷ m_ptr ↦ l ∗
          "HLt" ∷ l.[raftpb.Message, go!"LogTerm"] ↦{dq} plt ∗ "Hb" ∷ bc ↦* acc ∗
          "Hbc" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc ∗
          "%Hacc" ∷ ⌜acc = bs ++ ((msgEncParts c).take 5).flatten⌝)
      at next with [b m HLt Hb Hbc Hk] as ⟨%bc5, %acc5, b, m, HLt, Hb, Hbc, Hk, %Hacc5⟩
    · rcases ho : c.f.logTerm with _ | v
      · ihave #Hc := CLt
        iunfold optCell at Hc
        try simp only
        icases Hc with %Hp; subst Hp
        wp_auto
        wp_join_done
        iexists _, _
        iframe
        try (isplitr; · iexact Hk)
        ipureintro
        exact msgEncPartNil c 4 _ rfl (by rw [ho]; rfl) bs _ Hacc4
      · ihave #Hc := CLt
        iunfold optCell at Hc
        try simp only
        ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
        try wp_auto
        simp only [decide_eq_false Hp, Bool.not_false]
        wp_auto
        wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hbc] as %b1 ⟨Hb, Hbc, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
        wp_apply wp_AppendVarint $$ [$Hb $Hbc] as %b2 ⟨Hb, Hbc, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
        wp_join_done
        iexists _, _
        iframe
        try (isplitr; · iexact Hk)
        ipureintro
        refine msgEncPart2 c 4 _ rfl bs _ _ _ Hacc4 ?_
        rw [ho]; refine msgEncW64 5 _ _ v ?_ ?_ <;> first | rfl | decide | simp
    -- `Index` (part 5)
    wp_join iprop(∃ (bc : GoSlice) (acc : List w8), "b" ∷ b_ptr ↦ bc ∗ "m" ∷ m_ptr ↦ l ∗
          "HIx" ∷ l.[raftpb.Message, go!"Index"] ↦{dq} pix ∗ "Hb" ∷ bc ↦* acc ∗
          "Hbc" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc ∗
          "%Hacc" ∷ ⌜acc = bs ++ ((msgEncParts c).take 6).flatten⌝)
      at next with [b m HIx Hb Hbc Hk] as ⟨%bc6, %acc6, b, m, HIx, Hb, Hbc, Hk, %Hacc6⟩
    · rcases ho : c.f.index with _ | v
      · ihave #Hc := CIx
        iunfold optCell at Hc
        try simp only
        icases Hc with %Hp; subst Hp
        wp_auto
        wp_join_done
        iexists _, _
        iframe
        try (isplitr; · iexact Hk)
        ipureintro
        exact msgEncPartNil c 5 _ rfl (by rw [ho]; rfl) bs _ Hacc5
      · ihave #Hc := CIx
        iunfold optCell at Hc
        try simp only
        ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
        try wp_auto
        simp only [decide_eq_false Hp, Bool.not_false]
        wp_auto
        wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hbc] as %b1 ⟨Hb, Hbc, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
        wp_apply wp_AppendVarint $$ [$Hb $Hbc] as %b2 ⟨Hb, Hbc, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
        wp_join_done
        iexists _, _
        iframe
        try (isplitr; · iexact Hk)
        ipureintro
        refine msgEncPart2 c 5 _ rfl bs _ _ _ Hacc5 ?_
        rw [ho]; refine msgEncW64 6 _ _ v ?_ ?_ <;> first | rfl | decide | simp
    ihave HI : (∃ (j : Nat) (bc : GoSlice) (acc : List w8) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗
        "b" ∷ b_ptr ↦ bc ∗ "e" ∷ e_ptr ↦ ev ∗ "He" ∷ es ↦*{dqe} els ∗ "%Hj" ∷ ⌜j ≤ c.f.entries.length⌝ ∗
        "Hb" ∷ bc ↦* acc ∗ "Hbc" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc ∗
        "%Hacc" ∷ ⌜acc = bs ++ ((msgEncParts c).take 6).flatten ++
          encFields (((c.f.entries.map entryEncC).take j).map fun e => (7, FVal.len e))⌝ : IProp GF)
        $$ [i b e He Hb Hbc Hk]
    · iexists 0, _, _, _
      iframe
      ipureintro
      exact ⟨by omega, msgEncLoopStart c 6 7 _ bs _ Hacc6⟩
    wp_for HI
    by_cases hj : j < c.f.entries.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j es.len Hel.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, els[j]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, c.f.entries[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => entRoC (GF := GF) a b) hx hen $$ Hents
      wp_apply (wp_load_slice_index (V := Loc) es (sint.Z (W64 (j : Int))) els dqe x h0) $$ [He] as He
      · iframe; ipureintro; rw [hsj]; exact hx
      try wp_auto
      wp_apply (wp_SizeE x en _ false) $$ [$Hx] as %k ⟨%Hkk, -⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      try wp_auto
      wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hbc] as %b1 ⟨Hb, Hbc, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
      wp_apply wp_AppendVarint $$ [$Hb $Hbc] as %b2 ⟨Hb, Hbc, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      wp_apply (wp_AppendE x en b2 _ _) $$ [$Hx $Hb $Hbc] as %b3 ⟨Hb, Hbc, Hk1⟩
      ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
      ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      have hlb : sint.Z b2.len + (entryEncC en).length = sint.Z b3.len := by
        obtain ⟨h2, h2'⟩ := Hb2l
        obtain ⟨h3, h3'⟩ := Hb3l
        simp only [List.length_append] at h2 h3
        have e2 : ((sint.nat b2.len : Nat) : Int) = sint.Z b2.len := Int.toNat_of_nonneg h2'
        have e3 : ((sint.nat b3.len : Nat) : Int) = sint.Z b3.len := Int.toNat_of_nonneg h3'
        omega
      by_cases hm : b3.len - b2.len = k
      · -- the element has `k` bytes: its prefix is right
        have huk := lenCheck b3.len b2.len k _ hlb Hb2l.2 hm
        simp only [hm, _root_.decide_true, Bool.not_true]
        wp_auto
        wp_for_post
        iframe
        iexists (j + 1), _, _, x
        rw [hw]
        iframe
        ipureintro
        refine ⟨hj, ?_⟩
        refine msgEncLoopStep c 6 7 _ rfl bs _ j _ (by simp [hen]) Hacc _ _ ?_
        refine msgEncSub 7 _ _ k _ ?_ ?_ huk <;> first | rfl | decide | simp
      · -- a mismatch: only cached
        simp only [hm, _root_.decide_false, Bool.not_false]
        wp_auto
        wp_alloc er as Her
        wp_auto
        wp_for_post
        iapply HΦ
        isplitl [HTy HTo HFr HTe HLt HIx HCo HVo HRj HRh HE He Hcap HS Hs HC HR Hr Hrs]
        ·
          iapply (msgOwnCC_unfold l dq dqe cap c).2
          iframe Hrs
          iapply (msgPtsCC_fold l dq dqe cap c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hl)
            $$ HTy CTy HTo CTo HFr CFr HTe CTe HLt CLt HIx CIx HCo CCo HVo CVo HRj CRj HRh CRh HE He Hents Hcap
              HS Hs HC Cc HR Hr Hpb
        iright
        ipureintro
        refine ⟨?_, by simp [interface.mkOk]⟩
        cases cached
        · exfalso
          have hk := Hkk (Or.inl rfl) (entrySize_lt c j en hen hsz)
          exact hm (lenCheck_ne b3.len b2.len k _ hlb Hb2l.2 (by rw [entryEncC_length]; exact hk))
        · rfl
    · have hc := rangeIdx_end j es.len Hel.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have Hacc7 := msgEncLoopEnd c 6 7 _ rfl bs acc j (by simp; omega) Hacc
      clear Hacc hj hc
      try wp_auto
      -- `Commit` (part 7)
      wp_join iprop(∃ (bc : GoSlice) (acc : List w8), "b" ∷ b_ptr ↦ bc ∗ "m" ∷ m_ptr ↦ l ∗
            "HCo" ∷ l.[raftpb.Message, go!"Commit"] ↦{dq} pco ∗ "Hb" ∷ bc ↦* acc ∗
            "Hbc" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc ∗
            "%Hacc" ∷ ⌜acc = bs ++ ((msgEncParts c).take 8).flatten⌝)
        at next with [b m HCo Hb Hbc Hk] as ⟨%bc8, %acc8, b, m, HCo, Hb, Hbc, Hk, %Hacc8⟩
      · rcases ho : c.f.commit with _ | v
        · ihave #Hc := CCo
          iunfold optCell at Hc
          try simp only
          icases Hc with %Hp; subst Hp
          wp_auto
          wp_join_done
          iexists _, _
          iframe
          try (isplitr; · iexact Hk)
          ipureintro
          exact msgEncPartNil c 7 _ rfl (by rw [ho]; rfl) bs _ Hacc7
        · ihave #Hc := CCo
          iunfold optCell at Hc
          try simp only
          ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
          try wp_auto
          simp only [decide_eq_false Hp, Bool.not_false]
          wp_auto
          wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hbc] as %b1 ⟨Hb, Hbc, Hk1⟩
          ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
          wp_apply wp_AppendVarint $$ [$Hb $Hbc] as %b2 ⟨Hb, Hbc, Hk1⟩
          ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
          wp_join_done
          iexists _, _
          iframe
          try (isplitr; · iexact Hk)
          ipureintro
          refine msgEncPart2 c 7 _ rfl bs _ _ _ Hacc7 ?_
          rw [ho]; refine msgEncW64 8 _ _ v ?_ ?_ <;> first | rfl | decide | simp
      -- the snapshot (part 8): a case split, its errors returned
      rcases ho : c.f.snapshot with _ | s
      on_goal 1 =>
        iunfold snapOptCC at Hs
        icases Hs with %Hp; subst Hp
        wp_auto
        ihave Hs : snapOptCC null dq c.f.snapshot $$ []
        · rw [ho]; iunfold snapOptCC; ipureintro; rfl
        have Hacc9 := msgEncPartNil c 8 _ rfl (by rw [ho]; rfl) bs _ Hacc8
        ihave HB : (∃ (bc : GoSlice) (acc : List w8), "b" ∷ b_ptr ↦ bc ∗ "Hb" ∷ bc ↦* acc ∗
            "Hbc" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc ∗
            "%Hacc" ∷ ⌜acc = bs ++ ((msgEncParts c).take 9).flatten⌝ : IProp GF) $$ [b Hb Hbc Hk]
        · iexists _, _; iframe; ipureintro; exact Hacc9
        clear Hacc9
        icases HB with ⟨%bc9, %acc9, b, Hb, Hbc, Hk, %Hacc9⟩
      on_goal 2 =>
        iunfold snapOptCC at Hs
        ihave %Hp := ownSnapCC_nn _ _ _ $$ Hs
        try wp_auto
        simp only [decide_eq_false Hp, Bool.not_false]
        wp_auto
        have hss : snapSize s < 2 ^ 63 := snapSize_lt c s ho hsz
        wp_apply (wp_SizeS ps dq s _) $$ [$Hs] as %k ⟨Hs, %Hkk⟩
        try wp_auto
        wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hbc] as %b1 ⟨Hb, Hbc, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
        wp_apply wp_AppendVarint $$ [$Hb $Hbc] as %b2 ⟨Hb, Hbc, Hk1⟩
        ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
        ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
        try wp_auto
        wp_apply (wp_AppendS ps dq s b2 _ _ hss) $$ [$Hs $Hb $Hbc] as %b3 %err ⟨Hs, Hres⟩
        ihave Hs : snapOptCC ps dq c.f.snapshot $$ [Hs]
        · rw [ho]; iunfold snapOptCC; iexact Hs
        icases Hres with (⟨%Herr, Hb, Hbc, Hk1⟩ | %Herr)
        rotate_left
        · -- the snapshot's own error (cached only), returned as is
          obtain ⟨hcd, hne⟩ := Herr
          cases err
          all_goals try (exact absurd rfl hne)
          simp only
          wp_auto
          iapply HΦ
          isplitl [HTy HTo HFr HTe HLt HIx HCo HVo HRj HRh HE He Hcap HS Hs HC HR Hr Hrs]
          ·
            iapply (msgOwnCC_unfold l dq dqe cap c).2
            iframe Hrs
            iapply (msgPtsCC_fold l dq dqe cap c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hl)
              $$ HTy CTy HTo CTo HFr CFr HTe CTe HLt CLt HIx CIx HCo CCo HVo CVo HRj CRj HRh CRh HE He Hents Hcap
                HS Hs HC Cc HR Hr Hpb
          iright
          ipureintro; exact ⟨hcd, hne⟩
        subst Herr
        ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
        ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
        wp_auto
        have hlb : sint.Z b2.len + (snapEncC s).length = sint.Z b3.len := by
          obtain ⟨h2, h2'⟩ := Hb2l
          obtain ⟨h3, h3'⟩ := Hb3l
          simp only [List.length_append] at h2 h3
          have e2 : ((sint.nat b2.len : Nat) : Int) = sint.Z b2.len := Int.toNat_of_nonneg h2'
          have e3 : ((sint.nat b3.len : Nat) : Int) = sint.Z b3.len := Int.toNat_of_nonneg h3'
          omega
        by_cases hm : b3.len - b2.len = k
        rotate_left
        · -- a mismatch: only cached
          simp only [hm, _root_.decide_false, Bool.not_false]
          wp_auto
          wp_alloc er as Her
          wp_auto
          iapply HΦ
          isplitl [HTy HTo HFr HTe HLt HIx HCo HVo HRj HRh HE He Hcap HS Hs HC HR Hr Hrs]
          ·
            iapply (msgOwnCC_unfold l dq dqe cap c).2
            iframe Hrs
            iapply (msgPtsCC_fold l dq dqe cap c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hl)
              $$ HTy CTy HTo CTo HFr CFr HTe CTe HLt CLt HIx CIx HCo CCo HVo CVo HRj CRj HRh CRh HE He Hents Hcap
                HS Hs HC Cc HR Hr Hpb
          iright
          ipureintro
          refine ⟨?_, by simp [interface.mkOk]⟩
          cases cached
          · exfalso
            have hk := Hkk rfl hss
            exact hm (lenCheck_ne b3.len b2.len k _ hlb Hb2l.2 (by rw [snapEncC_length]; exact hk))
          · rfl
        have huk := lenCheck b3.len b2.len k _ hlb Hb2l.2 hm
        simp only [hm, _root_.decide_true, Bool.not_true]
        wp_auto
        have Hacc9 : ((acc8 ++ Wire.tag 9 2) ++ varintEnc (uint.nat k)) ++ snapEncC s =
            bs ++ ((msgEncParts c).take 9).flatten := by
          refine msgEncPart3 c 8 _ rfl bs _ _ _ _ Hacc8 ?_
          rw [ho]; refine msgEncSubOpt 9 _ _ k _ ?_ ?_ huk <;> first | rfl | decide | simp
        ihave HB : (∃ (bc : GoSlice) (acc : List w8), "b" ∷ b_ptr ↦ bc ∗ "Hb" ∷ bc ↦* acc ∗
            "Hbc" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc ∗
            "%Hacc" ∷ ⌜acc = bs ++ ((msgEncParts c).take 9).flatten⌝ : IProp GF) $$ [b Hb Hbc Hk]
        · iexists _, _; iframe; ipureintro; exact Hacc9
        clear Hacc9
        icases HB with ⟨%bc9, %acc9, b, Hb, Hbc, Hk, %Hacc9⟩

      all_goals
        -- `Reject` (part 9)
        wp_join iprop(∃ (bc : GoSlice) (acc : List w8), "b" ∷ b_ptr ↦ bc ∗ "m" ∷ m_ptr ↦ l ∗
              "HRj" ∷ l.[raftpb.Message, go!"Reject"] ↦{dq} prj ∗ "Hb" ∷ bc ↦* acc ∗
              "Hbc" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc ∗
              "%Hacc" ∷ ⌜acc = bs ++ ((msgEncParts c).take 10).flatten⌝)
          at next with [b m HRj Hb Hbc Hk] as ⟨%bc10, %acc10, b, m, HRj, Hb, Hbc, Hk, %Hacc10⟩
        · rcases ho : c.f.reject with _ | v
          · ihave #Hc := CRj
            iunfold optCell at Hc
            try simp only
            icases Hc with %Hp; subst Hp
            wp_auto
            wp_join_done
            iexists _, _
            iframe
            try (isplitr; · iexact Hk)
            ipureintro
            exact msgEncPartNil c 9 _ rfl (by rw [ho]; rfl) bs _ Hacc9
          · ihave #Hc := CRj
            iunfold optCell at Hc
            try simp only
            ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
            try wp_auto
            simp only [decide_eq_false Hp, Bool.not_false]
            wp_auto
            wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hbc] as %b1 ⟨Hb, Hbc, Hk1⟩
            ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
            wp_apply wp_EncodeBool
            wp_apply wp_AppendVarint $$ [$Hb $Hbc] as %b2 ⟨Hb, Hbc, Hk1⟩
            ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
            wp_join_done
            iexists _, _
            iframe
            try (isplitr; · iexact Hk)
            ipureintro
            refine msgEncPart2 c 9 _ rfl bs _ _ _ Hacc9 ?_
            rw [ho]; refine msgEncBool v _ _ ?_ ?_ <;> first | rfl | decide | simp
        -- `RejectHint` (part 10)
        wp_join iprop(∃ (bc : GoSlice) (acc : List w8), "b" ∷ b_ptr ↦ bc ∗ "m" ∷ m_ptr ↦ l ∗
              "HRh" ∷ l.[raftpb.Message, go!"RejectHint"] ↦{dq} prh ∗ "Hb" ∷ bc ↦* acc ∗
              "Hbc" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc ∗
              "%Hacc" ∷ ⌜acc = bs ++ ((msgEncParts c).take 11).flatten⌝)
          at next with [b m HRh Hb Hbc Hk] as ⟨%bc11, %acc11, b, m, HRh, Hb, Hbc, Hk, %Hacc11⟩
        · rcases ho : c.f.rejectHint with _ | v
          · ihave #Hc := CRh
            iunfold optCell at Hc
            try simp only
            icases Hc with %Hp; subst Hp
            wp_auto
            wp_join_done
            iexists _, _
            iframe
            try (isplitr; · iexact Hk)
            ipureintro
            exact msgEncPartNil c 10 _ rfl (by rw [ho]; rfl) bs _ Hacc10
          · ihave #Hc := CRh
            iunfold optCell at Hc
            try simp only
            ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
            try wp_auto
            simp only [decide_eq_false Hp, Bool.not_false]
            wp_auto
            wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hbc] as %b1 ⟨Hb, Hbc, Hk1⟩
            ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
            wp_apply wp_AppendVarint $$ [$Hb $Hbc] as %b2 ⟨Hb, Hbc, Hk1⟩
            ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
            wp_join_done
            iexists _, _
            iframe
            try (isplitr; · iexact Hk)
            ipureintro
            refine msgEncPart2 c 10 _ rfl bs _ _ _ Hacc10 ?_
            rw [ho]; refine msgEncW64 11 _ _ v ?_ ?_ <;> first | rfl | decide | simp
        -- `Context` (part 11)
        wp_join iprop(∃ (bc : GoSlice) (acc : List w8), "b" ∷ b_ptr ↦ bc ∗ "m" ∷ m_ptr ↦ l ∗
              "HC" ∷ l.[raftpb.Message, go!"Context"] ↦{dq} cs ∗ "Hb" ∷ bc ↦* acc ∗
              "Hbc" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc ∗
              "%Hacc" ∷ ⌜acc = bs ++ ((msgEncParts c).take 12).flatten⌝)
          at next with [b m HC Hb Hbc Hk] as ⟨%bc12, %acc12, b, m, HC, Hb, Hbc, Hk, %Hacc12⟩
        · rcases ho : c.f.context with _ | d
          · ihave #Hc := Cc
            iunfold bytesC at Hc
            try simp only
            icases Hc with %Hp; subst Hp
            wp_auto
            wp_join_done
            iexists _, _
            iframe
            try (isplitr; · iexact Hk)
            ipureintro
            exact msgEncPartNil c 11 _ rfl (by rw [ho]; rfl) bs _ Hacc11
          · ihave #Hc := Cc
            iunfold bytesC at Hc
            try simp only
            icases Hc with ⟨%Hp, #Hd⟩
            try wp_auto
            simp only [Hp, _root_.decide_false, Bool.not_false]
            wp_auto
            wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hbc] as %b1 ⟨Hb, Hbc, Hk1⟩
            ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
            wp_apply wp_AppendBytes $$ [$Hb $Hbc $Hd] as %b2 ⟨Hb, Hbc, -, Hk1⟩
            ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
            wp_join_done
            iexists _, _
            iframe
            try (isplitr; · iexact Hk)
            ipureintro
            refine msgEncPart2 c 11 _ rfl bs _ _ _ Hacc11 ?_
            rw [ho]; refine msgEncBytes _ _ _ ?_ ?_ <;> first | rfl | decide | simp
        -- `Vote` (part 12)
        wp_join iprop(∃ (bc : GoSlice) (acc : List w8), "b" ∷ b_ptr ↦ bc ∗ "m" ∷ m_ptr ↦ l ∗
              "HVo" ∷ l.[raftpb.Message, go!"Vote"] ↦{dq} pvo ∗ "Hb" ∷ bc ↦* acc ∗
              "Hbc" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc ∗
              "%Hacc" ∷ ⌜acc = bs ++ ((msgEncParts c).take 13).flatten⌝)
          at next with [b m HVo Hb Hbc Hk] as ⟨%bc13, %acc13, b, m, HVo, Hb, Hbc, Hk, %Hacc13⟩
        · rcases ho : c.f.vote with _ | v
          · ihave #Hc := CVo
            iunfold optCell at Hc
            try simp only
            icases Hc with %Hp; subst Hp
            wp_auto
            wp_join_done
            iexists _, _
            iframe
            try (isplitr; · iexact Hk)
            ipureintro
            exact msgEncPartNil c 12 _ rfl (by rw [ho]; rfl) bs _ Hacc12
          · ihave #Hc := CVo
            iunfold optCell at Hc
            try simp only
            ihave %Hp := typedPointsto_not_null _ _ _ $$ Hc
            try wp_auto
            simp only [decide_eq_false Hp, Bool.not_false]
            wp_auto
            wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hbc] as %b1 ⟨Hb, Hbc, Hk1⟩
            ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
            wp_apply wp_AppendVarint $$ [$Hb $Hbc] as %b2 ⟨Hb, Hbc, Hk1⟩
            ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
            wp_join_done
            iexists _, _
            iframe
            try (isplitr; · iexact Hk)
            ipureintro
            refine msgEncPart2 c 12 _ rfl bs _ _ _ Hacc12 ?_
            rw [ho]; refine msgEncW64 13 _ _ v ?_ ?_ <;> first | rfl | decide | simp
        ihave HI : (∃ (j : Nat) (bc : GoSlice) (acc : List w8) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗
            "b" ∷ b_ptr ↦ bc ∗ "e" ∷ e_ptr ↦ ev ∗ "Hr" ∷ rsl ↦*{dq} c.resps.map Prod.fst ∗ "Hrs" ∷ respsOwnCC dq c.resps ∗ "%Hj" ∷ ⌜j ≤ c.resps.length⌝ ∗
            "Hb" ∷ bc ↦* acc ∗ "Hbc" ∷ ownSliceCap w8 bc (DFrac.own 1) ∗ "Hk" ∷ sliceKeep w8 b bc ∗
            "%Hacc" ∷ ⌜acc = bs ++ ((msgEncParts c).take 13).flatten ++
              encFields (((c.resps.map fun r => msgEncC r.2).take j).map fun e => (14, FVal.len e))⌝ : IProp GF)
            $$ [i b e Hr Hrs Hb Hbc Hk]
        · iexists 0, _, _, _
          iframe
          ipureintro
          exact ⟨by omega, msgEncLoopStart c 13 14 _ bs _ Hacc13⟩
        wp_for HI
        by_cases hj : j < c.resps.length
        · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j rsl.len Hrl.2 (by simp at Hrl; omega)
          simp only [decide_eq_true hc, ↓reduceIte]
          try simp only [_root_.decide_true, ↓reduceIte]
          wp_auto
          simp only [h0, hc, _root_.and_self, ↓reduceIte]
          obtain ⟨⟨p, r⟩, hpr⟩ : ∃ pr, c.resps[j]? = some pr := ⟨_, List.getElem?_eq_getElem hj⟩
          have hx : (c.resps.map Prod.fst)[j]? = some p := by simp [hpr]
          have hrs : msgSize r < 2 ^ 63 := respSize_lt c j p r hpr hsz
          ihave ⟨Hx, Hback⟩ := respsOwnCC_acc dq c.resps j p r hpr $$ Hrs
          wp_apply (wp_load_slice_index (V := Loc) rsl (sint.Z (W64 (j : Int))) _ dq p h0) $$ [Hr] as Hr
          · iframe; ipureintro; rw [hsj]; exact hx
          try wp_auto
          wp_apply (wp_Size p dq dq false r _) $$ [$Hx] as %k ⟨Hx, %Hkk⟩
          try wp_auto
          wp_apply (wp_AppendTag _ _ _ _ (by word) (by word)) $$ [$Hb $Hbc] as %b1 ⟨Hb, Hbc, Hk1⟩
          ihave Hk := sliceKeep_trans b _ b1 Hwf.1 $$ [$Hk $Hk1]
          wp_apply wp_AppendVarint $$ [$Hb $Hbc] as %b2 ⟨Hb, Hbc, Hk1⟩
          ihave Hk := sliceKeep_trans b _ b2 Hwf.1 $$ [$Hk $Hk1]
          ihave %Hb2l := ownSlice_len _ _ _ $$ Hb
          try wp_auto
          wp_apply (IH r (by have := MsgC.sizeOf_resp' hpr; omega) p dq dq false b2 _ _ hrs) $$ [$Hx $Hb $Hbc]
            as %b3 %err ⟨Hx, Hres⟩
          ihave Hrs := Hback $$ Hx
          icases Hres with (⟨%Herr, Hb, Hbc, Hk1⟩ | %Herr)
          rotate_left
          · -- the response's own error (cached only), returned as is
            obtain ⟨hcd, hne⟩ := Herr
            cases err
            all_goals try (exact absurd rfl hne)
            simp only
            wp_auto
            wp_for_post
            iapply HΦ
            isplitl [HTy HTo HFr HTe HLt HIx HCo HVo HRj HRh HE He Hcap HS Hs HC HR Hr Hrs]
            ·
              iapply (msgOwnCC_unfold l dq dqe cap c).2
              iframe Hrs
              iapply (msgPtsCC_fold l dq dqe cap c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hl)
                $$ HTy CTy HTo CTo HFr CFr HTe CTe HLt CLt HIx CIx HCo CCo HVo CVo HRj CRj HRh CRh HE He Hents Hcap
                  HS Hs HC Cc HR Hr Hpb
            iright
            ipureintro; exact ⟨hcd, hne⟩
          subst Herr
          ihave Hk := sliceKeep_trans b _ b3 Hwf.1 $$ [$Hk $Hk1]
          ihave %Hb3l := ownSlice_len _ _ _ $$ Hb
          try wp_auto
          have hlb : sint.Z b2.len + (msgEncC r).length = sint.Z b3.len := by
            obtain ⟨h2, h2'⟩ := Hb2l
            obtain ⟨h3, h3'⟩ := Hb3l
            simp only [List.length_append] at h2 h3
            have e2 : ((sint.nat b2.len : Nat) : Int) = sint.Z b2.len := Int.toNat_of_nonneg h2'
            have e3 : ((sint.nat b3.len : Nat) : Int) = sint.Z b3.len := Int.toNat_of_nonneg h3'
            omega
          by_cases hm : b3.len - b2.len = k
          · -- the element has `k` bytes: its prefix is right
            have huk := lenCheck b3.len b2.len k _ hlb Hb2l.2 hm
            simp only [hm, _root_.decide_true, Bool.not_true]
            wp_auto
            wp_for_post
            iframe
            iexists (j + 1), _, _, p
            rw [hw]
            iframe
            ipureintro
            refine ⟨hj, ?_⟩
            refine msgEncLoopStep c 13 14 _ rfl bs _ j _ (by simp [hpr]) Hacc _ _ ?_
            refine msgEncSub 14 _ _ k _ ?_ ?_ huk <;> first | rfl | decide | simp
          · -- a mismatch: only cached
            simp only [hm, _root_.decide_false, Bool.not_false]
            wp_auto
            wp_alloc er as Her
            wp_auto
            wp_for_post
            iapply HΦ
            isplitl [HTy HTo HFr HTe HLt HIx HCo HVo HRj HRh HE He Hcap HS Hs HC HR Hr Hrs]
            ·
              iapply (msgOwnCC_unfold l dq dqe cap c).2
              iframe Hrs
              iapply (msgPtsCC_fold l dq dqe cap c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hl)
                $$ HTy CTy HTo CTo HFr CFr HTe CTe HLt CLt HIx CIx HCo CCo HVo CVo HRj CRj HRh CRh HE He Hents Hcap
                  HS Hs HC Cc HR Hr Hpb
            iright
            ipureintro
            refine ⟨?_, by simp [interface.mkOk]⟩
            cases cached
            · exfalso
              have hk := Hkk rfl hrs
              exact hm (lenCheck_ne b3.len b2.len k _ hlb Hb2l.2 (by rw [msgEncC_length]; exact hk))
            · rfl
        · have hc := rangeIdx_end j rsl.len Hrl.2 (by simp at Hrl; omega) (by simp at Hrl; omega)
          simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
          have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
          try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
          have Hacc14 := msgEncLoopEnd c 13 14 _ rfl bs acc j (by simp; omega) Hacc
          clear Hacc hj hc
          try wp_auto

              -- the unknown fields, then the result
              wp_apply wp_slice_append_keep $$ [$Hb $Hbc $HUs] as %b9 ⟨Hb, Hbc, -, Hk1⟩
              ihave Hk := sliceKeep_trans b _ b9 Hwf.1 $$ [$Hk $Hk1]
              try wp_auto
              iapply HΦ
              isplitr [Hb Hbc Hk]
              ·
                iapply (msgOwnCC_unfold l dq dqe cap c).2
                iframe Hrs
                iapply (msgPtsCC_fold l dq dqe cap c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hl)
                  $$ HTy CTy HTo CTo HFr CFr HTe CTe HLt CLt HIx CIx HCo CCo HVo CVo HRj CRj HRh CRh HE He Hents Hcap
                    HS Hs HC Cc HR Hr Hpb
              ileft
              rw [← msgEncAll c bs _ Hacc14]
              iframe
              try (ipureintro; rfl)

  intro l dq dqe cap c b bs cached hsz
  exact key _ c (Nat.lt_succ_self _) l dq dqe cap b bs cached hsz

end proof

end EtcdGrove
end Perennial
