/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/Message__PbModelDecode.lean`, by Löb induction over its
triple (`msgDecodeT`, `PbMsgDecCore.lean`): a `Responses` record is decoded by `PbModelDecode` itself,
through `PbModelDecodeField` (`msgDecodeField_core`, given the induction hypothesis). The loop over the
input, each iteration a tag (`pbcodec.ConsumeFieldTag`) and its value, is `msgDecodeInto_step`, as
`SnapshotMetadata`'s.
-/
module

public import Proof.go_etcd_io.raft.v3.PbMsgDecCore
public import Net.Spec.models_lab.pbcodec.ConsumeFieldTag

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

set_option goose.wp.extras true

/-- **`PbModelDecode`'s triple, by Löb induction.** -/
theorem raftpb.Message.msgDecode_loeb
    (wp_ConsumeFieldTag : models_lab.pbcodec.ConsumeFieldTag.spec (GF := GF) (hG := hG))
    (wp_ConsumeVarint : models_lab.pbcodec.ConsumeVarint.spec (GF := GF) (hG := hG))
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_CopyBytes : models_lab.pbcodec.CopyBytes.spec (GF := GF) (hG := hG))
    (wp_entDecode : raftpb.Entry.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_snapDecode : raftpb.Snapshot.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG)) :
    ⊢ msgDecodeT (GF := GF) := by
  iloeb as IH
  iunfold msgDecodeT
  iintro !> %l %c %b %dq %bs %depth %hlen
  wp_start as ⟨Hst, Hb⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  wp_if_destruct
  · iapply HΦ
    iframe Hb
    iexists c
    iframe Hst
    ipureintro
    simp
  · have Hdepth := Hif
    ihave HI : (∃ (c' : MsgT) (iw : w64), "Hst" ∷ msgDecSt l c' ∗ "i" ∷ i_ptr ↦ iw ∗
        "%Hinv" ∷ ⌜uint.nat iw ≤ bs.length ∧
          msgDecodeInto (uint.nat (depth - W64 1)) c bs = msgDecodeInto (uint.nat (depth - W64 1)) c' (bs.drop (uint.nat iw)) ∧
          msgLen c' + (bs.length - uint.nat iw) ≤ msgLen c + bs.length⌝ : IProp GF) $$ [Hst i]
    · iexists c, (W64 0)
      iframe
      ipureintro
      exact ⟨by word, by simp, by simp⟩
    wp_for HI
    obtain ⟨Hiw, Heq, Hlen'⟩ := Hinv
    wp_if_destruct
    · -- an iteration
      ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
      have hsu : sint.nat iw = uint.nat iw := by word
      have hlt : uint.nat iw < bs.length := by word
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by have := Hwf.2; omega⟩)]
      icases (ownSlice_split_all iw b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
      rw [hsu]
      wp_apply wp_ConsumeFieldTag $$ [$Hb2] as %num %typ %n %ok ⟨Hb2, %Hr⟩
      ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
      · iapply (ownSlice_split_all iw b dq bs ⟨by word, by word⟩).2
        rw [hsu]
        iframe
      have hne : bs.drop (uint.nat iw) ≠ [] := by
        intro e; have := congrArg List.length e; simp at this; omega
      have hstep := msgDecodeInto_step (uint.nat (depth - W64 1)) c' _ hne
      cases ht : EtcdGrove.Wire.readTag (2 ^ 29) (bs.drop (uint.nat iw)) with
      | none =>
        rw [ht] at Hr; subst Hr
        rw [ht] at hstep
        wp_auto
        wp_for_post
        iapply HΦ
        iframe
        ipureintro
        rw [ite_eq_right_of_eq_false _ _ (eq_false Hdepth), Heq, hstep]
      | some t =>
        obtain ⟨n2, w2, r1⟩ := t
        rw [ht] at Hr
        obtain ⟨rfl, hn2, hw2, hn⟩ := Hr
        rw [ht] at hstep
        simp only at hstep
        obtain ⟨hb1, hb2, hb3⟩ := EtcdGrove.Wire.readTag_bounds ht
        have hr1 := EtcdGrove.Wire.readTag_drop ht
        have hs1 := EtcdGrove.Wire.readTag_suffix ht
        have hrl : (bs.drop (uint.nat iw)).length = bs.length - uint.nat iw := List.length_drop
        have hi' : uint.nat (iw + n) = uint.nat iw + ((bs.drop (uint.nat iw)).length - r1.length) := by
          word
        have hdrop' : bs.drop (uint.nat (iw + n)) = r1 := by
          rw [hi', ← List.drop_drop, ← hr1]
        have hi'le : uint.nat (iw + n) ≤ bs.length := by rw [hi']; omega
        wp_auto
        wp_if_destruct
        · -- an end-group tag at a message's level
          have hw4 : w2 = 4 := by rw [← hw2]; rfl
          rw [ite_eq_left_of_eq_true _ _ (eq_true hw4)] at hstep
          wp_for_post
          iapply HΦ
          iframe
          ipureintro
          rw [ite_eq_right_of_eq_false _ _ (eq_false Hdepth), Heq, hstep]
        · have hw4 : w2 ≠ 4 := fun e => by apply Hif; rw [e] at hw2; word
          rw [ite_eq_right_of_eq_false _ _ (eq_false hw4)] at hstep
          have hsu' : sint.nat (iw + n) = uint.nat (iw + n) := by word
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by have := Hwf.2; omega⟩)]
          icases (ownSlice_split_all (iw + n) b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
          rw [hsu', hdrop']
          wp_auto
          wp_apply (msgDecodeField_core wp_ConsumeVarint wp_ConsumeBytes wp_CopyBytes wp_entDecode wp_snapDecode wp_SkipField wp_AppendTag l c' _ dq r1 num typ depth (by rw [hn2]; exact hb2)
            (by rw [hw2]; exact hb3) (by omega)) $$ [$IH $Hst $Hb2] as %k %ok2 ⟨Hb2, HR⟩
          ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
          · iapply (ownSlice_split_all (iw + n) b dq bs ⟨by word, by word⟩).2
            rw [hsu', hdrop']
            iframe
          rw [hn2, hw2]
          cases hrs : msgDecStep (uint.nat (depth - W64 1)) c' n2 w2 r1 with
          | none =>
            rw [hrs] at hstep
            simp only
            icases HR with ⟨%Hok2, %c'', Hst⟩
            subst Hok2
            wp_auto
            wp_for_post
            iapply HΦ
            iframe
            ipureintro
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hdepth), Heq, hstep]
          | some q =>
            obtain ⟨c'', r2⟩ := q
            rw [hrs] at hstep
            simp only
            icases HR with ⟨%Hok2, Hst⟩
            obtain ⟨rfl, hk⟩ := Hok2
            obtain ⟨hr2, hr2l⟩ := msgDecStep_drop hrs
            have hi'' : uint.nat (iw + n + k) = uint.nat (iw + n) + (r1.length - r2.length) := by
              rw [hi'] at hi'le ⊢
              have := congrArg List.length hdrop'
              simp only [List.length_drop] at this
              word
            wp_auto
            wp_for_post
            iframe
            iexists c'', (iw + n + k)
            iframe
            ipureintro
            have hcl := msgDecStep_len hrs
            have := congrArg List.length hdrop'
            simp only [List.length_drop] at this
            refine ⟨?_, ?_, ?_⟩
            · rw [hi'']
              omega
            · rw [Heq, hstep, hi'', ← List.drop_drop, hdrop', ← hr2]
            · rw [hi'']
              omega
    · -- the end of the input
      have hend : bs.drop (uint.nat iw) = [] := by
        apply List.drop_eq_nil_of_le; word
      iapply HΦ
      iframe
      ipureintro
      rw [ite_eq_right_of_eq_false _ _ (eq_false Hdepth), Heq, hend, msgDecodeInto_nil]
      exact ⟨rfl, rfl⟩


theorem raftpb.Message.PbModelDecode.wp_proof
    (wp_ConsumeFieldTag : models_lab.pbcodec.ConsumeFieldTag.spec (GF := GF) (hG := hG))
    (wp_ConsumeVarint : models_lab.pbcodec.ConsumeVarint.spec (GF := GF) (hG := hG))
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_CopyBytes : models_lab.pbcodec.CopyBytes.spec (GF := GF) (hG := hG))
    (wp_entDecode : raftpb.Entry.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_snapDecode : raftpb.Snapshot.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG)) :
    raftpb.Message.PbModelDecode.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs depth hlen
  iintro %Φ Hpre HΦ
  ihave #T := raftpb.Message.msgDecode_loeb wp_ConsumeFieldTag wp_ConsumeVarint wp_ConsumeBytes wp_CopyBytes wp_entDecode wp_snapDecode wp_SkipField wp_AppendTag
  iunfold msgDecodeT at T
  iapply T $$ %l %c %b %dq %bs %depth %hlen %Φ Hpre HΦ

end proof

end EtcdGrove
end Perennial
