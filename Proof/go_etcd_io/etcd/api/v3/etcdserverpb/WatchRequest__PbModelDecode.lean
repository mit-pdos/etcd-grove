/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/WatchRequest__PbModelDecode.lean` (#37 S4.3 batch G):
`RequestOp`'s loop (`RequestOp__PbModelDecode.lean`, batch E): `false` at depth 0, else its records one by one
by `PbModelDecodeField` at the same depth, the create member's filters and the input left within the bound
(`watchReqStep_flen`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelDecode
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchRequest
public import Net.Spec.models_lab.pbcodec.ConsumeFieldTag
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.go_etcd_io.raft.v3.PbEncLoop

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

/-! ## The triples at one depth -/

abbrev watchReqDecT (d : Nat) : Prop :=
  ∀ (l : Loc) (c : WatchReqC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64), uint.nat depth = d → watchReqFLen c + bs.length < 2 ^ 63 →
  {{ watchReqDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchRequest.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', watchReqDecSt l c' ∗
      ⌜match watchReqDecodeD d c bs with
        | none => ok = false
        | some c'' => ok = true ∧ c' = c''⌝ }}

abbrev watchReqLoopFieldT (d : Nat) : Prop :=
  ∀ (l : Loc) (c : WatchReqC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → uint.nat depth = d + 1 → watchReqFLen c + bs.length < 2 ^ 63 →
  {{ watchReqDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchRequest.ty
      @!! go!"PbModelDecodeField")) (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match watchReqStep d c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', watchReqDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ watchReqDecSt l c' }}

set_option goose.wp.extras true

theorem watchReqDec_decide_true {P : Prop} [Decidable P] (h : (#(decide P) : val) = #true) : P := by
  have := GoGlobalContext.intoVal_inj_bool h; simpa using this

theorem watchReqDec_decide_false {P : Prop} [Decidable P] (h : ¬ (#(decide P) : val) = #true) : ¬ P :=
  fun hp => h (by simp [hp])

theorem watchReqDecode_zero : watchReqDecT (GF := GF) (hG := hG) 0 := by
  intro l c b dq bs depth hdepth hflen
  wp_start as ⟨Hst, Hb⟩
  wp_auto
  wp_if_destruct
  all_goals first
    | (iapply HΦ
       iframe Hb
       iexists c
       iframe
       ipureintro; simp [watchReqDecodeD])
    | (exfalso; word)

set_option maxHeartbeats 400000000 in
theorem watchReqDecode_step
    (wp_ConsumeFieldTag : models_lab.pbcodec.ConsumeFieldTag.spec (GF := GF) (hG := hG))
    (d : Nat) (wp_F : watchReqLoopFieldT (GF := GF) (hG := hG) d) : watchReqDecT (GF := GF) (hG := hG) (d + 1) := by
  intro l c b dq bs depth hdepth hflen
  wp_start as ⟨Hst, Hb⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  wp_if_destruct
  · exfalso; word
  · have Hdepth := Hif
    ihave HI : (∃ (c' : WatchReqC) (iw : w64), "Hst" ∷ watchReqDecSt l c' ∗ "i" ∷ i_ptr ↦ iw ∗
        "%Hinv" ∷ ⌜uint.nat iw ≤ bs.length ∧
          watchReqDecodeD (d + 1) c bs = watchReqDecodeD (d + 1) c' (bs.drop (uint.nat iw)) ∧
          watchReqFLen c' + (bs.length - uint.nat iw) ≤ watchReqFLen c + bs.length⌝ : IProp GF) $$ [Hst i]
    · iexists c, (W64 0)
      iframe
      ipureintro
      exact ⟨by word, by simp, by simp⟩
    wp_for HI
    obtain ⟨Hiw, Heq, Hfl⟩ := Hinv
    wp_if_destruct
    · -- an iteration
      try replace Hif := watchReqDec_decide_true Hif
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
      have hstep := watchReqDecodeD_step d c' _ hne
      cases ht : EtcdGrove.Wire.readTag (2 ^ 29) (bs.drop (uint.nat iw)) with
      | none =>
        rw [ht] at Hr; subst Hr
        rw [ht] at hstep
        wp_auto
        wp_for_post
        iapply HΦ
        iframe
        ipureintro
        rw [Heq, hstep]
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
          rw [Heq, hstep]
        · have hw4 : w2 ≠ 4 := fun e => by apply Hif; rw [e] at hw2; word
          rw [ite_eq_right_of_eq_false _ _ (eq_false hw4)] at hstep
          have hsu' : sint.nat (iw + n) = uint.nat (iw + n) := by word
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by have := Hwf.2; omega⟩)]
          icases (ownSlice_split_all (iw + n) b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
          rw [hsu', hdrop']
          wp_auto
          wp_apply (wp_F l c' _ dq r1 num typ depth (by rw [hn2]; exact hb2)
            (by rw [hw2]; exact hb3) hdepth (by rw [hrl] at hs1; omega)) $$ [$Hst $Hb2] as %k %ok2 ⟨Hb2, HR⟩
          ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
          · iapply (ownSlice_split_all (iw + n) b dq bs ⟨by word, by word⟩).2
            rw [hsu', hdrop']
            iframe
          rw [hn2, hw2]
          cases hrs : watchReqStep d c' n2 w2 r1 with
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
            rw [Heq, hstep]
          | some q =>
            obtain ⟨c'', r2⟩ := q
            rw [hrs] at hstep
            simp only
            icases HR with ⟨%Hok2, Hst⟩
            obtain ⟨rfl, hk⟩ := Hok2
            obtain ⟨hr2, hr2l⟩ := watchReqStep_drop hrs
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
            refine ⟨?_, ?_, ?_⟩
            · rw [hi'']
              have := congrArg List.length hdrop'
              simp only [List.length_drop] at this
              omega
            · rw [Heq, hstep, hi'', ← List.drop_drop, hdrop', ← hr2]
            · rw [hi'']
              have := congrArg List.length hdrop'
              simp only [List.length_drop] at this
              have := watchReqStep_flen hrs
              omega
    · -- the end of the input
      try replace Hif := watchReqDec_decide_false Hif
      have hend : bs.drop (uint.nat iw) = [] := by
        apply List.drop_eq_nil_of_le; word
      iapply HΦ
      iframe
      ipureintro
      rw [Heq, hend, watchReqDecodeD_nil]
      exact ⟨rfl, rfl⟩

theorem WatchRequest.PbModelDecode.wp_proof
    (wp_ConsumeFieldTag : models_lab.pbcodec.ConsumeFieldTag.spec (GF := GF) (hG := hG))
    (wp_F : WatchRequest.PbModelDecodeField.spec (GF := GF) (hG := hG)) :
    WatchRequest.PbModelDecode.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs depth hflen
  rcases hd : uint.nat depth with _ | d
  · exact watchReqDecode_zero l c b dq bs depth hd hflen
  · exact watchReqDecode_step wp_ConsumeFieldTag d
      (fun l c b dq bs num typ depth' hnum htyp hd' hfl => by
        have h := wp_F l c b dq bs num typ depth' hnum htyp (by omega) hfl
        rwa [show uint.nat depth' - 1 = d by omega] at h)
      l c b dq bs depth hd hflen

end proof

end EtcdGrove
end Perennial
