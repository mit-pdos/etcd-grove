/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/WatchCreateRequest__PbModelDecodeField.lean`: split first on which record it is (a known
field at its wire type, or another), then step the code. `filters` takes both forms: a varint record appends
its value; a packed record (`pbcodec.ConsumeBytes`) counts its bytes below `0x80`, copies the list into a
slice of that much more capacity if any, then appends each `pbcodec.ConsumeVarint` value (`packedVarints_step`):
raft's `ConfState` `Voters` block, at `int32`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelDecodeField
public import Net.Spec.models_lab.pbcodec.ConsumeVarint
public import Net.Spec.models_lab.pbcodec.ConsumeBytes
public import Net.Spec.models_lab.pbcodec.CopyBytesOrNil
public import Net.Spec.models_lab.pbcodec.SkipField
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Proof.go_etcd_io.raft.v3.PbConfStateDec

@[expose] public section

-- Build speed: the unused-variables linter cost 0.5s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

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

/-- The unknown record's bounds (standalone: `word` inside the long proof left an auxiliary lemma the
kernel refused, `notes/decisions.md` "stage S3d"). -/
theorem wcr_unk_facts (k : w64) (b : GoSlice) (bs r : List w8) (hk : uint.nat k = bs.length - r.length)
    (Hwf : 0 ≤ sint.Z b.len ∧ sint.Z b.len ≤ sint.Z b.cap) (Hbl : bs.length = sint.nat b.len ∧ 0 ≤ sint.Z b.len) :
    sint.nat k = bs.length - r.length ∧ 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z k ∧ sint.Z k ≤ sint.Z b.cap ∧
      0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z b.len := by
  refine ⟨by word, by word, by word, by word, by word, by word⟩

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem WatchCreateRequest.PbModelDecodeField.wp_proof
    (wp_ConsumeVarint : models_lab.pbcodec.ConsumeVarint.spec (GF := GF) (hG := hG))
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_CopyBytesOrNil : models_lab.pbcodec.CopyBytesOrNil.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG)) :
    WatchCreateRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) := by
  intro l c b dq bs num typ depth hnum htyp hlen
  wp_start as ⟨Hst, Hb⟩
  iunfold watchCreateReqDecSt at Hst
  icases Hst with ⟨%sv, Hl, HB1, HB2, HB3, HB3c, %Hs, Hu, Hucap⟩
  obtain ⟨N, hN⟩ : ∃ N, uint.nat num = N := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, uint.nat typ = T := ⟨_, rfl⟩
  rw [hN, hT]
  have hw0 : uint.nat (W64 0) = 0 := rfl
  have hw1 : uint.nat (W64 1) = 1 := rfl
  have hw2 : uint.nat (W64 2) = 2 := rfl
  have hw3 : uint.nat (W64 3) = 3 := rfl
  have hw4 : uint.nat (W64 4) = 4 := rfl
  have hw5 : uint.nat (W64 5) = 5 := rfl
  have hw6 : uint.nat (W64 6) = 6 := rfl
  have hw7 : uint.nat (W64 7) = 7 := rfl
  have hw8 : uint.nat (W64 8) = 8 := rfl
  wp_auto
  repeat' wp_if_destruct
  all_goals first
    | -- a path the `if`s exclude (`¬ W64 5 = W64 5`)
      contradiction
    | -- a `bytes` field: the bytes, copied (nil if empty)
      (have hN' : N = 1 ∨ N = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8] at hT; omega
       subst hT'
       rw [watchCreateReqStep_len c N hN']
       wp_apply wp_ConsumeBytes $$ [$Hb] as %s %n %ok Hr
       cases hrl : EtcdGrove.Wire.readLen bs with
       | none =>
         simp only [hrl]
         icases Hr with ⟨%Hok, Hb⟩
         subst Hok
         wp_auto
         iapply HΦ
         simp only [Option.map_none]
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists c
         unfold watchCreateReqDecSt
         iexists sv
         iframe
         ipureintro; exact Hs
       | some p =>
         obtain ⟨body, r⟩ := p
         simp only [hrl]
         icases Hr with ⟨%Hok, Hbody, Hw⟩
         obtain ⟨rfl, hn⟩ := Hok
         wp_auto
         wp_apply wp_CopyBytesOrNil $$ [$Hbody] as %s2 ⟨Hs2, Hbody, -⟩
         ihave Hb := Hw $$ Hbody
         try wp_auto
         iapply HΦ
         simp only [Option.map_some]
         iframe Hb
         isplitr
         · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
         unfold watchCreateReqDecSt
         subst N
         simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, watchCreateReqApplyT]
         iexists _
         iframe Hl
         iframe
         ipureintro; exact Hs)
    | -- a varint field
      (have hN' : N = 3 ∨ N = 4 ∨ N = 6 ∨ N = 7 ∨ N = 8 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8] at hN; omega
       have hT' : T = 0 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8] at hT; omega
       subst hT'
       rw [watchCreateReqStep_var c N hN']
       wp_apply wp_ConsumeVarint $$ [$Hb] as %x %n %ok ⟨Hb, %Hr⟩
       cases hrv : EtcdGrove.Wire.readVarint bs with
       | none =>
         rw [hrv] at Hr; subst Hr
         wp_auto
         iapply HΦ
         simp only [Option.map_none]
         iframe Hb
         isplitr
         · ipureintro; first | rfl | trivial
         iexists c
         unfold watchCreateReqDecSt
         iexists sv
         iframe
         ipureintro; exact Hs
       | some p =>
         obtain ⟨xv, r⟩ := p
         rw [hrv] at Hr
         obtain ⟨rfl, hx, hn⟩ := Hr
         have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
         have hxv32 : W32 (uint.Z x) = BitVec.ofNat 32 xv := by
           rw [← hx]; simp only [W32, uint.Z, uint.nat]; exact BitVec.ofInt_natCast _ _
         have hxz : (x = W64 0) ↔ (xv = 0) := by
           rw [← hx]; constructor
           · intro h; subst h; rfl
           · intro h; word
         try wp_auto
         iapply HΦ
         simp only [Option.map_some]
         iframe Hb
         isplitr
         · ipureintro; first | exact ⟨rfl, hn⟩ | exact ⟨trivial, hn⟩
         unfold watchCreateReqDecSt
         subst N
         simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, watchCreateReqApplyT]
         iexists _
         iframe Hl
         iframe
         try (ipureintro
              first
                | exact hxv
                | (simp only [hxv, hxv32] at Hs ⊢
                   simp_all)))
    | -- `filters`, a varint: its value appended
      (have hN' : N = 5 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8] at hN; omega
       have hT' : T = 0 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8] at hT; omega
       subst hN' hT'
       wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
       rw [watchCreateReqStep_f0]
       cases hrv : EtcdGrove.Wire.readVarint bs with
       | none =>
         rw [hrv] at Hr; subst Hr
         wp_auto
         iapply HΦ
         simp only [Option.map_none]
         iframe Hb
         isplitr
         · ipureintro; trivial
         iexists c
         unfold watchCreateReqDecSt
         iexists sv
         iframe
         ipureintro; exact Hs
       | some q =>
         obtain ⟨xv, r⟩ := q
         rw [hrv] at Hr
         obtain ⟨rfl, hx, hk⟩ := Hr
         wp_auto
         have hxv32 : W32 (uint.Z x) = BitVec.ofNat 32 xv := by
           rw [← hx]; simp only [W32, uint.Z, uint.nat]; exact BitVec.ofInt_natCast _ _
         wp_apply wp_slice_literal (V := w32) [W32 (uint.Z x)]
         isplitr
         · ipureintro; rfl
         iintro %sl1 ⟨Hsl1, -⟩
         wp_apply wp_slice_append $$ [$HB3 $HB3c $Hsl1] as %sl' ⟨HB3, HB3c, -⟩
         iapply HΦ
         simp only [Option.map_some]
         iframe Hb
         isplitr
         · ipureintro; simp [hk]
         unfold watchCreateReqDecSt
         iexists _
         iframe Hl
         rw [← hxv32]
         iframe
         ipureintro; exact Hs)
    | -- `filters`, packed: the bytes below `0x80` counted, the list copied into a slice of that much more capacity
      -- (if any), then a loop of `pbcodec.ConsumeVarint` appending each value (`packedVarints_step`)
      (have hN' : N = 5 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8] at hN; omega
       have hT' : T = 2 := by simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8] at hT; omega
       subst hN' hT'
       wp_apply wp_ConsumeBytes $$ [$Hb] as %pv %k %ok HR
       rw [watchCreateReqStep_f2]
       cases hrl : EtcdGrove.Wire.readLen bs with
       | none =>
         simp only [Option.bind_none]
         icases HR with ⟨%Hok, Hb⟩
         subst Hok
         wp_auto
         iapply HΦ
         iframe Hb
         isplitr
         · ipureintro; trivial
         iexists c
         unfold watchCreateReqDecSt
         iexists sv
         iframe
         try (ipureintro; exact Hs)
       | some q =>
         obtain ⟨body, r⟩ := q
         simp only [Option.bind_some]
         icases HR with ⟨%Hok, Hs, Hw⟩
         obtain ⟨rfl, hk⟩ := Hok
         have hbl : body.length ≤ bs.length := by
           obtain ⟨m, r0, hv, hm, hb, -⟩ := EtcdGrove.Wire.readLen_some hrl
           have := EtcdGrove.Wire.readVarint_suffix hv
           rw [hb, List.length_take]; omega
         ihave %Hsl := ownSlice_len _ _ _ $$ Hs
         have hbz : (body.length : Int) = sint.Z pv.len := by
           have := Hsl.1
           rw [show sint.nat pv.len = (sint.Z pv.len).toNat from rfl] at this
           have := Hsl.2
           omega
         ihave %Hvl := ownSlice_len _ _ _ $$ HB3
         wp_auto
         ihave HC : (∃ (iv cv : w64) (cb : w8), "i" ∷ i_ptr ↦ iv ∗ "count" ∷ count_ptr ↦ cv ∗ "c" ∷ c_ptr ↦ cb ∗
             "Hs" ∷ pv ↦*{dq} body ∗
             "%Hc" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ body.length ∧ 0 ≤ sint.Z cv ∧ sint.Z cv ≤ sint.Z iv⌝ : IProp GF)
             $$ [i count c Hs]
         · iexists (W64 0), (W64 0), _
           iframe
           ipureintro
           refine ⟨by decide, by simp, by decide, by decide⟩
         wp_for HC
         obtain ⟨hi0, hi1, hc0, hc1⟩ := Hc
         wp_if_destruct
         · have hlt := Hif
           have ha := sint_add_one_lt iv pv.len hi0 hlt
           have hc := sint_add_one_lt cv pv.len hc0 (Int.lt_of_le_of_lt hc1 hlt)
           have hi : (sint.Z iv).toNat < body.length := by
             rw [Hsl.1]; show (sint.Z iv).toNat < (sint.Z pv.len).toNat; omega
           obtain ⟨bt, hbt⟩ : ∃ bt, body[(sint.Z iv).toNat]? = some bt := ⟨_, List.getElem?_eq_getElem hi⟩
           rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hi0, Hif⟩)]
           wp_apply (wp_load_slice_index pv (sint.Z iv) body dq bt hi0) $$ [$Hs] as Hs
           · ipureintro; exact hbt
           wp_if_destruct
           · wp_for_post
             iframe
             iexists (iv + W64 1), (cv + W64 1), bt
             iframe
             ipureintro
             rw [ha, hc]
             refine ⟨by omega, by omega, by omega, by omega⟩
           · wp_for_post
             iframe
             iexists (iv + W64 1), cv, bt
             iframe
             ipureintro
             rw [ha]
             refine ⟨by omega, by omega, by omega, by omega⟩
         · have hcv : sint.Z cv ≤ body.length := by omega
           have hsum : c.filters.length + body.length < 2 ^ 63 := by unfold watchCreateReqFLen at hlen; omega
           wp_if_destruct
           · -- the list copied into a slice of `count` more capacity
             have h1 : (c.filters.length : Int) = sint.Z sv.Filters'.len := by
               have := Hvl.1
               rw [show sint.nat sv.Filters'.len = (sint.Z sv.Filters'.len).toNat from rfl] at this
               have := Hvl.2
               omega
             have hcap : 0 ≤ sint.Z sv.Filters'.len ∧ sint.Z sv.Filters'.len ≤ sint.Z (sv.Filters'.len + cv) := by
               constructor <;> word
             wp_apply (wp_slice_make3 (V := w32) sv.Filters'.len (sv.Filters'.len + cv) hcap) as %g ⟨Hg, Hgcap, %Hgc⟩
             wp_apply (wp_slice_copy g _ sv.Filters' c.filters (DFrac.own 1)) $$ [$Hg $HB3] as %nc ⟨%Hnc, Hg, Hold⟩
             have hrep : (c.filters.take (List.replicate (sint.nat sv.Filters'.len) (zero_val w32)).length ++
                 (List.replicate (sint.nat sv.Filters'.len) (zero_val w32)).drop c.filters.length) = c.filters := by
               rw [List.length_replicate, ← Hvl.1, List.take_length]
               simp [Hvl.1]
             rw [hrep]
             iclear Hold HB3c
             -- (dropped before the loop: with them in context, the declaration's nested `word`/`omega` proofs
             -- were abstracted into auxiliary lemmas the kernel then refused, an application type mismatch)
             clear hrep Hnc Hgc hcap h1
             ihave HJ : (∃ (jv : w64) (sl : GoSlice) (pre : List w32), "j" ∷ j_ptr ↦ jv ∗ "s" ∷ s_ptr ↦ sl ∗
                 "Hsl" ∷ sl ↦* (c.filters ++ pre) ∗ "Hslc" ∷ ownSliceCap w32 sl (DFrac.own 1) ∗
                 "Hback" ∷ (sl ↦* (c.filters ++ pre) ∗ ownSliceCap w32 sl (DFrac.own 1) -∗
                   g ↦* c.filters ∗ ownSliceCap w32 g (DFrac.own 1)) ∗
                 "Hs" ∷ pv ↦*{dq} body ∗
                 "%Hj" ∷ ⌜uint.nat jv ≤ body.length ∧
                   (packedVarints (body.length + 1) body).map (·.map (BitVec.ofNat 32)) =
                     (packedVarints ((body.drop (uint.nat jv)).length + 1) (body.drop (uint.nat jv))).map
                       (fun ns => pre ++ ns.map (BitVec.ofNat 32))⌝ : IProp GF) $$ [j s Hg Hgcap Hs]
             · iexists (W64 0), g, []
               simp only [List.append_nil]
               iframe
               isplitr
               · iintro H; iexact H
               ipureintro
               refine ⟨by simp, ?_⟩
               simp
             wp_for HJ
             obtain ⟨hj0, hjeq⟩ := Hj
             ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
             -- (the loop's condition, as `wp_if_destruct` leaves it unreduced here: `RawNode__AdvanceAbs.lean`'s case)
             by_cases Hif : uint.Z jv < uint.Z pv.len
             all_goals (simp only [Hif, decide_true, decide_false, true_neq_false, false_neq_true, Bool.false_eq_true,
               eq_self_iff_true, ↓reduceIte, ite_true, ite_false, not_false_eq_true]; try wp_auto)
             · -- an iteration
               have hjl : uint.nat jv < body.length := by word
               have hsu : sint.nat jv = uint.nat jv := by word
               rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by have := Hwf.2; omega⟩)]
               icases (ownSlice_split_all jv pv dq body ⟨by word, by word⟩).1 $$ Hs with ⟨Hs1, Hs2⟩
               rw [hsu]
               wp_apply wp_ConsumeVarint $$ [$Hs2] as %x %k2 %ok2 ⟨Hs2, %Hr⟩
               ihave Hs : pv ↦*{dq} body $$ [Hs1 Hs2]
               · iapply (ownSlice_split_all jv pv dq body ⟨by word, by word⟩).2
                 rw [hsu]
                 iframe
               have hne : body.drop (uint.nat jv) ≠ [] := by
                 intro e; have := congrArg List.length e; simp at this; omega
               have hstep := packedVarints_step _ hne
               have hdl : (body.drop (uint.nat jv)).length = body.length - uint.nat jv := List.length_drop
               cases hrv : EtcdGrove.Wire.readVarint (body.drop (uint.nat jv)) with
               | none =>
                 rw [hrv] at Hr; subst Hr
                 rw [hrv] at hstep
                 have hnone : packedVarints (body.length + 1) body = none := by
                   rw [hstep, Option.map_none] at hjeq
                   cases hp : packedVarints (body.length + 1) body
                   · rfl
                   · rw [hp] at hjeq; simp at hjeq
                 wp_auto
                 wp_for_post
                 icases Hback $$ [$Hsl $Hslc] with ⟨Hg, Hgcap⟩
                 ihave Hb := Hw $$ Hs
                 iapply HΦ
                 rw [hnone]
                 simp only [Option.map_none]
                 iframe Hb
                 isplitr
                 · ipureintro; trivial
                 iexists c
                 unfold watchCreateReqDecSt
                 iexists _
                 iframe Hl
                 try simp only
                 iframe
                 try (ipureintro; exact Hs)
               | some q =>
                 obtain ⟨xv, r2⟩ := q
                 rw [hrv] at Hr
                 obtain ⟨rfl, hx, hk2⟩ := Hr
                 rw [hrv] at hstep
                 simp only at hstep
                 have hxv32 : W32 (uint.Z x) = BitVec.ofNat 32 xv := by
                   rw [← hx]; simp only [W32, uint.Z, uint.nat]; exact BitVec.ofInt_natCast _ _
                 have hr2 := EtcdGrove.Wire.readVarint_drop hrv
                 have hs2 := EtcdGrove.Wire.readVarint_suffix hrv
                 have hj' : uint.nat (jv + k2) = uint.nat jv + ((body.drop (uint.nat jv)).length - r2.length) := by
                   word
                 have hdr : body.drop (uint.nat (jv + k2)) = r2 := by
                   rw [hj', ← List.drop_drop, ← hr2]
                 wp_auto
                 wp_apply wp_slice_literal (V := w32) [W32 (uint.Z x)]
                 isplitr
                 · ipureintro; rfl
                 iintro %sl1 ⟨Hsl1, -⟩
                 wp_apply wp_slice_append_undo $$ [$Hsl $Hslc $Hsl1] as %sl' ⟨Hsl, Hslc, -, Hundo⟩
                 wp_for_post
                 iframe
                 iexists (jv + k2), sl', pre ++ [W32 (uint.Z x)]
                 rw [← List.append_assoc]
                 iframe
                 isplitl [Hback Hundo]
                 · iintro H; iapply Hback; iapply Hundo; iexact H
                 ipureintro
                 refine ⟨?_, ?_⟩
                 · rw [hj']; omega
                 · rw [hjeq, hstep, hdr, Option.map_map]
                   congr 1
                   funext ns
                   simp [hxv32]
             · -- the end of the packed record
               have hend : body.drop (uint.nat jv) = [] := List.drop_eq_nil_of_le (by word)
               rw [hend] at hjeq
               cases hpv : packedVarints (body.length + 1) body with
               | none => rw [hpv] at hjeq; simp [packedVarints] at hjeq
               | some ns =>
                 rw [hpv] at hjeq
                 simp [packedVarints] at hjeq
                 ihave Hb := Hw $$ Hs
                 iapply HΦ
                 simp only [Option.map_some]
                 iframe Hb
                 isplitr
                 · ipureintro; simp [hk]
                 unfold watchCreateReqDecSt
                 iexists _
                 iframe Hl
                 rw [hjeq]
                 try simp only
                 iframe
                 try (ipureintro; exact Hs)
           · ihave HJ : (∃ (jv : w64) (sl : GoSlice) (pre : List w32), "j" ∷ j_ptr ↦ jv ∗ "s" ∷ s_ptr ↦ sl ∗
                 "Hsl" ∷ sl ↦* (c.filters ++ pre) ∗ "Hslc" ∷ ownSliceCap w32 sl (DFrac.own 1) ∗
                 "Hback" ∷ (sl ↦* (c.filters ++ pre) ∗ ownSliceCap w32 sl (DFrac.own 1) -∗
                   sv.Filters' ↦* c.filters ∗ ownSliceCap w32 sv.Filters' (DFrac.own 1)) ∗
                 "Hs" ∷ pv ↦*{dq} body ∗
                 "%Hj" ∷ ⌜uint.nat jv ≤ body.length ∧
                   (packedVarints (body.length + 1) body).map (·.map (BitVec.ofNat 32)) =
                     (packedVarints ((body.drop (uint.nat jv)).length + 1) (body.drop (uint.nat jv))).map
                       (fun ns => pre ++ ns.map (BitVec.ofNat 32))⌝ : IProp GF) $$ [j s HB3 HB3c Hs]
             · iexists (W64 0), sv.Filters', []
               simp only [List.append_nil]
               iframe
               isplitr
               · iintro H; iexact H
               ipureintro
               refine ⟨by simp, ?_⟩
               simp
             wp_for HJ
             obtain ⟨hj0, hjeq⟩ := Hj
             ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
             -- (the loop's condition, as `wp_if_destruct` leaves it unreduced here: `RawNode__AdvanceAbs.lean`'s case)
             by_cases Hif : uint.Z jv < uint.Z pv.len
             all_goals (simp only [Hif, decide_true, decide_false, true_neq_false, false_neq_true, Bool.false_eq_true,
               eq_self_iff_true, ↓reduceIte, ite_true, ite_false, not_false_eq_true]; try wp_auto)
             · -- an iteration
               have hjl : uint.nat jv < body.length := by word
               have hsu : sint.nat jv = uint.nat jv := by word
               rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by have := Hwf.2; omega⟩)]
               icases (ownSlice_split_all jv pv dq body ⟨by word, by word⟩).1 $$ Hs with ⟨Hs1, Hs2⟩
               rw [hsu]
               wp_apply wp_ConsumeVarint $$ [$Hs2] as %x %k2 %ok2 ⟨Hs2, %Hr⟩
               ihave Hs : pv ↦*{dq} body $$ [Hs1 Hs2]
               · iapply (ownSlice_split_all jv pv dq body ⟨by word, by word⟩).2
                 rw [hsu]
                 iframe
               have hne : body.drop (uint.nat jv) ≠ [] := by
                 intro e; have := congrArg List.length e; simp at this; omega
               have hstep := packedVarints_step _ hne
               have hdl : (body.drop (uint.nat jv)).length = body.length - uint.nat jv := List.length_drop
               cases hrv : EtcdGrove.Wire.readVarint (body.drop (uint.nat jv)) with
               | none =>
                 rw [hrv] at Hr; subst Hr
                 rw [hrv] at hstep
                 have hnone : packedVarints (body.length + 1) body = none := by
                   rw [hstep, Option.map_none] at hjeq
                   cases hp : packedVarints (body.length + 1) body
                   · rfl
                   · rw [hp] at hjeq; simp at hjeq
                 wp_auto
                 wp_for_post
                 icases Hback $$ [$Hsl $Hslc] with ⟨HB3, HB3c⟩
                 ihave Hb := Hw $$ Hs
                 iapply HΦ
                 rw [hnone]
                 simp only [Option.map_none]
                 iframe Hb
                 isplitr
                 · ipureintro; trivial
                 iexists c
                 unfold watchCreateReqDecSt
                 iexists _
                 iframe Hl
                 try simp only
                 iframe
                 try (ipureintro; exact Hs)
               | some q =>
                 obtain ⟨xv, r2⟩ := q
                 rw [hrv] at Hr
                 obtain ⟨rfl, hx, hk2⟩ := Hr
                 rw [hrv] at hstep
                 simp only at hstep
                 have hxv32 : W32 (uint.Z x) = BitVec.ofNat 32 xv := by
                   rw [← hx]; simp only [W32, uint.Z, uint.nat]; exact BitVec.ofInt_natCast _ _
                 have hr2 := EtcdGrove.Wire.readVarint_drop hrv
                 have hs2 := EtcdGrove.Wire.readVarint_suffix hrv
                 have hj' : uint.nat (jv + k2) = uint.nat jv + ((body.drop (uint.nat jv)).length - r2.length) := by
                   word
                 have hdr : body.drop (uint.nat (jv + k2)) = r2 := by
                   rw [hj', ← List.drop_drop, ← hr2]
                 wp_auto
                 wp_apply wp_slice_literal (V := w32) [W32 (uint.Z x)]
                 isplitr
                 · ipureintro; rfl
                 iintro %sl1 ⟨Hsl1, -⟩
                 wp_apply wp_slice_append_undo $$ [$Hsl $Hslc $Hsl1] as %sl' ⟨Hsl, Hslc, -, Hundo⟩
                 wp_for_post
                 iframe
                 iexists (jv + k2), sl', pre ++ [W32 (uint.Z x)]
                 rw [← List.append_assoc]
                 iframe
                 isplitl [Hback Hundo]
                 · iintro H; iapply Hback; iapply Hundo; iexact H
                 ipureintro
                 refine ⟨?_, ?_⟩
                 · rw [hj']; omega
                 · rw [hjeq, hstep, hdr, Option.map_map]
                   congr 1
                   funext ns
                   simp [hxv32]
             · -- the end of the packed record
               have hend : body.drop (uint.nat jv) = [] := List.drop_eq_nil_of_le (by word)
               rw [hend] at hjeq
               cases hpv : packedVarints (body.length + 1) body with
               | none => rw [hpv] at hjeq; simp [packedVarints] at hjeq
               | some ns =>
                 rw [hpv] at hjeq
                 simp [packedVarints] at hjeq
                 ihave Hb := Hw $$ Hs
                 iapply HΦ
                 simp only [Option.map_some]
                 iframe Hb
                 isplitr
                 · ipureintro; simp [hk]
                 unfold watchCreateReqDecSt
                 iexists _
                 iframe Hl
                 rw [hjeq]
                 try simp only
                 iframe
                 try (ipureintro; exact Hs)
)
    | -- any other record: skipped, kept in the unknown fields
      (have hnk : ¬ (((N = 1 ∨ N = 2) ∧ T = 2) ∨ ((N = 3 ∨ N = 4 ∨ N = 6 ∨ N = 7 ∨ N = 8) ∧ T = 0) ∨
           (N = 5 ∧ (T = 0 ∨ T = 2))) := by
         intro h
         rcases h with ⟨h1 | h1, h2⟩ | ⟨h1 | h1 | h1 | h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩ <;> word
       wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
       have hU := watchCreateReqStep_unknown c N T bs hnk
       rw [hN, hT] at Hr
       cases hsk : EtcdGrove.Wire.skipE 10001 N T bs with
       | none =>
         rw [hsk] at Hr; subst Hr
         wp_auto
         iapply HΦ
         rw [hU, hsk]
         simp only [Option.map_none]
         iframe Hb
         isplitr
         · ipureintro; trivial
         iexists c
         unfold watchCreateReqDecSt
         iexists sv
         iframe
         ipureintro; exact Hs
       | some r =>
         rw [hsk] at Hr
         obtain ⟨rfl, hk⟩ := Hr
         wp_auto
         wp_apply (wp_AppendTag _ _ _ _ (Nat.lt_trans hnum (by decide)) htyp) $$ [$Hu $Hucap] as %u1 ⟨Hu, Hucap, -⟩
         try rw [hN]
         try rw [hT]
         ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
         ihave %Hbl := ownSlice_len _ _ _ $$ Hb
         obtain ⟨hks, hc1, hc2, hc3, hk1, hk2⟩ := wcr_unk_facts k b bs r hk Hwf Hbl
         rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hc1, hc2, hc3⟩)]
         icases (ownSlice_split_all k b dq bs ⟨hk1, hk2⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
         wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
         ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
         · iapply (ownSlice_split_all k b dq bs ⟨hk1, hk2⟩).2
           iframe
         iapply HΦ
         rw [hU, hsk]
         simp only [Option.map_some]
         iframe Hb
         isplitr
         · ipureintro; simp [hk]
         unfold watchCreateReqDecSt
         subst N T
         simp only [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8]
         iexists _
         iframe Hl
         rw [hks]
         simp only
         iframe
         ipureintro; exact Hs)

end proof

end EtcdGrove
end Perennial
