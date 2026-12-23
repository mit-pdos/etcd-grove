/-
The proofs of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/TxnResponse__PbModelSizePart.lean`: `PbModelSize`'s uncached
walk of a partly filled `*TxnResponse`, no size tracked; each element by `ResponseOp.PbModelSize.spec` if frozen,
else (a range not answered) its own walk, `0` for the nil `*RangeResponse`. The stores: no level's flag can have
been set (`pbCacheSt_store_unflagged`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelSizePart
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
public import Net.Spec.models_lab.pbcodec.EncodeBool
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.StoreInt32
public import Proof.go_etcd_io.raft.v3.PbEncLoop

@[expose] public section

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

set_option goose.wp.extras true

theorem RangeResponse.PbModelSize.wp_proofNil : RangeResponse.PbModelSize.specNil (GF := GF) (hG := hG) := by
  wp_start as -
  wp_auto
  iapply HΦ
  itrivial

set_option maxHeartbeats 400000000 in
theorem ResponseOp.PbModelSize.wp_proofPart
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_RangeNil : RangeResponse.PbModelSize.specNil (GF := GF) (hG := hG))
    (wp_RespOpSize : ResponseOp.PbModelSize.spec (GF := GF) (hG := hG)) :
    ResponseOp.PbModelSize.specPart (GF := GF) (hG := hG) := by
  intro l
  iintro %Φ ⟨#Hpkg, #Hp⟩ HΦ
  iunfold respOpPart at Hp
  icases Hp with (#Hnil | ⟨%c, #Hro⟩)
  rotate_left
  · wp_apply (wp_RespOpSize l c false false (fun h => h)) $$ [] as %n -
    · iframe Hro
      simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    iapply HΦ; itrivial
  wp_method_call
  wp_call
  ihave #Hnil' := Hnil
  iunfold respOpRangeNil at Hnil'
  icases Hnil' with ⟨%Hl, ⟨%w, #HR, %Hw, #HW⟩, #Hpb⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨⟨%γ, #Hinv⟩, ⟨%us, #HU, -⟩, -⟩
  wp_auto; simp only [decide_eq_false Hl]; wp_auto
  simp only [decide_eq_false Hw]
  wp_auto
  wp_apply wp_RangeNil
  wp_apply wp_SizeVarint
  try wp_auto
  wp_if_destruct
  all_goals
    wp_apply (wp_StoreInt32 _ _)
    iinv Hinv with >Hi Hclose
    all_goals (try (show (_ : CoPset) ⊆ _; first | solve_ndisj | simp))
    icases Hi with ⟨%st', %sc', %o', Hst, Hsc, Ho⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    inext
    iexists sc'
    iframe Hsc
    iintro Hsc
    imod Hclose2 with -
    ihave ⟨Ho, -⟩ := pbCacheSt_store_unflagged etcdserverpb.ResponseOp l [] γ sc' _ o' _
      (respOpRangeNil_cells l) $$ Ho Hnil
    imod Hclose $$ [Hst Hsc Ho] with -
    · inext; iexists st', _, none; iframe
    imodintro
    wp_auto
    iapply HΦ
    itrivial

set_option maxHeartbeats 400000000 in
theorem TxnResponse.PbModelSize.wp_proofPart
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSizeLent : ResponseHeader.PbModelSize.specLent (GF := GF) (hG := hG))
    (wp_RespOpPart : ResponseOp.PbModelSize.specPart (GF := GF) (hG := hG)) :
    TxnResponse.PbModelSize.specPart (GF := GF) (hG := hG) := by
  intro l h
  wp_start as Hpart
  iunfold txnRespPart at Hpart
  icases Hpart with ⟨%Hl, ⟨%ph, %ok, %sl, %ps, #F1, #F2, #F3, #HS, #Hps, Hh⟩, #Hpb⟩
  ihave #Hpb' := Hpb
  iunfold pbMsg at Hpb'
  icases Hpb' with ⟨⟨%γ, #Hinv⟩, ⟨%us, #HU, -⟩, -⟩
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave ⟨%Hphn, Hh⟩ : (⌜ph ≠ null⌝ ∗ hdrLent ph (DFrac.own 1) DFrac.discard h) $$ [Hh]
  · iunfold hdrLent at Hh
    icases Hh with ⟨%Hphn, Hhr⟩
    isplitr
    · ipureintro; exact Hphn
    iunfold hdrLent
    iframe Hhr
    ipureintro; exact Hphn
  wp_auto; simp only [decide_eq_false Hl]; wp_auto
  try simp only [decide_eq_false Hphn, Bool.not_false]
  try wp_auto
  wp_apply (wp_HdrSizeLent ph h (DFrac.own 1) DFrac.discard) $$ [$Hpkg $Hh] as %k1 ⟨-, Hh⟩
  wp_apply wp_SizeVarint
  try wp_auto
  -- `Succeeded`: joined
  wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l) at next with [n m] as ⟨%nv2, n, m⟩
  · cases ok
    · try wp_auto
      first | wp_join_done | (iexists _; iframe)
    · try wp_auto
      wp_apply wp_EncodeBool
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | (iexists _; iframe)
  -- `Responses`
  ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
      "e" ∷ e_ptr ↦ ev ∗ "%Hj" ∷ ⌜j ≤ ps.length⌝ : IProp GF) $$ [i n e]
  · iexists 0, _, _
    iframe
    ipureintro; omega
  wp_for HI
  by_cases hj : j < ps.length
  · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sl.len Hsl.2 (by omega)
    simp only [decide_eq_true hc, ↓reduceIte]
    try simp only [_root_.decide_true, ↓reduceIte]
    wp_auto
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem hj⟩
    ihave #Hx := BigSepL.bigSepL_lookup (Φ := fun _ a => respOpPart (GF := GF) a) hp $$ Hps
    wp_apply (wp_load_slice_index (V := Loc) sl (sint.Z (W64 (j : Int))) ps DFrac.discard p h0) as Hs
    · isplitr
      · iexact HS
      ipureintro; rw [hsj]; exact hp
    try wp_auto
    wp_apply (wp_RespOpPart p) $$ [$Hpkg $Hx] as %kw -
    try wp_auto
    wp_apply wp_SizeVarint
    try wp_auto
    wp_for_post
    iframe
    iexists (j + 1), _, p
    rw [hw]
    iframe
    ipureintro; exact hj
  have hc := rangeIdx_end j sl.len Hsl.2 (by omega) (by omega)
  simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
  have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
  try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
  iclear i e
  try wp_auto
  -- the unknown fields, then the cache
  wp_if_destruct
  all_goals
    wp_apply (wp_StoreInt32 _ _)
    iinv Hinv with >Hi Hclose
    all_goals (try (show (_ : CoPset) ⊆ _; first | solve_ndisj | simp))
    icases Hi with ⟨%st', %sc', %o', Hst, Hsc, Ho⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    inext
    iexists sc'
    iframe Hsc
    iintro Hsc
    imod Hclose2 with -
    ihave ⟨Ho, HR⟩ := pbCacheSt_store_unflagged etcdserverpb.TxnResponse l [] γ sc' _ o' _
      (txnRespPart_cells l h) $$ Ho [Hh]
    · iunfold txnRespPart
      isplitr
      · ipureintro; exact Hl
      isplitl
      · iexists _, _, _, _
        iframe F1 F2 F3 HS Hps Hh
      · iexact Hpb
    imod Hclose $$ [Hst Hsc Ho] with -
    · inext; iexists st', _, none; iframe
    imodintro
    wp_auto
    iapply HΦ
    iexact HR

end proof

end EtcdGrove
end Perennial
