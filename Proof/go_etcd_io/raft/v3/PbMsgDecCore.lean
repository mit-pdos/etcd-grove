/-
**`(*raftpb.Message).PbModelDecodeField`, over `PbModelDecode`'s triple** (#37 stage S3d): the two methods
are mutually recursive (a `Responses` record is decoded by `PbModelDecode` into a fresh `*Message`), so
`PbModelDecodeField`'s proof takes `PbModelDecode`'s triple as an Iris proposition (`msgDecodeT`, in its
precondition), which `PbModelDecode`'s proof (`Message__PbModelDecode.lean`) proves by Löb induction
and `PbModelDecodeField`'s (`Message__PbModelDecodeField.lean`) from `PbModelDecode`'s spec.

`msgDecodeField_core`: each known field (`Type`, `To`, ..., `Vote`: `pbcodec.ConsumeVarint`, the cell
allocated if nil, then written; `Context`: `pbcodec.ConsumeBytes`, then `pbcodec.CopyBytes`; `Entries`:
a fresh `&Entry{}` decoded by `Entry.PbModelDecode` at `depth - 1` and appended; `Snapshot`: allocated
if nil, then `Snapshot.PbModelDecode` at `depth - 1` merging into it; `Responses`: a fresh `&Message{}`
decoded through the triple at `depth - 1` and appended), else `pbcodec.SkipField` and the tag
(`pbcodec.AppendTag`) and the value's bytes appended to the unknown fields (`msgDecStep`). Generated
from the field table, as `SnapshotMetadata`'s.
-/
module

public import Proof.AbstractBullets
public import Spec.go_etcd_io.raft.v3.raftpb.Message__PbModelDecodeField
public import Spec.go_etcd_io.raft.v3.raftpb.Message__PbModelDecode
public import Net.Spec.models_lab.pbcodec.ConsumeVarint
public import Net.Spec.models_lab.pbcodec.ConsumeBytes
public import Net.Spec.models_lab.pbcodec.CopyBytes
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__PbModelDecode
public import Spec.go_etcd_io.raft.v3.raftpb.Snapshot__PbModelDecode
public import Net.Spec.models_lab.pbcodec.SkipField
public import Net.Spec.models_lab.pbcodec.AppendTag

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -6% of this module's CPU (2026-12-21; notes/STATUS.md, "Build performance (2026-12-21)").
set_option abstractBullets 20

-- Build speed: the unused-variables linter cost 1.2s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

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

/-- **`PbModelDecode`'s triple, as an Iris proposition** (persistent). -/
def msgDecodeT : IProp GF :=
  iprop(□ ∀ (l : Loc) (c : MsgT) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64)
      (_ : msgLen c + bs.length < 2 ^ 63) (Φ : val → IProp GF),
    (msgDecSt l c ∗ b ↦*{dq} bs) -∗
    ▷ (∀ ok : Bool, (b ↦*{dq} bs ∗ ∃ c', msgDecSt l c' ∗
      ⌜if depth = W64 0 then ok = false
        else match msgDecodeInto (uint.nat (depth - W64 1)) c bs with
          | none => ok = false
          | some c'' => ok = true ∧ c' = c''⌝) -∗ Φ #ok) -∗
    WP (App (App (Val (l @!! go.GoType.PointerType raftpb.Message.ty @!! go!"PbModelDecode")) (Val #b))
      (Val #depth)) {{ Φ }})

instance msgDecodeT_persistent : Persistent (msgDecodeT (GF := GF)) := by
  unfold msgDecodeT; infer_instance

/-- `PbModelDecode`'s spec gives its triple. -/
theorem msgDecodeT_of_spec (h : raftpb.Message.PbModelDecode.spec (GF := GF) (hG := hG)) :
    ⊢ msgDecodeT (GF := GF) := by
  unfold msgDecodeT
  iintro !> %l %c %b %dq %bs %depth %hlen %Φ Hpre HΦ
  iapply (h l c b dq bs depth hlen) $$ Hpre HΦ

set_option goose.wp.extras true

-- The unknown-field block is the same text in the branches that reach it, each of which refutes the
-- known cases with a different alternative of its `first`; the others are never run there.
set_option linter.unreachableTactic false in
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- **`PbModelDecodeField`, over `PbModelDecode`'s triple** (see the file header). -/
theorem msgDecodeField_core
    (wp_ConsumeVarint : models_lab.pbcodec.ConsumeVarint.spec (GF := GF) (hG := hG))
    (wp_ConsumeBytes : models_lab.pbcodec.ConsumeBytes.spec (GF := GF) (hG := hG))
    (wp_CopyBytes : models_lab.pbcodec.CopyBytes.spec (GF := GF) (hG := hG))
    (wp_entDecode : raftpb.Entry.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_snapDecode : raftpb.Snapshot.PbModelDecode.spec (GF := GF) (hG := hG))
    (wp_SkipField : models_lab.pbcodec.SkipField.spec (GF := GF) (hG := hG))
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG)) :
    ∀ (l : Loc) (c : MsgT) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
    uint.nat num < 2 ^ 29 → uint.nat typ < 8 → msgLen c + bs.length < 2 ^ 63 →
    {{ msgDecodeT (GF := GF) ∗ msgDecSt l c ∗ b ↦*{dq} bs }}
      (App (App (App (App (Val (l @!! go.GoType.PointerType raftpb.Message.ty @!! go!"PbModelDecodeField"))
        (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
    {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
        match msgDecStep (uint.nat (depth - W64 1)) c (uint.nat num) (uint.nat typ) bs with
        | none => ⌜ok = false⌝ ∗ ∃ c', msgDecSt l c'
        | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ msgDecSt l c' }} := by
  intro l c b dq bs num typ depth hnum htyp hlen
  obtain ⟨f, rs⟩ := c
  simp only [msgLen, MsgT.f_mk] at hlen
  wp_start as ⟨#IH, Hst, Hb⟩
  simp only [msgDecSt]
  icases Hst with ⟨%v, %els, %ls, Hl, Hty, Hto, Hfr, Hte, Hlt, Hix, Hes, Hescap, Hents, Hco, Hsn, Hrj, Hrh,
    Hcx, Hvo, Hrs, Hrscap, Hresps, Hu, Hucap⟩
  obtain ⟨N, hN⟩ : ∃ N, uint.nat num = N := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, uint.nat typ = T := ⟨_, rfl⟩
  rw [hN, hT]
  wp_auto
  wp_if_destruct
  · wp_if_destruct
    · -- `Type`
      rw [← hN, ← hT]
      wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
      cases hrv : EtcdGrove.Wire.readVarint bs with
      | none =>
        rw [hrv] at Hr; subst Hr
        wp_auto
        iapply HΦ
        rw [show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_type, hrv]
        simp only [Option.map_none]
        iframe Hb
        isplitr
        · ipureintro; trivial
        iexists (MsgT.mk f rs)
        simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
        iexists v, els, ls
        iframe
      | some p =>
        obtain ⟨xv, r⟩ := p
        rw [hrv] at Hr
        obtain ⟨rfl, hx, hk⟩ := Hr
        wp_auto
        have hxv : W32 (uint.Z x) = BitVec.ofNat 32 xv := by rw [← hx]; simp only [W32, uint.Z, uint.nat]; exact BitVec.ofInt_natCast _ _
        cases hct : f.type with
        | none =>
          iunfold PbDec.cellOwn at Hty
          icases Hty with %Hnull
          wp_if_destruct
          · iapply HΦ
            rw [show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_type, hrv]
            simp only [Option.map_some]
            iframe Hb
            isplitr
            · ipureintro; simp [hk]
            simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
            iexists _, els, ls
            iframe Hl
            rw [hxv]
            simp only [PbDec.cellOwn]
            iframe
          · exfalso; exact Hif Hnull
        | some t =>
          iunfold PbDec.cellOwn at Hty
          ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hty
          wp_if_destruct
          · exfalso; exact Hnn Hif
          · iapply HΦ
            rw [show uint.nat (W64 1) = 1 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_type, hrv]
            simp only [Option.map_some]
            iframe Hb
            isplitr
            · ipureintro; simp [hk]
            simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
            iexists _, els, ls
            iframe Hl
            rw [hxv]
            simp only [PbDec.cellOwn]
            iframe
    · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0) ∨ (N = 4 ∧ T = 0) ∨ (N = 5 ∧ T = 0) ∨ (N = 6 ∧ T = 0) ∨ (N = 7 ∧ T = 2) ∨ (N = 8 ∧ T = 0) ∨ (N = 9 ∧ T = 2) ∨ (N = 10 ∧ T = 0) ∨ (N = 11 ∧ T = 0) ∨ (N = 12 ∧ T = 2) ∨ (N = 13 ∧ T = 0) ∨ (N = 14 ∧ T = 2)) := by
        intro h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        all_goals first
          | exact ‹¬num = W64 1› (by guard_hyp h1 : N = 1; word)
          | exact ‹¬num = W64 2› (by guard_hyp h1 : N = 2; word)
          | exact ‹¬num = W64 3› (by guard_hyp h1 : N = 3; word)
          | exact ‹¬num = W64 4› (by guard_hyp h1 : N = 4; word)
          | exact ‹¬num = W64 5› (by guard_hyp h1 : N = 5; word)
          | exact ‹¬num = W64 6› (by guard_hyp h1 : N = 6; word)
          | exact ‹¬num = W64 7› (by guard_hyp h1 : N = 7; word)
          | exact ‹¬num = W64 8› (by guard_hyp h1 : N = 8; word)
          | exact ‹¬num = W64 9› (by guard_hyp h1 : N = 9; word)
          | exact ‹¬num = W64 10› (by guard_hyp h1 : N = 10; word)
          | exact ‹¬num = W64 11› (by guard_hyp h1 : N = 11; word)
          | exact ‹¬num = W64 12› (by guard_hyp h1 : N = 12; word)
          | exact ‹¬num = W64 13› (by guard_hyp h1 : N = 13; word)
          | exact ‹¬num = W64 14› (by guard_hyp h1 : N = 14; word)
          | exact ‹¬typ = W64 0› (by guard_hyp h2 : T = 0; word)
          | exact ‹¬typ = W64 2› (by guard_hyp h2 : T = 2; word)
          | word
      wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
      have hU := msgDecStep_unknown (uint.nat (depth - W64 1)) (MsgT.mk f rs) N T bs hnk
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
        iexists (MsgT.mk f rs)
        simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
        iexists v, els, ls
        iframe
      | some r =>
        rw [hsk] at Hr
        obtain ⟨rfl, hk⟩ := Hr
        wp_auto
        wp_apply (wp_AppendTag _ _ _ _ (Nat.lt_trans hnum (by decide)) htyp) $$ [$Hu $Hucap] as %u1 ⟨Hu, Hucap, -⟩
        try rw [hN]
        try rw [hT]
        ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
        ihave %Hbl := ownSlice_len _ _ _ $$ Hb
        have hks : sint.nat k = bs.length - r.length := by word
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
        icases (ownSlice_split_all k b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
        wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
        ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
        · iapply (ownSlice_split_all k b dq bs ⟨by word, by word⟩).2
          iframe
        iapply HΦ
        rw [hU, hsk]
        simp only [Option.map_some]
        iframe Hb
        isplitr
        · ipureintro; simp [hk]
        simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
        iexists _, els, ls
        iframe Hl
        simp at hN; rw [← hN, hks]
        simp only
        iframe
  · wp_if_destruct
    · wp_if_destruct
      · -- `To`
        rw [← hN, ← hT]
        wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
        cases hrv : EtcdGrove.Wire.readVarint bs with
        | none =>
          rw [hrv] at Hr; subst Hr
          wp_auto
          iapply HΦ
          rw [show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_to, hrv]
          simp only [Option.map_none]
          iframe Hb
          isplitr
          · ipureintro; trivial
          iexists (MsgT.mk f rs)
          simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
          iexists v, els, ls
          iframe
        | some p =>
          obtain ⟨xv, r⟩ := p
          rw [hrv] at Hr
          obtain ⟨rfl, hx, hk⟩ := Hr
          wp_auto
          have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
          cases hct : f.to with
          | none =>
            iunfold PbDec.cellOwn at Hto
            icases Hto with %Hnull
            wp_if_destruct
            · iapply HΦ
              rw [show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_to, hrv]
              simp only [Option.map_some]
              iframe Hb
              isplitr
              · ipureintro; simp [hk]
              simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
              iexists _, els, ls
              iframe Hl
              rw [hxv]
              simp only [PbDec.cellOwn]
              iframe
            · exfalso; exact Hif Hnull
          | some t =>
            iunfold PbDec.cellOwn at Hto
            ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hto
            wp_if_destruct
            · exfalso; exact Hnn Hif
            · iapply HΦ
              rw [show uint.nat (W64 2) = 2 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_to, hrv]
              simp only [Option.map_some]
              iframe Hb
              isplitr
              · ipureintro; simp [hk]
              simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
              iexists _, els, ls
              iframe Hl
              rw [hxv]
              simp only [PbDec.cellOwn]
              iframe
      · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0) ∨ (N = 4 ∧ T = 0) ∨ (N = 5 ∧ T = 0) ∨ (N = 6 ∧ T = 0) ∨ (N = 7 ∧ T = 2) ∨ (N = 8 ∧ T = 0) ∨ (N = 9 ∧ T = 2) ∨ (N = 10 ∧ T = 0) ∨ (N = 11 ∧ T = 0) ∨ (N = 12 ∧ T = 2) ∨ (N = 13 ∧ T = 0) ∨ (N = 14 ∧ T = 2)) := by
          intro h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          all_goals first
            | exact ‹¬num = W64 1› (by guard_hyp h1 : N = 1; word)
            | exact ‹¬num = W64 2› (by guard_hyp h1 : N = 2; word)
            | exact ‹¬num = W64 3› (by guard_hyp h1 : N = 3; word)
            | exact ‹¬num = W64 4› (by guard_hyp h1 : N = 4; word)
            | exact ‹¬num = W64 5› (by guard_hyp h1 : N = 5; word)
            | exact ‹¬num = W64 6› (by guard_hyp h1 : N = 6; word)
            | exact ‹¬num = W64 7› (by guard_hyp h1 : N = 7; word)
            | exact ‹¬num = W64 8› (by guard_hyp h1 : N = 8; word)
            | exact ‹¬num = W64 9› (by guard_hyp h1 : N = 9; word)
            | exact ‹¬num = W64 10› (by guard_hyp h1 : N = 10; word)
            | exact ‹¬num = W64 11› (by guard_hyp h1 : N = 11; word)
            | exact ‹¬num = W64 12› (by guard_hyp h1 : N = 12; word)
            | exact ‹¬num = W64 13› (by guard_hyp h1 : N = 13; word)
            | exact ‹¬num = W64 14› (by guard_hyp h1 : N = 14; word)
            | exact ‹¬typ = W64 0› (by guard_hyp h2 : T = 0; word)
            | exact ‹¬typ = W64 2› (by guard_hyp h2 : T = 2; word)
            | word
        wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
        have hU := msgDecStep_unknown (uint.nat (depth - W64 1)) (MsgT.mk f rs) N T bs hnk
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
          iexists (MsgT.mk f rs)
          simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
          iexists v, els, ls
          iframe
        | some r =>
          rw [hsk] at Hr
          obtain ⟨rfl, hk⟩ := Hr
          wp_auto
          wp_apply (wp_AppendTag _ _ _ _ (Nat.lt_trans hnum (by decide)) htyp) $$ [$Hu $Hucap] as %u1 ⟨Hu, Hucap, -⟩
          try rw [hN]
          try rw [hT]
          ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
          ihave %Hbl := ownSlice_len _ _ _ $$ Hb
          have hks : sint.nat k = bs.length - r.length := by word
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
          icases (ownSlice_split_all k b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
          wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
          ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
          · iapply (ownSlice_split_all k b dq bs ⟨by word, by word⟩).2
            iframe
          iapply HΦ
          rw [hU, hsk]
          simp only [Option.map_some]
          iframe Hb
          isplitr
          · ipureintro; simp [hk]
          simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
          iexists _, els, ls
          iframe Hl
          simp at hN; rw [← hN, hks]
          simp only
          iframe
    · wp_if_destruct
      · wp_if_destruct
        · -- `From`
          rw [← hN, ← hT]
          wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
          cases hrv : EtcdGrove.Wire.readVarint bs with
          | none =>
            rw [hrv] at Hr; subst Hr
            wp_auto
            iapply HΦ
            rw [show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_frm, hrv]
            simp only [Option.map_none]
            iframe Hb
            isplitr
            · ipureintro; trivial
            iexists (MsgT.mk f rs)
            simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
            iexists v, els, ls
            iframe
          | some p =>
            obtain ⟨xv, r⟩ := p
            rw [hrv] at Hr
            obtain ⟨rfl, hx, hk⟩ := Hr
            wp_auto
            have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
            cases hct : f.frm with
            | none =>
              iunfold PbDec.cellOwn at Hfr
              icases Hfr with %Hnull
              wp_if_destruct
              · iapply HΦ
                rw [show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_frm, hrv]
                simp only [Option.map_some]
                iframe Hb
                isplitr
                · ipureintro; simp [hk]
                simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                iexists _, els, ls
                iframe Hl
                rw [hxv]
                simp only [PbDec.cellOwn]
                iframe
              · exfalso; exact Hif Hnull
            | some t =>
              iunfold PbDec.cellOwn at Hfr
              ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hfr
              wp_if_destruct
              · exfalso; exact Hnn Hif
              · iapply HΦ
                rw [show uint.nat (W64 3) = 3 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_frm, hrv]
                simp only [Option.map_some]
                iframe Hb
                isplitr
                · ipureintro; simp [hk]
                simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                iexists _, els, ls
                iframe Hl
                rw [hxv]
                simp only [PbDec.cellOwn]
                iframe
        · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0) ∨ (N = 4 ∧ T = 0) ∨ (N = 5 ∧ T = 0) ∨ (N = 6 ∧ T = 0) ∨ (N = 7 ∧ T = 2) ∨ (N = 8 ∧ T = 0) ∨ (N = 9 ∧ T = 2) ∨ (N = 10 ∧ T = 0) ∨ (N = 11 ∧ T = 0) ∨ (N = 12 ∧ T = 2) ∨ (N = 13 ∧ T = 0) ∨ (N = 14 ∧ T = 2)) := by
            intro h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            all_goals first
              | exact ‹¬num = W64 1› (by guard_hyp h1 : N = 1; word)
              | exact ‹¬num = W64 2› (by guard_hyp h1 : N = 2; word)
              | exact ‹¬num = W64 3› (by guard_hyp h1 : N = 3; word)
              | exact ‹¬num = W64 4› (by guard_hyp h1 : N = 4; word)
              | exact ‹¬num = W64 5› (by guard_hyp h1 : N = 5; word)
              | exact ‹¬num = W64 6› (by guard_hyp h1 : N = 6; word)
              | exact ‹¬num = W64 7› (by guard_hyp h1 : N = 7; word)
              | exact ‹¬num = W64 8› (by guard_hyp h1 : N = 8; word)
              | exact ‹¬num = W64 9› (by guard_hyp h1 : N = 9; word)
              | exact ‹¬num = W64 10› (by guard_hyp h1 : N = 10; word)
              | exact ‹¬num = W64 11› (by guard_hyp h1 : N = 11; word)
              | exact ‹¬num = W64 12› (by guard_hyp h1 : N = 12; word)
              | exact ‹¬num = W64 13› (by guard_hyp h1 : N = 13; word)
              | exact ‹¬num = W64 14› (by guard_hyp h1 : N = 14; word)
              | exact ‹¬typ = W64 0› (by guard_hyp h2 : T = 0; word)
              | exact ‹¬typ = W64 2› (by guard_hyp h2 : T = 2; word)
              | word
          wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
          have hU := msgDecStep_unknown (uint.nat (depth - W64 1)) (MsgT.mk f rs) N T bs hnk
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
            iexists (MsgT.mk f rs)
            simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
            iexists v, els, ls
            iframe
          | some r =>
            rw [hsk] at Hr
            obtain ⟨rfl, hk⟩ := Hr
            wp_auto
            wp_apply (wp_AppendTag _ _ _ _ (Nat.lt_trans hnum (by decide)) htyp) $$ [$Hu $Hucap] as %u1 ⟨Hu, Hucap, -⟩
            try rw [hN]
            try rw [hT]
            ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
            ihave %Hbl := ownSlice_len _ _ _ $$ Hb
            have hks : sint.nat k = bs.length - r.length := by word
            rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
            icases (ownSlice_split_all k b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
            wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
            ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
            · iapply (ownSlice_split_all k b dq bs ⟨by word, by word⟩).2
              iframe
            iapply HΦ
            rw [hU, hsk]
            simp only [Option.map_some]
            iframe Hb
            isplitr
            · ipureintro; simp [hk]
            simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
            iexists _, els, ls
            iframe Hl
            simp at hN; rw [← hN, hks]
            simp only
            iframe
      · wp_if_destruct
        · wp_if_destruct
          · -- `Term`
            rw [← hN, ← hT]
            wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
            cases hrv : EtcdGrove.Wire.readVarint bs with
            | none =>
              rw [hrv] at Hr; subst Hr
              wp_auto
              iapply HΦ
              rw [show uint.nat (W64 4) = 4 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_term, hrv]
              simp only [Option.map_none]
              iframe Hb
              isplitr
              · ipureintro; trivial
              iexists (MsgT.mk f rs)
              simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
              iexists v, els, ls
              iframe
            | some p =>
              obtain ⟨xv, r⟩ := p
              rw [hrv] at Hr
              obtain ⟨rfl, hx, hk⟩ := Hr
              wp_auto
              have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
              cases hct : f.term with
              | none =>
                iunfold PbDec.cellOwn at Hte
                icases Hte with %Hnull
                wp_if_destruct
                · iapply HΦ
                  rw [show uint.nat (W64 4) = 4 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_term, hrv]
                  simp only [Option.map_some]
                  iframe Hb
                  isplitr
                  · ipureintro; simp [hk]
                  simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                  iexists _, els, ls
                  iframe Hl
                  rw [hxv]
                  simp only [PbDec.cellOwn]
                  iframe
                · exfalso; exact Hif Hnull
              | some t =>
                iunfold PbDec.cellOwn at Hte
                ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hte
                wp_if_destruct
                · exfalso; exact Hnn Hif
                · iapply HΦ
                  rw [show uint.nat (W64 4) = 4 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_term, hrv]
                  simp only [Option.map_some]
                  iframe Hb
                  isplitr
                  · ipureintro; simp [hk]
                  simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                  iexists _, els, ls
                  iframe Hl
                  rw [hxv]
                  simp only [PbDec.cellOwn]
                  iframe
          · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0) ∨ (N = 4 ∧ T = 0) ∨ (N = 5 ∧ T = 0) ∨ (N = 6 ∧ T = 0) ∨ (N = 7 ∧ T = 2) ∨ (N = 8 ∧ T = 0) ∨ (N = 9 ∧ T = 2) ∨ (N = 10 ∧ T = 0) ∨ (N = 11 ∧ T = 0) ∨ (N = 12 ∧ T = 2) ∨ (N = 13 ∧ T = 0) ∨ (N = 14 ∧ T = 2)) := by
              intro h
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              all_goals first
                | exact ‹¬num = W64 1› (by guard_hyp h1 : N = 1; word)
                | exact ‹¬num = W64 2› (by guard_hyp h1 : N = 2; word)
                | exact ‹¬num = W64 3› (by guard_hyp h1 : N = 3; word)
                | exact ‹¬num = W64 4› (by guard_hyp h1 : N = 4; word)
                | exact ‹¬num = W64 5› (by guard_hyp h1 : N = 5; word)
                | exact ‹¬num = W64 6› (by guard_hyp h1 : N = 6; word)
                | exact ‹¬num = W64 7› (by guard_hyp h1 : N = 7; word)
                | exact ‹¬num = W64 8› (by guard_hyp h1 : N = 8; word)
                | exact ‹¬num = W64 9› (by guard_hyp h1 : N = 9; word)
                | exact ‹¬num = W64 10› (by guard_hyp h1 : N = 10; word)
                | exact ‹¬num = W64 11› (by guard_hyp h1 : N = 11; word)
                | exact ‹¬num = W64 12› (by guard_hyp h1 : N = 12; word)
                | exact ‹¬num = W64 13› (by guard_hyp h1 : N = 13; word)
                | exact ‹¬num = W64 14› (by guard_hyp h1 : N = 14; word)
                | exact ‹¬typ = W64 0› (by guard_hyp h2 : T = 0; word)
                | exact ‹¬typ = W64 2› (by guard_hyp h2 : T = 2; word)
                | word
            wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
            have hU := msgDecStep_unknown (uint.nat (depth - W64 1)) (MsgT.mk f rs) N T bs hnk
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
              iexists (MsgT.mk f rs)
              simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
              iexists v, els, ls
              iframe
            | some r =>
              rw [hsk] at Hr
              obtain ⟨rfl, hk⟩ := Hr
              wp_auto
              wp_apply (wp_AppendTag _ _ _ _ (Nat.lt_trans hnum (by decide)) htyp) $$ [$Hu $Hucap] as %u1 ⟨Hu, Hucap, -⟩
              try rw [hN]
              try rw [hT]
              ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
              ihave %Hbl := ownSlice_len _ _ _ $$ Hb
              have hks : sint.nat k = bs.length - r.length := by word
              rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
              icases (ownSlice_split_all k b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
              wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
              ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
              · iapply (ownSlice_split_all k b dq bs ⟨by word, by word⟩).2
                iframe
              iapply HΦ
              rw [hU, hsk]
              simp only [Option.map_some]
              iframe Hb
              isplitr
              · ipureintro; simp [hk]
              simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
              iexists _, els, ls
              iframe Hl
              simp at hN; rw [← hN, hks]
              simp only
              iframe
        · wp_if_destruct
          · wp_if_destruct
            · -- `LogTerm`
              rw [← hN, ← hT]
              wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
              cases hrv : EtcdGrove.Wire.readVarint bs with
              | none =>
                rw [hrv] at Hr; subst Hr
                wp_auto
                iapply HΦ
                rw [show uint.nat (W64 5) = 5 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_logTerm, hrv]
                simp only [Option.map_none]
                iframe Hb
                isplitr
                · ipureintro; trivial
                iexists (MsgT.mk f rs)
                simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                iexists v, els, ls
                iframe
              | some p =>
                obtain ⟨xv, r⟩ := p
                rw [hrv] at Hr
                obtain ⟨rfl, hx, hk⟩ := Hr
                wp_auto
                have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
                cases hct : f.logTerm with
                | none =>
                  iunfold PbDec.cellOwn at Hlt
                  icases Hlt with %Hnull
                  wp_if_destruct
                  · iapply HΦ
                    rw [show uint.nat (W64 5) = 5 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_logTerm, hrv]
                    simp only [Option.map_some]
                    iframe Hb
                    isplitr
                    · ipureintro; simp [hk]
                    simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                    iexists _, els, ls
                    iframe Hl
                    rw [hxv]
                    simp only [PbDec.cellOwn]
                    iframe
                  · exfalso; exact Hif Hnull
                | some t =>
                  iunfold PbDec.cellOwn at Hlt
                  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hlt
                  wp_if_destruct
                  · exfalso; exact Hnn Hif
                  · iapply HΦ
                    rw [show uint.nat (W64 5) = 5 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_logTerm, hrv]
                    simp only [Option.map_some]
                    iframe Hb
                    isplitr
                    · ipureintro; simp [hk]
                    simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                    iexists _, els, ls
                    iframe Hl
                    rw [hxv]
                    simp only [PbDec.cellOwn]
                    iframe
            · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0) ∨ (N = 4 ∧ T = 0) ∨ (N = 5 ∧ T = 0) ∨ (N = 6 ∧ T = 0) ∨ (N = 7 ∧ T = 2) ∨ (N = 8 ∧ T = 0) ∨ (N = 9 ∧ T = 2) ∨ (N = 10 ∧ T = 0) ∨ (N = 11 ∧ T = 0) ∨ (N = 12 ∧ T = 2) ∨ (N = 13 ∧ T = 0) ∨ (N = 14 ∧ T = 2)) := by
                intro h
                rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                all_goals first
                  | exact ‹¬num = W64 1› (by guard_hyp h1 : N = 1; word)
                  | exact ‹¬num = W64 2› (by guard_hyp h1 : N = 2; word)
                  | exact ‹¬num = W64 3› (by guard_hyp h1 : N = 3; word)
                  | exact ‹¬num = W64 4› (by guard_hyp h1 : N = 4; word)
                  | exact ‹¬num = W64 5› (by guard_hyp h1 : N = 5; word)
                  | exact ‹¬num = W64 6› (by guard_hyp h1 : N = 6; word)
                  | exact ‹¬num = W64 7› (by guard_hyp h1 : N = 7; word)
                  | exact ‹¬num = W64 8› (by guard_hyp h1 : N = 8; word)
                  | exact ‹¬num = W64 9› (by guard_hyp h1 : N = 9; word)
                  | exact ‹¬num = W64 10› (by guard_hyp h1 : N = 10; word)
                  | exact ‹¬num = W64 11› (by guard_hyp h1 : N = 11; word)
                  | exact ‹¬num = W64 12› (by guard_hyp h1 : N = 12; word)
                  | exact ‹¬num = W64 13› (by guard_hyp h1 : N = 13; word)
                  | exact ‹¬num = W64 14› (by guard_hyp h1 : N = 14; word)
                  | exact ‹¬typ = W64 0› (by guard_hyp h2 : T = 0; word)
                  | exact ‹¬typ = W64 2› (by guard_hyp h2 : T = 2; word)
                  | word
              wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
              have hU := msgDecStep_unknown (uint.nat (depth - W64 1)) (MsgT.mk f rs) N T bs hnk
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
                iexists (MsgT.mk f rs)
                simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                iexists v, els, ls
                iframe
              | some r =>
                rw [hsk] at Hr
                obtain ⟨rfl, hk⟩ := Hr
                wp_auto
                wp_apply (wp_AppendTag _ _ _ _ (Nat.lt_trans hnum (by decide)) htyp) $$ [$Hu $Hucap] as %u1 ⟨Hu, Hucap, -⟩
                try rw [hN]
                try rw [hT]
                ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
                ihave %Hbl := ownSlice_len _ _ _ $$ Hb
                have hks : sint.nat k = bs.length - r.length := by word
                rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
                icases (ownSlice_split_all k b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
                wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
                ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
                · iapply (ownSlice_split_all k b dq bs ⟨by word, by word⟩).2
                  iframe
                iapply HΦ
                rw [hU, hsk]
                simp only [Option.map_some]
                iframe Hb
                isplitr
                · ipureintro; simp [hk]
                simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                iexists _, els, ls
                iframe Hl
                simp at hN; rw [← hN, hks]
                simp only
                iframe
          · wp_if_destruct
            · wp_if_destruct
              · -- `Index`
                rw [← hN, ← hT]
                wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
                cases hrv : EtcdGrove.Wire.readVarint bs with
                | none =>
                  rw [hrv] at Hr; subst Hr
                  wp_auto
                  iapply HΦ
                  rw [show uint.nat (W64 6) = 6 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_index, hrv]
                  simp only [Option.map_none]
                  iframe Hb
                  isplitr
                  · ipureintro; trivial
                  iexists (MsgT.mk f rs)
                  simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                  iexists v, els, ls
                  iframe
                | some p =>
                  obtain ⟨xv, r⟩ := p
                  rw [hrv] at Hr
                  obtain ⟨rfl, hx, hk⟩ := Hr
                  wp_auto
                  have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
                  cases hct : f.index with
                  | none =>
                    iunfold PbDec.cellOwn at Hix
                    icases Hix with %Hnull
                    wp_if_destruct
                    · iapply HΦ
                      rw [show uint.nat (W64 6) = 6 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_index, hrv]
                      simp only [Option.map_some]
                      iframe Hb
                      isplitr
                      · ipureintro; simp [hk]
                      simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                      iexists _, els, ls
                      iframe Hl
                      rw [hxv]
                      simp only [PbDec.cellOwn]
                      iframe
                    · exfalso; exact Hif Hnull
                  | some t =>
                    iunfold PbDec.cellOwn at Hix
                    ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hix
                    wp_if_destruct
                    · exfalso; exact Hnn Hif
                    · iapply HΦ
                      rw [show uint.nat (W64 6) = 6 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_index, hrv]
                      simp only [Option.map_some]
                      iframe Hb
                      isplitr
                      · ipureintro; simp [hk]
                      simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                      iexists _, els, ls
                      iframe Hl
                      rw [hxv]
                      simp only [PbDec.cellOwn]
                      iframe
              · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0) ∨ (N = 4 ∧ T = 0) ∨ (N = 5 ∧ T = 0) ∨ (N = 6 ∧ T = 0) ∨ (N = 7 ∧ T = 2) ∨ (N = 8 ∧ T = 0) ∨ (N = 9 ∧ T = 2) ∨ (N = 10 ∧ T = 0) ∨ (N = 11 ∧ T = 0) ∨ (N = 12 ∧ T = 2) ∨ (N = 13 ∧ T = 0) ∨ (N = 14 ∧ T = 2)) := by
                  intro h
                  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                  all_goals first
                    | exact ‹¬num = W64 1› (by guard_hyp h1 : N = 1; word)
                    | exact ‹¬num = W64 2› (by guard_hyp h1 : N = 2; word)
                    | exact ‹¬num = W64 3› (by guard_hyp h1 : N = 3; word)
                    | exact ‹¬num = W64 4› (by guard_hyp h1 : N = 4; word)
                    | exact ‹¬num = W64 5› (by guard_hyp h1 : N = 5; word)
                    | exact ‹¬num = W64 6› (by guard_hyp h1 : N = 6; word)
                    | exact ‹¬num = W64 7› (by guard_hyp h1 : N = 7; word)
                    | exact ‹¬num = W64 8› (by guard_hyp h1 : N = 8; word)
                    | exact ‹¬num = W64 9› (by guard_hyp h1 : N = 9; word)
                    | exact ‹¬num = W64 10› (by guard_hyp h1 : N = 10; word)
                    | exact ‹¬num = W64 11› (by guard_hyp h1 : N = 11; word)
                    | exact ‹¬num = W64 12› (by guard_hyp h1 : N = 12; word)
                    | exact ‹¬num = W64 13› (by guard_hyp h1 : N = 13; word)
                    | exact ‹¬num = W64 14› (by guard_hyp h1 : N = 14; word)
                    | exact ‹¬typ = W64 0› (by guard_hyp h2 : T = 0; word)
                    | exact ‹¬typ = W64 2› (by guard_hyp h2 : T = 2; word)
                    | word
                wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
                have hU := msgDecStep_unknown (uint.nat (depth - W64 1)) (MsgT.mk f rs) N T bs hnk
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
                  iexists (MsgT.mk f rs)
                  simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                  iexists v, els, ls
                  iframe
                | some r =>
                  rw [hsk] at Hr
                  obtain ⟨rfl, hk⟩ := Hr
                  wp_auto
                  wp_apply (wp_AppendTag _ _ _ _ (Nat.lt_trans hnum (by decide)) htyp) $$ [$Hu $Hucap] as %u1 ⟨Hu, Hucap, -⟩
                  try rw [hN]
                  try rw [hT]
                  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
                  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
                  have hks : sint.nat k = bs.length - r.length := by word
                  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
                  icases (ownSlice_split_all k b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
                  wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
                  ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
                  · iapply (ownSlice_split_all k b dq bs ⟨by word, by word⟩).2
                    iframe
                  iapply HΦ
                  rw [hU, hsk]
                  simp only [Option.map_some]
                  iframe Hb
                  isplitr
                  · ipureintro; simp [hk]
                  simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                  iexists _, els, ls
                  iframe Hl
                  simp at hN; rw [← hN, hks]
                  simp only
                  iframe
            · wp_if_destruct
              · wp_if_destruct
                · -- `Entries`
                  rw [← hN, ← hT]
                  wp_apply wp_ConsumeBytes $$ [$Hb] as %sv %k %ok HR
                  rw [show uint.nat (W64 7) = 7 from rfl, show uint.nat (W64 2) = 2 from rfl, msgDecStep_entries]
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
                    iexists (MsgT.mk f rs)
                    simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                    iexists v, els, ls
                    iframe
                  | some q =>
                    obtain ⟨body, r⟩ := q
                    simp only [Option.bind_some, MsgT.f_mk, MsgT.resps_mk]
                    icases HR with ⟨%Hok, Hs, Hw⟩
                    obtain ⟨rfl, hk⟩ := Hok
                    have hbl := readLen_body_len hrl
                    wp_auto
                    ihave He := entDecSt_zero «$r0_ptr» $$ «$r0»
                    wp_apply (wp_entDecode «$r0_ptr» entEmpty sv _ body (depth - W64 1)) $$ [$He $Hs] as %ok2 ⟨Hs, %ch, He, %Hok2⟩
                    ihave Hb := Hw $$ Hs
                    by_cases hd0 : depth - W64 1 = W64 0
                    · rw [ite_eq_left_of_eq_true _ _ (eq_true hd0)] at Hok2
                      subst Hok2
                      wp_auto
                      iapply HΦ
                      rw [hd0]
                      simp only [show uint.nat (W64 0) = 0 from rfl, ite_true]
                      iframe Hb
                      isplitr
                      · ipureintro; trivial
                      iexists (MsgT.mk f rs)
                      simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                      iexists v, els, ls
                      iframe
                    · rw [ite_eq_right_of_eq_false _ _ (eq_false hd0)] at Hok2
                      have hd0' : uint.nat (depth - W64 1) ≠ 0 := fun h => hd0 (by word)
                      simp only [hd0', ite_false]
                      skip
                      cases hcd : entDecodeInto entEmpty body with
                      | none =>
                        rw [hcd] at Hok2; subst Hok2
                        rw [show entDecodeC body = none from hcd]
                        wp_auto
                        iapply HΦ
                        simp only [Option.map_none]
                        iframe Hb
                        isplitr
                        · ipureintro; trivial
                        iexists (MsgT.mk f rs)
                        simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                        iexists v, els, ls
                        iframe
                      | some ch' =>
                        rw [hcd] at Hok2
                        obtain ⟨rfl, rfl⟩ := Hok2
                        rw [show entDecodeC body = some ch from hcd]
                        wp_auto
                        wp_apply wp_slice_literal (V := Loc) [«$r0_ptr»]
                        isplitr
                        · ipureintro; rfl
                        iintro %sl1 ⟨Hsl1, -⟩
                        wp_apply wp_slice_append $$ [$Hes $Hescap $Hsl1] as %sl' ⟨Hes, Hescap, -⟩
                        skip
                        iapply HΦ
                        simp only [Option.map_some]
                        iframe Hb
                        isplitr
                        · ipureintro; simp [hk]
                        simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                        iexists _, els ++ [«$r0_ptr»], ls
                        iframe Hl
                        iframe
                        iapply BigSepL2.bigSepL2_nil.2
                        itrivial
                · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0) ∨ (N = 4 ∧ T = 0) ∨ (N = 5 ∧ T = 0) ∨ (N = 6 ∧ T = 0) ∨ (N = 7 ∧ T = 2) ∨ (N = 8 ∧ T = 0) ∨ (N = 9 ∧ T = 2) ∨ (N = 10 ∧ T = 0) ∨ (N = 11 ∧ T = 0) ∨ (N = 12 ∧ T = 2) ∨ (N = 13 ∧ T = 0) ∨ (N = 14 ∧ T = 2)) := by
                    intro h
                    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                    all_goals first
                      | exact ‹¬num = W64 1› (by guard_hyp h1 : N = 1; word)
                      | exact ‹¬num = W64 2› (by guard_hyp h1 : N = 2; word)
                      | exact ‹¬num = W64 3› (by guard_hyp h1 : N = 3; word)
                      | exact ‹¬num = W64 4› (by guard_hyp h1 : N = 4; word)
                      | exact ‹¬num = W64 5› (by guard_hyp h1 : N = 5; word)
                      | exact ‹¬num = W64 6› (by guard_hyp h1 : N = 6; word)
                      | exact ‹¬num = W64 7› (by guard_hyp h1 : N = 7; word)
                      | exact ‹¬num = W64 8› (by guard_hyp h1 : N = 8; word)
                      | exact ‹¬num = W64 9› (by guard_hyp h1 : N = 9; word)
                      | exact ‹¬num = W64 10› (by guard_hyp h1 : N = 10; word)
                      | exact ‹¬num = W64 11› (by guard_hyp h1 : N = 11; word)
                      | exact ‹¬num = W64 12› (by guard_hyp h1 : N = 12; word)
                      | exact ‹¬num = W64 13› (by guard_hyp h1 : N = 13; word)
                      | exact ‹¬num = W64 14› (by guard_hyp h1 : N = 14; word)
                      | exact ‹¬typ = W64 0› (by guard_hyp h2 : T = 0; word)
                      | exact ‹¬typ = W64 2› (by guard_hyp h2 : T = 2; word)
                      | word
                  wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
                  have hU := msgDecStep_unknown (uint.nat (depth - W64 1)) (MsgT.mk f rs) N T bs hnk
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
                    iexists (MsgT.mk f rs)
                    simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                    iexists v, els, ls
                    iframe
                  | some r =>
                    rw [hsk] at Hr
                    obtain ⟨rfl, hk⟩ := Hr
                    wp_auto
                    wp_apply (wp_AppendTag _ _ _ _ (Nat.lt_trans hnum (by decide)) htyp) $$ [$Hu $Hucap] as %u1 ⟨Hu, Hucap, -⟩
                    try rw [hN]
                    try rw [hT]
                    ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
                    ihave %Hbl := ownSlice_len _ _ _ $$ Hb
                    have hks : sint.nat k = bs.length - r.length := by word
                    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
                    icases (ownSlice_split_all k b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
                    wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
                    ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
                    · iapply (ownSlice_split_all k b dq bs ⟨by word, by word⟩).2
                      iframe
                    iapply HΦ
                    rw [hU, hsk]
                    simp only [Option.map_some]
                    iframe Hb
                    isplitr
                    · ipureintro; simp [hk]
                    simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                    iexists _, els, ls
                    iframe Hl
                    simp at hN; rw [← hN, hks]
                    simp only
                    iframe
              · wp_if_destruct
                · wp_if_destruct
                  · -- `Commit`
                    rw [← hN, ← hT]
                    wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
                    cases hrv : EtcdGrove.Wire.readVarint bs with
                    | none =>
                      rw [hrv] at Hr; subst Hr
                      wp_auto
                      iapply HΦ
                      rw [show uint.nat (W64 8) = 8 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_commit, hrv]
                      simp only [Option.map_none]
                      iframe Hb
                      isplitr
                      · ipureintro; trivial
                      iexists (MsgT.mk f rs)
                      simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                      iexists v, els, ls
                      iframe
                    | some p =>
                      obtain ⟨xv, r⟩ := p
                      rw [hrv] at Hr
                      obtain ⟨rfl, hx, hk⟩ := Hr
                      wp_auto
                      have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
                      cases hct : f.commit with
                      | none =>
                        iunfold PbDec.cellOwn at Hco
                        icases Hco with %Hnull
                        wp_if_destruct
                        · iapply HΦ
                          rw [show uint.nat (W64 8) = 8 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_commit, hrv]
                          simp only [Option.map_some]
                          iframe Hb
                          isplitr
                          · ipureintro; simp [hk]
                          simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                          iexists _, els, ls
                          iframe Hl
                          rw [hxv]
                          simp only [PbDec.cellOwn]
                          iframe
                        · exfalso; exact Hif Hnull
                      | some t =>
                        iunfold PbDec.cellOwn at Hco
                        ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hco
                        wp_if_destruct
                        · exfalso; exact Hnn Hif
                        · iapply HΦ
                          rw [show uint.nat (W64 8) = 8 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_commit, hrv]
                          simp only [Option.map_some]
                          iframe Hb
                          isplitr
                          · ipureintro; simp [hk]
                          simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                          iexists _, els, ls
                          iframe Hl
                          rw [hxv]
                          simp only [PbDec.cellOwn]
                          iframe
                  · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0) ∨ (N = 4 ∧ T = 0) ∨ (N = 5 ∧ T = 0) ∨ (N = 6 ∧ T = 0) ∨ (N = 7 ∧ T = 2) ∨ (N = 8 ∧ T = 0) ∨ (N = 9 ∧ T = 2) ∨ (N = 10 ∧ T = 0) ∨ (N = 11 ∧ T = 0) ∨ (N = 12 ∧ T = 2) ∨ (N = 13 ∧ T = 0) ∨ (N = 14 ∧ T = 2)) := by
                      intro h
                      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                      all_goals first
                        | exact ‹¬num = W64 1› (by guard_hyp h1 : N = 1; word)
                        | exact ‹¬num = W64 2› (by guard_hyp h1 : N = 2; word)
                        | exact ‹¬num = W64 3› (by guard_hyp h1 : N = 3; word)
                        | exact ‹¬num = W64 4› (by guard_hyp h1 : N = 4; word)
                        | exact ‹¬num = W64 5› (by guard_hyp h1 : N = 5; word)
                        | exact ‹¬num = W64 6› (by guard_hyp h1 : N = 6; word)
                        | exact ‹¬num = W64 7› (by guard_hyp h1 : N = 7; word)
                        | exact ‹¬num = W64 8› (by guard_hyp h1 : N = 8; word)
                        | exact ‹¬num = W64 9› (by guard_hyp h1 : N = 9; word)
                        | exact ‹¬num = W64 10› (by guard_hyp h1 : N = 10; word)
                        | exact ‹¬num = W64 11› (by guard_hyp h1 : N = 11; word)
                        | exact ‹¬num = W64 12› (by guard_hyp h1 : N = 12; word)
                        | exact ‹¬num = W64 13› (by guard_hyp h1 : N = 13; word)
                        | exact ‹¬num = W64 14› (by guard_hyp h1 : N = 14; word)
                        | exact ‹¬typ = W64 0› (by guard_hyp h2 : T = 0; word)
                        | exact ‹¬typ = W64 2› (by guard_hyp h2 : T = 2; word)
                        | word
                    wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
                    have hU := msgDecStep_unknown (uint.nat (depth - W64 1)) (MsgT.mk f rs) N T bs hnk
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
                      iexists (MsgT.mk f rs)
                      simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                      iexists v, els, ls
                      iframe
                    | some r =>
                      rw [hsk] at Hr
                      obtain ⟨rfl, hk⟩ := Hr
                      wp_auto
                      wp_apply (wp_AppendTag _ _ _ _ (Nat.lt_trans hnum (by decide)) htyp) $$ [$Hu $Hucap] as %u1 ⟨Hu, Hucap, -⟩
                      try rw [hN]
                      try rw [hT]
                      ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
                      ihave %Hbl := ownSlice_len _ _ _ $$ Hb
                      have hks : sint.nat k = bs.length - r.length := by word
                      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
                      icases (ownSlice_split_all k b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
                      wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
                      ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
                      · iapply (ownSlice_split_all k b dq bs ⟨by word, by word⟩).2
                        iframe
                      iapply HΦ
                      rw [hU, hsk]
                      simp only [Option.map_some]
                      iframe Hb
                      isplitr
                      · ipureintro; simp [hk]
                      simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                      iexists _, els, ls
                      iframe Hl
                      simp at hN; rw [← hN, hks]
                      simp only
                      iframe
                · wp_if_destruct
                  · wp_if_destruct
                    · -- `Snapshot`
                      rw [← hN, ← hT]
                      wp_apply wp_ConsumeBytes $$ [$Hb] as %sv %k %ok HR
                      rw [show uint.nat (W64 9) = 9 from rfl, show uint.nat (W64 2) = 2 from rfl, msgDecStep_snapshot]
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
                        iexists (MsgT.mk f rs)
                        simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                        iexists v, els, ls
                        iframe
                      | some q =>
                        obtain ⟨body, r⟩ := q
                        simp only [Option.bind_some, MsgT.f_mk, MsgT.resps_mk]
                        icases HR with ⟨%Hok, Hs, Hw⟩
                        obtain ⟨rfl, hk⟩ := Hok
                        have hbl := readLen_body_len hrl
                        wp_auto
                        cases hcs : f.snapshot with
                        | none =>
                          simp only [Option.getD_none]
                          have hbound : snapLen snapEmpty + body.length < 2 ^ 63 := by
                            have := hlen
                            rw [hcs] at this
                            simp only [Option.map_none, Option.getD_none] at this
                            simp only [snapLen, snapEmpty, Option.map_none, Option.getD_none]
                            omega
                          iunfold snapDecOpt at Hsn
                          icases Hsn with %Hnull
                          wp_if_destruct
                          · ihave He := snapDecSt_zero «$r0_ptr» $$ «$r0»
                            wp_apply (wp_snapDecode «$r0_ptr» snapEmpty sv _ body (depth - W64 1) hbound) $$ [$He $Hs] as %ok2 ⟨Hs, %cs', He, %Hok2⟩
                            ihave Hb := Hw $$ Hs
                            by_cases hd0 : depth - W64 1 = W64 0
                            · rw [ite_eq_left_of_eq_true _ _ (eq_true hd0)] at Hok2
                              subst Hok2
                              wp_auto
                              iapply HΦ
                              rw [hd0]
                              simp only [show uint.nat (W64 0) = 0 from rfl, ite_true]
                              iframe Hb
                              isplitr
                              · ipureintro; trivial
                              iexists (MsgT.mk { f with snapshot := some cs' } rs)
                              simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                              iexists _, els, ls
                              iframe Hl
                              simp only [snapDecOpt]
                              iframe
                            · rw [ite_eq_right_of_eq_false _ _ (eq_false hd0)] at Hok2
                              have hd0' : uint.nat (depth - W64 1) ≠ 0 := fun h => hd0 (by word)
                              simp only [hd0', ite_false]
                              have hdd : uint.nat (depth - W64 1 - W64 1) = uint.nat (depth - W64 1) - 1 := by word
                              rw [hdd] at Hok2
                              cases hcd : snapDecodeInto (uint.nat (depth - W64 1) - 1) snapEmpty body with
                              | none =>
                                rw [hcd] at Hok2; subst Hok2
                                wp_auto
                                iapply HΦ
                                simp only [Option.map_none]
                                iframe Hb
                                isplitr
                                · ipureintro; trivial
                                iexists (MsgT.mk { f with snapshot := some cs' } rs)
                                simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                                iexists _, els, ls
                                iframe Hl
                                simp only [snapDecOpt]
                                iframe
                              | some cs'' =>
                                rw [hcd] at Hok2
                                obtain ⟨rfl, rfl⟩ := Hok2
                                wp_auto
                                iapply HΦ
                                simp only [Option.map_some]
                                iframe Hb
                                isplitr
                                · ipureintro; simp [hk]
                                simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                                iexists _, els, ls
                                iframe Hl
                                simp only [snapDecOpt]
                                iframe
                          · exfalso; exact Hif Hnull
                        | some cs0 =>
                          simp only [Option.getD_some]
                          have hbound : snapLen cs0 + body.length < 2 ^ 63 := by
                            have := hlen
                            rw [hcs] at this
                            simp only [Option.map_some, Option.getD_some] at this
                            omega
                          iunfold snapDecOpt at Hsn
                          icases snapDecSt_ne _ _ $$ Hsn with ⟨%Hnn, He⟩
                          wp_if_destruct
                          · exfalso; exact Hnn Hif
                          · wp_apply (wp_snapDecode _ cs0 sv _ body (depth - W64 1) hbound) $$ [$He $Hs] as %ok2 ⟨Hs, %cs', He, %Hok2⟩
                            ihave Hb := Hw $$ Hs
                            by_cases hd0 : depth - W64 1 = W64 0
                            · rw [ite_eq_left_of_eq_true _ _ (eq_true hd0)] at Hok2
                              subst Hok2
                              wp_auto
                              iapply HΦ
                              rw [hd0]
                              simp only [show uint.nat (W64 0) = 0 from rfl, ite_true]
                              iframe Hb
                              isplitr
                              · ipureintro; trivial
                              iexists (MsgT.mk { f with snapshot := some cs' } rs)
                              simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                              iexists _, els, ls
                              iframe Hl
                              simp only [snapDecOpt]
                              iframe
                            · rw [ite_eq_right_of_eq_false _ _ (eq_false hd0)] at Hok2
                              have hd0' : uint.nat (depth - W64 1) ≠ 0 := fun h => hd0 (by word)
                              simp only [hd0', ite_false]
                              have hdd : uint.nat (depth - W64 1 - W64 1) = uint.nat (depth - W64 1) - 1 := by word
                              rw [hdd] at Hok2
                              cases hcd : snapDecodeInto (uint.nat (depth - W64 1) - 1) cs0 body with
                              | none =>
                                rw [hcd] at Hok2; subst Hok2
                                wp_auto
                                iapply HΦ
                                simp only [Option.map_none]
                                iframe Hb
                                isplitr
                                · ipureintro; trivial
                                iexists (MsgT.mk { f with snapshot := some cs' } rs)
                                simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                                iexists _, els, ls
                                iframe Hl
                                simp only [snapDecOpt]
                                iframe
                              | some cs'' =>
                                rw [hcd] at Hok2
                                obtain ⟨rfl, rfl⟩ := Hok2
                                wp_auto
                                iapply HΦ
                                simp only [Option.map_some]
                                iframe Hb
                                isplitr
                                · ipureintro; simp [hk]
                                simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                                iexists _, els, ls
                                iframe Hl
                                simp only [snapDecOpt]
                                iframe
                    · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0) ∨ (N = 4 ∧ T = 0) ∨ (N = 5 ∧ T = 0) ∨ (N = 6 ∧ T = 0) ∨ (N = 7 ∧ T = 2) ∨ (N = 8 ∧ T = 0) ∨ (N = 9 ∧ T = 2) ∨ (N = 10 ∧ T = 0) ∨ (N = 11 ∧ T = 0) ∨ (N = 12 ∧ T = 2) ∨ (N = 13 ∧ T = 0) ∨ (N = 14 ∧ T = 2)) := by
                        intro h
                        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                        all_goals first
                          | exact ‹¬num = W64 1› (by guard_hyp h1 : N = 1; word)
                          | exact ‹¬num = W64 2› (by guard_hyp h1 : N = 2; word)
                          | exact ‹¬num = W64 3› (by guard_hyp h1 : N = 3; word)
                          | exact ‹¬num = W64 4› (by guard_hyp h1 : N = 4; word)
                          | exact ‹¬num = W64 5› (by guard_hyp h1 : N = 5; word)
                          | exact ‹¬num = W64 6› (by guard_hyp h1 : N = 6; word)
                          | exact ‹¬num = W64 7› (by guard_hyp h1 : N = 7; word)
                          | exact ‹¬num = W64 8› (by guard_hyp h1 : N = 8; word)
                          | exact ‹¬num = W64 9› (by guard_hyp h1 : N = 9; word)
                          | exact ‹¬num = W64 10› (by guard_hyp h1 : N = 10; word)
                          | exact ‹¬num = W64 11› (by guard_hyp h1 : N = 11; word)
                          | exact ‹¬num = W64 12› (by guard_hyp h1 : N = 12; word)
                          | exact ‹¬num = W64 13› (by guard_hyp h1 : N = 13; word)
                          | exact ‹¬num = W64 14› (by guard_hyp h1 : N = 14; word)
                          | exact ‹¬typ = W64 0› (by guard_hyp h2 : T = 0; word)
                          | exact ‹¬typ = W64 2› (by guard_hyp h2 : T = 2; word)
                          | word
                      wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
                      have hU := msgDecStep_unknown (uint.nat (depth - W64 1)) (MsgT.mk f rs) N T bs hnk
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
                        iexists (MsgT.mk f rs)
                        simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                        iexists v, els, ls
                        iframe
                      | some r =>
                        rw [hsk] at Hr
                        obtain ⟨rfl, hk⟩ := Hr
                        wp_auto
                        wp_apply (wp_AppendTag _ _ _ _ (Nat.lt_trans hnum (by decide)) htyp) $$ [$Hu $Hucap] as %u1 ⟨Hu, Hucap, -⟩
                        try rw [hN]
                        try rw [hT]
                        ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
                        ihave %Hbl := ownSlice_len _ _ _ $$ Hb
                        have hks : sint.nat k = bs.length - r.length := by word
                        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
                        icases (ownSlice_split_all k b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
                        wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
                        ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
                        · iapply (ownSlice_split_all k b dq bs ⟨by word, by word⟩).2
                          iframe
                        iapply HΦ
                        rw [hU, hsk]
                        simp only [Option.map_some]
                        iframe Hb
                        isplitr
                        · ipureintro; simp [hk]
                        simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                        iexists _, els, ls
                        iframe Hl
                        simp at hN; rw [← hN, hks]
                        simp only
                        iframe
                  · wp_if_destruct
                    · wp_if_destruct
                      · -- `Reject`
                        rw [← hN, ← hT]
                        wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
                        cases hrv : EtcdGrove.Wire.readVarint bs with
                        | none =>
                          rw [hrv] at Hr; subst Hr
                          wp_auto
                          iapply HΦ
                          rw [show uint.nat (W64 10) = 10 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_reject, hrv]
                          simp only [Option.map_none]
                          iframe Hb
                          isplitr
                          · ipureintro; trivial
                          iexists (MsgT.mk f rs)
                          simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                          iexists v, els, ls
                          iframe
                        | some p =>
                          obtain ⟨xv, r⟩ := p
                          rw [hrv] at Hr
                          obtain ⟨rfl, hx, hk⟩ := Hr
                          wp_auto
                          have hxv : (!decide (x = W64 0)) = (xv != 0) := by
                            rw [← hx]
                            by_cases h : x = W64 0
                            · subst h; rfl
                            · simp only [h, decide_false, Bool.not_false]
                              symm
                              simp only [bne_iff_ne, ne_eq]
                              intro h'
                              apply h
                              word
                          cases hct : f.reject with
                          | none =>
                            iunfold PbDec.cellOwn at Hrj
                            icases Hrj with %Hnull
                            wp_if_destruct
                            · iapply HΦ
                              rw [show uint.nat (W64 10) = 10 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_reject, hrv]
                              simp only [Option.map_some]
                              iframe Hb
                              isplitr
                              · ipureintro; simp [hk]
                              simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                              iexists _, els, ls
                              iframe Hl
                              rw [← hxv]
                              simp only [PbDec.cellOwn]
                              iframe
                            · exfalso; exact Hif Hnull
                          | some t =>
                            iunfold PbDec.cellOwn at Hrj
                            ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hrj
                            wp_if_destruct
                            · exfalso; exact Hnn Hif
                            · iapply HΦ
                              rw [show uint.nat (W64 10) = 10 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_reject, hrv]
                              simp only [Option.map_some]
                              iframe Hb
                              isplitr
                              · ipureintro; simp [hk]
                              simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                              iexists _, els, ls
                              iframe Hl
                              rw [← hxv]
                              simp only [PbDec.cellOwn]
                              iframe
                      · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0) ∨ (N = 4 ∧ T = 0) ∨ (N = 5 ∧ T = 0) ∨ (N = 6 ∧ T = 0) ∨ (N = 7 ∧ T = 2) ∨ (N = 8 ∧ T = 0) ∨ (N = 9 ∧ T = 2) ∨ (N = 10 ∧ T = 0) ∨ (N = 11 ∧ T = 0) ∨ (N = 12 ∧ T = 2) ∨ (N = 13 ∧ T = 0) ∨ (N = 14 ∧ T = 2)) := by
                          intro h
                          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                          all_goals first
                            | exact ‹¬num = W64 1› (by guard_hyp h1 : N = 1; word)
                            | exact ‹¬num = W64 2› (by guard_hyp h1 : N = 2; word)
                            | exact ‹¬num = W64 3› (by guard_hyp h1 : N = 3; word)
                            | exact ‹¬num = W64 4› (by guard_hyp h1 : N = 4; word)
                            | exact ‹¬num = W64 5› (by guard_hyp h1 : N = 5; word)
                            | exact ‹¬num = W64 6› (by guard_hyp h1 : N = 6; word)
                            | exact ‹¬num = W64 7› (by guard_hyp h1 : N = 7; word)
                            | exact ‹¬num = W64 8› (by guard_hyp h1 : N = 8; word)
                            | exact ‹¬num = W64 9› (by guard_hyp h1 : N = 9; word)
                            | exact ‹¬num = W64 10› (by guard_hyp h1 : N = 10; word)
                            | exact ‹¬num = W64 11› (by guard_hyp h1 : N = 11; word)
                            | exact ‹¬num = W64 12› (by guard_hyp h1 : N = 12; word)
                            | exact ‹¬num = W64 13› (by guard_hyp h1 : N = 13; word)
                            | exact ‹¬num = W64 14› (by guard_hyp h1 : N = 14; word)
                            | exact ‹¬typ = W64 0› (by guard_hyp h2 : T = 0; word)
                            | exact ‹¬typ = W64 2› (by guard_hyp h2 : T = 2; word)
                            | word
                        wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
                        have hU := msgDecStep_unknown (uint.nat (depth - W64 1)) (MsgT.mk f rs) N T bs hnk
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
                          iexists (MsgT.mk f rs)
                          simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                          iexists v, els, ls
                          iframe
                        | some r =>
                          rw [hsk] at Hr
                          obtain ⟨rfl, hk⟩ := Hr
                          wp_auto
                          wp_apply (wp_AppendTag _ _ _ _ (Nat.lt_trans hnum (by decide)) htyp) $$ [$Hu $Hucap] as %u1 ⟨Hu, Hucap, -⟩
                          try rw [hN]
                          try rw [hT]
                          ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
                          ihave %Hbl := ownSlice_len _ _ _ $$ Hb
                          have hks : sint.nat k = bs.length - r.length := by word
                          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
                          icases (ownSlice_split_all k b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
                          wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
                          ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
                          · iapply (ownSlice_split_all k b dq bs ⟨by word, by word⟩).2
                            iframe
                          iapply HΦ
                          rw [hU, hsk]
                          simp only [Option.map_some]
                          iframe Hb
                          isplitr
                          · ipureintro; simp [hk]
                          simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                          iexists _, els, ls
                          iframe Hl
                          simp at hN; rw [← hN, hks]
                          simp only
                          iframe
                    · wp_if_destruct
                      · wp_if_destruct
                        · -- `RejectHint`
                          rw [← hN, ← hT]
                          wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
                          cases hrv : EtcdGrove.Wire.readVarint bs with
                          | none =>
                            rw [hrv] at Hr; subst Hr
                            wp_auto
                            iapply HΦ
                            rw [show uint.nat (W64 11) = 11 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_rejectHint, hrv]
                            simp only [Option.map_none]
                            iframe Hb
                            isplitr
                            · ipureintro; trivial
                            iexists (MsgT.mk f rs)
                            simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                            iexists v, els, ls
                            iframe
                          | some p =>
                            obtain ⟨xv, r⟩ := p
                            rw [hrv] at Hr
                            obtain ⟨rfl, hx, hk⟩ := Hr
                            wp_auto
                            have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
                            cases hct : f.rejectHint with
                            | none =>
                              iunfold PbDec.cellOwn at Hrh
                              icases Hrh with %Hnull
                              wp_if_destruct
                              · iapply HΦ
                                rw [show uint.nat (W64 11) = 11 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_rejectHint, hrv]
                                simp only [Option.map_some]
                                iframe Hb
                                isplitr
                                · ipureintro; simp [hk]
                                simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                                iexists _, els, ls
                                iframe Hl
                                rw [hxv]
                                simp only [PbDec.cellOwn]
                                iframe
                              · exfalso; exact Hif Hnull
                            | some t =>
                              iunfold PbDec.cellOwn at Hrh
                              ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hrh
                              wp_if_destruct
                              · exfalso; exact Hnn Hif
                              · iapply HΦ
                                rw [show uint.nat (W64 11) = 11 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_rejectHint, hrv]
                                simp only [Option.map_some]
                                iframe Hb
                                isplitr
                                · ipureintro; simp [hk]
                                simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                                iexists _, els, ls
                                iframe Hl
                                rw [hxv]
                                simp only [PbDec.cellOwn]
                                iframe
                        · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0) ∨ (N = 4 ∧ T = 0) ∨ (N = 5 ∧ T = 0) ∨ (N = 6 ∧ T = 0) ∨ (N = 7 ∧ T = 2) ∨ (N = 8 ∧ T = 0) ∨ (N = 9 ∧ T = 2) ∨ (N = 10 ∧ T = 0) ∨ (N = 11 ∧ T = 0) ∨ (N = 12 ∧ T = 2) ∨ (N = 13 ∧ T = 0) ∨ (N = 14 ∧ T = 2)) := by
                            intro h
                            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                            all_goals first
                              | exact ‹¬num = W64 1› (by guard_hyp h1 : N = 1; word)
                              | exact ‹¬num = W64 2› (by guard_hyp h1 : N = 2; word)
                              | exact ‹¬num = W64 3› (by guard_hyp h1 : N = 3; word)
                              | exact ‹¬num = W64 4› (by guard_hyp h1 : N = 4; word)
                              | exact ‹¬num = W64 5› (by guard_hyp h1 : N = 5; word)
                              | exact ‹¬num = W64 6› (by guard_hyp h1 : N = 6; word)
                              | exact ‹¬num = W64 7› (by guard_hyp h1 : N = 7; word)
                              | exact ‹¬num = W64 8› (by guard_hyp h1 : N = 8; word)
                              | exact ‹¬num = W64 9› (by guard_hyp h1 : N = 9; word)
                              | exact ‹¬num = W64 10› (by guard_hyp h1 : N = 10; word)
                              | exact ‹¬num = W64 11› (by guard_hyp h1 : N = 11; word)
                              | exact ‹¬num = W64 12› (by guard_hyp h1 : N = 12; word)
                              | exact ‹¬num = W64 13› (by guard_hyp h1 : N = 13; word)
                              | exact ‹¬num = W64 14› (by guard_hyp h1 : N = 14; word)
                              | exact ‹¬typ = W64 0› (by guard_hyp h2 : T = 0; word)
                              | exact ‹¬typ = W64 2› (by guard_hyp h2 : T = 2; word)
                              | word
                          wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
                          have hU := msgDecStep_unknown (uint.nat (depth - W64 1)) (MsgT.mk f rs) N T bs hnk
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
                            iexists (MsgT.mk f rs)
                            simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                            iexists v, els, ls
                            iframe
                          | some r =>
                            rw [hsk] at Hr
                            obtain ⟨rfl, hk⟩ := Hr
                            wp_auto
                            wp_apply (wp_AppendTag _ _ _ _ (Nat.lt_trans hnum (by decide)) htyp) $$ [$Hu $Hucap] as %u1 ⟨Hu, Hucap, -⟩
                            try rw [hN]
                            try rw [hT]
                            ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
                            ihave %Hbl := ownSlice_len _ _ _ $$ Hb
                            have hks : sint.nat k = bs.length - r.length := by word
                            rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
                            icases (ownSlice_split_all k b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
                            wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
                            ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
                            · iapply (ownSlice_split_all k b dq bs ⟨by word, by word⟩).2
                              iframe
                            iapply HΦ
                            rw [hU, hsk]
                            simp only [Option.map_some]
                            iframe Hb
                            isplitr
                            · ipureintro; simp [hk]
                            simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                            iexists _, els, ls
                            iframe Hl
                            simp at hN; rw [← hN, hks]
                            simp only
                            iframe
                      · wp_if_destruct
                        · wp_if_destruct
                          · -- `Context`
                            rw [← hN, ← hT]
                            wp_apply wp_ConsumeBytes $$ [$Hb] as %sv %k %ok HR
                            rw [show uint.nat (W64 12) = 12 from rfl, show uint.nat (W64 2) = 2 from rfl, msgDecStep_context]
                            cases hrl : EtcdGrove.Wire.readLen bs with
                            | none =>
                              simp only [Option.map_none]
                              icases HR with ⟨%Hok, Hb⟩
                              subst Hok
                              wp_auto
                              iapply HΦ
                              iframe Hb
                              isplitr
                              · ipureintro; trivial
                              iexists (MsgT.mk f rs)
                              simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                              iexists v, els, ls
                              iframe
                            | some q =>
                              obtain ⟨body, r⟩ := q
                              simp only [Option.map_some]
                              icases HR with ⟨%Hok, Hs, Hw⟩
                              obtain ⟨rfl, hk⟩ := Hok
                              wp_auto
                              wp_apply wp_CopyBytes $$ [$Hs] as %d ⟨Hd', Hdcap, %Hdnn, Hs⟩
                              ihave Hb := Hw $$ Hs
                              iapply HΦ
                              iframe Hb
                              isplitr
                              · ipureintro; simp [hk]
                              simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                              iexists _, els, ls
                              iframe Hl
                              simp only [PbDec.bytesOwn]
                              iframe
                              ipureintro; exact Hdnn
                          · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0) ∨ (N = 4 ∧ T = 0) ∨ (N = 5 ∧ T = 0) ∨ (N = 6 ∧ T = 0) ∨ (N = 7 ∧ T = 2) ∨ (N = 8 ∧ T = 0) ∨ (N = 9 ∧ T = 2) ∨ (N = 10 ∧ T = 0) ∨ (N = 11 ∧ T = 0) ∨ (N = 12 ∧ T = 2) ∨ (N = 13 ∧ T = 0) ∨ (N = 14 ∧ T = 2)) := by
                              intro h
                              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                              all_goals first
                                | exact ‹¬num = W64 1› (by guard_hyp h1 : N = 1; word)
                                | exact ‹¬num = W64 2› (by guard_hyp h1 : N = 2; word)
                                | exact ‹¬num = W64 3› (by guard_hyp h1 : N = 3; word)
                                | exact ‹¬num = W64 4› (by guard_hyp h1 : N = 4; word)
                                | exact ‹¬num = W64 5› (by guard_hyp h1 : N = 5; word)
                                | exact ‹¬num = W64 6› (by guard_hyp h1 : N = 6; word)
                                | exact ‹¬num = W64 7› (by guard_hyp h1 : N = 7; word)
                                | exact ‹¬num = W64 8› (by guard_hyp h1 : N = 8; word)
                                | exact ‹¬num = W64 9› (by guard_hyp h1 : N = 9; word)
                                | exact ‹¬num = W64 10› (by guard_hyp h1 : N = 10; word)
                                | exact ‹¬num = W64 11› (by guard_hyp h1 : N = 11; word)
                                | exact ‹¬num = W64 12› (by guard_hyp h1 : N = 12; word)
                                | exact ‹¬num = W64 13› (by guard_hyp h1 : N = 13; word)
                                | exact ‹¬num = W64 14› (by guard_hyp h1 : N = 14; word)
                                | exact ‹¬typ = W64 0› (by guard_hyp h2 : T = 0; word)
                                | exact ‹¬typ = W64 2› (by guard_hyp h2 : T = 2; word)
                                | word
                            wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
                            have hU := msgDecStep_unknown (uint.nat (depth - W64 1)) (MsgT.mk f rs) N T bs hnk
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
                              iexists (MsgT.mk f rs)
                              simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                              iexists v, els, ls
                              iframe
                            | some r =>
                              rw [hsk] at Hr
                              obtain ⟨rfl, hk⟩ := Hr
                              wp_auto
                              wp_apply (wp_AppendTag _ _ _ _ (Nat.lt_trans hnum (by decide)) htyp) $$ [$Hu $Hucap] as %u1 ⟨Hu, Hucap, -⟩
                              try rw [hN]
                              try rw [hT]
                              ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
                              ihave %Hbl := ownSlice_len _ _ _ $$ Hb
                              have hks : sint.nat k = bs.length - r.length := by word
                              rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
                              icases (ownSlice_split_all k b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
                              wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
                              ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
                              · iapply (ownSlice_split_all k b dq bs ⟨by word, by word⟩).2
                                iframe
                              iapply HΦ
                              rw [hU, hsk]
                              simp only [Option.map_some]
                              iframe Hb
                              isplitr
                              · ipureintro; simp [hk]
                              simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                              iexists _, els, ls
                              iframe Hl
                              simp at hN; rw [← hN, hks]
                              simp only
                              iframe
                        · wp_if_destruct
                          · wp_if_destruct
                            · -- `Vote`
                              rw [← hN, ← hT]
                              wp_apply wp_ConsumeVarint $$ [$Hb] as %x %k %ok ⟨Hb, %Hr⟩
                              cases hrv : EtcdGrove.Wire.readVarint bs with
                              | none =>
                                rw [hrv] at Hr; subst Hr
                                wp_auto
                                iapply HΦ
                                rw [show uint.nat (W64 13) = 13 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_vote, hrv]
                                simp only [Option.map_none]
                                iframe Hb
                                isplitr
                                · ipureintro; trivial
                                iexists (MsgT.mk f rs)
                                simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                                iexists v, els, ls
                                iframe
                              | some p =>
                                obtain ⟨xv, r⟩ := p
                                rw [hrv] at Hr
                                obtain ⟨rfl, hx, hk⟩ := Hr
                                wp_auto
                                have hxv : x = BitVec.ofNat 64 xv := by rw [← hx]; simp [uint.nat]
                                cases hct : f.vote with
                                | none =>
                                  iunfold PbDec.cellOwn at Hvo
                                  icases Hvo with %Hnull
                                  wp_if_destruct
                                  · iapply HΦ
                                    rw [show uint.nat (W64 13) = 13 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_vote, hrv]
                                    simp only [Option.map_some]
                                    iframe Hb
                                    isplitr
                                    · ipureintro; simp [hk]
                                    simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                                    iexists _, els, ls
                                    iframe Hl
                                    rw [hxv]
                                    simp only [PbDec.cellOwn]
                                    iframe
                                  · exfalso; exact Hif Hnull
                                | some t =>
                                  iunfold PbDec.cellOwn at Hvo
                                  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hvo
                                  wp_if_destruct
                                  · exfalso; exact Hnn Hif
                                  · iapply HΦ
                                    rw [show uint.nat (W64 13) = 13 from rfl, show uint.nat (W64 0) = 0 from rfl, msgDecStep_vote, hrv]
                                    simp only [Option.map_some]
                                    iframe Hb
                                    isplitr
                                    · ipureintro; simp [hk]
                                    simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                                    iexists _, els, ls
                                    iframe Hl
                                    rw [hxv]
                                    simp only [PbDec.cellOwn]
                                    iframe
                            · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0) ∨ (N = 4 ∧ T = 0) ∨ (N = 5 ∧ T = 0) ∨ (N = 6 ∧ T = 0) ∨ (N = 7 ∧ T = 2) ∨ (N = 8 ∧ T = 0) ∨ (N = 9 ∧ T = 2) ∨ (N = 10 ∧ T = 0) ∨ (N = 11 ∧ T = 0) ∨ (N = 12 ∧ T = 2) ∨ (N = 13 ∧ T = 0) ∨ (N = 14 ∧ T = 2)) := by
                                intro h
                                rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                                all_goals first
                                  | exact ‹¬num = W64 1› (by guard_hyp h1 : N = 1; word)
                                  | exact ‹¬num = W64 2› (by guard_hyp h1 : N = 2; word)
                                  | exact ‹¬num = W64 3› (by guard_hyp h1 : N = 3; word)
                                  | exact ‹¬num = W64 4› (by guard_hyp h1 : N = 4; word)
                                  | exact ‹¬num = W64 5› (by guard_hyp h1 : N = 5; word)
                                  | exact ‹¬num = W64 6› (by guard_hyp h1 : N = 6; word)
                                  | exact ‹¬num = W64 7› (by guard_hyp h1 : N = 7; word)
                                  | exact ‹¬num = W64 8› (by guard_hyp h1 : N = 8; word)
                                  | exact ‹¬num = W64 9› (by guard_hyp h1 : N = 9; word)
                                  | exact ‹¬num = W64 10› (by guard_hyp h1 : N = 10; word)
                                  | exact ‹¬num = W64 11› (by guard_hyp h1 : N = 11; word)
                                  | exact ‹¬num = W64 12› (by guard_hyp h1 : N = 12; word)
                                  | exact ‹¬num = W64 13› (by guard_hyp h1 : N = 13; word)
                                  | exact ‹¬num = W64 14› (by guard_hyp h1 : N = 14; word)
                                  | exact ‹¬typ = W64 0› (by guard_hyp h2 : T = 0; word)
                                  | exact ‹¬typ = W64 2› (by guard_hyp h2 : T = 2; word)
                                  | word
                              wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
                              have hU := msgDecStep_unknown (uint.nat (depth - W64 1)) (MsgT.mk f rs) N T bs hnk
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
                                iexists (MsgT.mk f rs)
                                simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                                iexists v, els, ls
                                iframe
                              | some r =>
                                rw [hsk] at Hr
                                obtain ⟨rfl, hk⟩ := Hr
                                wp_auto
                                wp_apply (wp_AppendTag _ _ _ _ (Nat.lt_trans hnum (by decide)) htyp) $$ [$Hu $Hucap] as %u1 ⟨Hu, Hucap, -⟩
                                try rw [hN]
                                try rw [hT]
                                ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
                                ihave %Hbl := ownSlice_len _ _ _ $$ Hb
                                have hks : sint.nat k = bs.length - r.length := by word
                                rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
                                icases (ownSlice_split_all k b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
                                wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
                                ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
                                · iapply (ownSlice_split_all k b dq bs ⟨by word, by word⟩).2
                                  iframe
                                iapply HΦ
                                rw [hU, hsk]
                                simp only [Option.map_some]
                                iframe Hb
                                isplitr
                                · ipureintro; simp [hk]
                                simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                                iexists _, els, ls
                                iframe Hl
                                simp at hN; rw [← hN, hks]
                                simp only
                                iframe
                          · wp_if_destruct
                            · wp_if_destruct
                              · -- `Responses`
                                rw [← hN, ← hT]
                                wp_apply wp_ConsumeBytes $$ [$Hb] as %sv %k %ok HR
                                rw [show uint.nat (W64 14) = 14 from rfl, show uint.nat (W64 2) = 2 from rfl, msgDecStep_responses]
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
                                  iexists (MsgT.mk f rs)
                                  simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                                  iexists v, els, ls
                                  iframe
                                | some q =>
                                  obtain ⟨body, r⟩ := q
                                  simp only [Option.bind_some, MsgT.f_mk, MsgT.resps_mk]
                                  icases HR with ⟨%Hok, Hs, Hw⟩
                                  obtain ⟨rfl, hk⟩ := Hok
                                  have hbl := readLen_body_len hrl
                                  wp_auto
                                  ihave He := msgDecSt_zero «$r0_ptr» $$ «$r0»
                                  have hbound : msgLen msgEmpty + body.length < 2 ^ 63 := by
                                    simp only [msgLen, msgEmpty, msgFEmpty, MsgT.f_mk, Option.map_none, Option.getD_none]
                                    omega
                                  iunfold msgDecodeT at IH
                                  wp_apply IH $$ %«$r0_ptr» %msgEmpty %sv %dq %body %(depth - W64 1) %hbound [$He $Hs] as %ok2 ⟨Hs, %ch, He, %Hok2⟩
                                  ihave Hb := Hw $$ Hs
                                  by_cases hd0 : depth - W64 1 = W64 0
                                  · rw [ite_eq_left_of_eq_true _ _ (eq_true hd0)] at Hok2
                                    subst Hok2
                                    wp_auto
                                    iapply HΦ
                                    rw [hd0]
                                    simp only [show uint.nat (W64 0) = 0 from rfl, ite_true]
                                    iframe Hb
                                    isplitr
                                    · ipureintro; trivial
                                    iexists (MsgT.mk f rs)
                                    simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                                    iexists v, els, ls
                                    iframe
                                  · rw [ite_eq_right_of_eq_false _ _ (eq_false hd0)] at Hok2
                                    have hd0' : uint.nat (depth - W64 1) ≠ 0 := fun h => hd0 (by word)
                                    simp only [hd0', ite_false]
                                    have hdd : uint.nat (depth - W64 1 - W64 1) = uint.nat (depth - W64 1) - 1 := by word
                                    rw [hdd] at Hok2
                                    cases hcd : msgDecodeInto (uint.nat (depth - W64 1) - 1) msgEmpty body with
                                    | none =>
                                      rw [hcd] at Hok2; subst Hok2
                                      skip
                                      wp_auto
                                      iapply HΦ
                                      simp only [Option.map_none]
                                      iframe Hb
                                      isplitr
                                      · ipureintro; trivial
                                      iexists (MsgT.mk f rs)
                                      simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                                      iexists v, els, ls
                                      iframe
                                    | some ch' =>
                                      rw [hcd] at Hok2
                                      obtain ⟨rfl, rfl⟩ := Hok2
                                      skip
                                      wp_auto
                                      wp_apply wp_slice_literal (V := Loc) [«$r0_ptr»]
                                      isplitr
                                      · ipureintro; rfl
                                      iintro %sl1 ⟨Hsl1, -⟩
                                      wp_apply wp_slice_append $$ [$Hrs $Hrscap $Hsl1] as %sl' ⟨Hrs, Hrscap, -⟩
                                      ihave Hresps := respsDecSt_snoc _ _ _ _ $$ [$Hresps $He]
                                      iapply HΦ
                                      simp only [Option.map_some]
                                      iframe Hb
                                      isplitr
                                      · ipureintro; simp [hk]
                                      simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                                      iexists _, els, ls ++ [«$r0_ptr»]
                                      iframe Hl
                                      iframe
                              · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0) ∨ (N = 4 ∧ T = 0) ∨ (N = 5 ∧ T = 0) ∨ (N = 6 ∧ T = 0) ∨ (N = 7 ∧ T = 2) ∨ (N = 8 ∧ T = 0) ∨ (N = 9 ∧ T = 2) ∨ (N = 10 ∧ T = 0) ∨ (N = 11 ∧ T = 0) ∨ (N = 12 ∧ T = 2) ∨ (N = 13 ∧ T = 0) ∨ (N = 14 ∧ T = 2)) := by
                                  intro h
                                  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                                  all_goals first
                                    | exact ‹¬num = W64 1› (by guard_hyp h1 : N = 1; word)
                                    | exact ‹¬num = W64 2› (by guard_hyp h1 : N = 2; word)
                                    | exact ‹¬num = W64 3› (by guard_hyp h1 : N = 3; word)
                                    | exact ‹¬num = W64 4› (by guard_hyp h1 : N = 4; word)
                                    | exact ‹¬num = W64 5› (by guard_hyp h1 : N = 5; word)
                                    | exact ‹¬num = W64 6› (by guard_hyp h1 : N = 6; word)
                                    | exact ‹¬num = W64 7› (by guard_hyp h1 : N = 7; word)
                                    | exact ‹¬num = W64 8› (by guard_hyp h1 : N = 8; word)
                                    | exact ‹¬num = W64 9› (by guard_hyp h1 : N = 9; word)
                                    | exact ‹¬num = W64 10› (by guard_hyp h1 : N = 10; word)
                                    | exact ‹¬num = W64 11› (by guard_hyp h1 : N = 11; word)
                                    | exact ‹¬num = W64 12› (by guard_hyp h1 : N = 12; word)
                                    | exact ‹¬num = W64 13› (by guard_hyp h1 : N = 13; word)
                                    | exact ‹¬num = W64 14› (by guard_hyp h1 : N = 14; word)
                                    | exact ‹¬typ = W64 0› (by guard_hyp h2 : T = 0; word)
                                    | exact ‹¬typ = W64 2› (by guard_hyp h2 : T = 2; word)
                                    | word
                                wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
                                have hU := msgDecStep_unknown (uint.nat (depth - W64 1)) (MsgT.mk f rs) N T bs hnk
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
                                  iexists (MsgT.mk f rs)
                                  simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                                  iexists v, els, ls
                                  iframe
                                | some r =>
                                  rw [hsk] at Hr
                                  obtain ⟨rfl, hk⟩ := Hr
                                  wp_auto
                                  wp_apply (wp_AppendTag _ _ _ _ (Nat.lt_trans hnum (by decide)) htyp) $$ [$Hu $Hucap] as %u1 ⟨Hu, Hucap, -⟩
                                  try rw [hN]
                                  try rw [hT]
                                  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
                                  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
                                  have hks : sint.nat k = bs.length - r.length := by word
                                  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
                                  icases (ownSlice_split_all k b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
                                  wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
                                  ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
                                  · iapply (ownSlice_split_all k b dq bs ⟨by word, by word⟩).2
                                    iframe
                                  iapply HΦ
                                  rw [hU, hsk]
                                  simp only [Option.map_some]
                                  iframe Hb
                                  isplitr
                                  · ipureintro; simp [hk]
                                  simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                                  iexists _, els, ls
                                  iframe Hl
                                  simp at hN; rw [← hN, hks]
                                  simp only
                                  iframe
                            · have hnk : ¬ ((N = 1 ∧ T = 0) ∨ (N = 2 ∧ T = 0) ∨ (N = 3 ∧ T = 0) ∨ (N = 4 ∧ T = 0) ∨ (N = 5 ∧ T = 0) ∨ (N = 6 ∧ T = 0) ∨ (N = 7 ∧ T = 2) ∨ (N = 8 ∧ T = 0) ∨ (N = 9 ∧ T = 2) ∨ (N = 10 ∧ T = 0) ∨ (N = 11 ∧ T = 0) ∨ (N = 12 ∧ T = 2) ∨ (N = 13 ∧ T = 0) ∨ (N = 14 ∧ T = 2)) := by
                                intro h
                                rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                                all_goals first
                                  | exact ‹¬num = W64 1› (by guard_hyp h1 : N = 1; word)
                                  | exact ‹¬num = W64 2› (by guard_hyp h1 : N = 2; word)
                                  | exact ‹¬num = W64 3› (by guard_hyp h1 : N = 3; word)
                                  | exact ‹¬num = W64 4› (by guard_hyp h1 : N = 4; word)
                                  | exact ‹¬num = W64 5› (by guard_hyp h1 : N = 5; word)
                                  | exact ‹¬num = W64 6› (by guard_hyp h1 : N = 6; word)
                                  | exact ‹¬num = W64 7› (by guard_hyp h1 : N = 7; word)
                                  | exact ‹¬num = W64 8› (by guard_hyp h1 : N = 8; word)
                                  | exact ‹¬num = W64 9› (by guard_hyp h1 : N = 9; word)
                                  | exact ‹¬num = W64 10› (by guard_hyp h1 : N = 10; word)
                                  | exact ‹¬num = W64 11› (by guard_hyp h1 : N = 11; word)
                                  | exact ‹¬num = W64 12› (by guard_hyp h1 : N = 12; word)
                                  | exact ‹¬num = W64 13› (by guard_hyp h1 : N = 13; word)
                                  | exact ‹¬num = W64 14› (by guard_hyp h1 : N = 14; word)
                                  | exact ‹¬typ = W64 0› (by guard_hyp h2 : T = 0; word)
                                  | exact ‹¬typ = W64 2› (by guard_hyp h2 : T = 2; word)
                                  | word
                              wp_apply wp_SkipField $$ [$Hb] as %k %ok ⟨Hb, %Hr⟩
                              have hU := msgDecStep_unknown (uint.nat (depth - W64 1)) (MsgT.mk f rs) N T bs hnk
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
                                iexists (MsgT.mk f rs)
                                simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                                iexists v, els, ls
                                iframe
                              | some r =>
                                rw [hsk] at Hr
                                obtain ⟨rfl, hk⟩ := Hr
                                wp_auto
                                wp_apply (wp_AppendTag _ _ _ _ (Nat.lt_trans hnum (by decide)) htyp) $$ [$Hu $Hucap] as %u1 ⟨Hu, Hucap, -⟩
                                try rw [hN]
                                try rw [hT]
                                ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
                                ihave %Hbl := ownSlice_len _ _ _ $$ Hb
                                have hks : sint.nat k = bs.length - r.length := by word
                                rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
                                icases (ownSlice_split_all k b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
                                wp_apply wp_slice_append $$ [$Hu $Hucap $Hb1] as %u2 ⟨Hu, Hucap, Hb1⟩
                                ihave Hb : b ↦*{dq} bs $$ [Hb1 Hb2]
                                · iapply (ownSlice_split_all k b dq bs ⟨by word, by word⟩).2
                                  iframe
                                iapply HΦ
                                rw [hU, hsk]
                                simp only [Option.map_some]
                                iframe Hb
                                isplitr
                                · ipureintro; simp [hk]
                                simp only [msgDecSt, MsgT.setUf, MsgT.f_mk, MsgT.resps_mk]
                                iexists _, els, ls
                                iframe Hl
                                rw [hks]
                                simp only
                                iframe

end proof

end EtcdGrove
end Perennial
