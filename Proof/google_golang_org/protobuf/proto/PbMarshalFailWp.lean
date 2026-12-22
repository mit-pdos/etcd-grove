/-
**The protobuf model's marshal refuses a content that does not marshal** (#37, `PbMarshalFailOk`,
2026-12-04): `modelMarshal` (`models/protobuf-go/proto/model.go`) at a type meeting `PbMarshalFailOk`, of
a content `c` with `¬ marshals`, returns a non-`nil` error, in its three forms: uncached on a frozen
message (its own `PbModelSize(false)` gives the contract's witness), cached on a frozen message holding
`pbFailFresh` (`PbFailFresh.lean`), and cached on a fresh owned message (`O.ownCFresh`, whose cached size
`PbOwnedOk` gives). The size pass and the buffer's growth are `MarshalOptions.modelMarshal.wp_proofPb`'s
(`PbCodecOkWp.lean`); the fresh append then returns `nil` only for an `appendOk` content, which marshals,
so it returns an error and `modelMarshal` returns it (its `PbModelIsInit` check is never reached), with
the buffer the append gives back, and `b`'s array: the append's (`sliceKeep_ptr`) when `b` was large
enough, else `b` itself, which `make` and `copy` only read (for grpc's `codecV2.Marshal`, which puts its
pooled buffer back on error).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbFailFresh
public import Proof.google_golang_org.protobuf.proto.PbCodecOkWp

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]

set_option goose.wp.extras true

/-- **`o.modelMarshal(b, x)` with `UseCachedSize` and `AllowPartial` unset, at a `PbMarshalFailOk` type,
of a content that does not marshal** (see the file header): a non-`nil` error. -/
theorem wp_modelMarshalFail_pb (I : PbTypeC GF) (O : PbOwned I) (hfo : PbMarshalFailOk I O)
    (o : google_golang_org.protobuf.proto.MarshalOptions)
    (ho1 : o.UseCachedSize' = false) (ho2 : o.AllowPartial' = false)
    (l : Loc) (c : I.data.C) (b : GoSlice) (xs : List w8)
    (hm : ¬ I.data.marshals (I.data.modelOf c)) (hs : xs.length + I.data.size c < 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ I.data.roC l c ∗
        b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (o @!! google_golang_org.protobuf.proto.MarshalOptions.ty
        @!! go!"modelMarshal")) (Val #b))
        (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
    {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
        (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗
        (⌜b'.ptr = b.ptr ∧ b'.cap = b.cap⌝ ∨ ∃ (ys : List w8), b ↦* ys ∗ ownSliceCap w8 b (DFrac.own 1)) ∗
        ⌜err ≠ GoInterface.nil⌝ }} := by
  obtain ⟨fresh, ⟨appendOk, hok, hpers, -, wp_Append⟩, wp_Size⟩ := pbMarshalFailOk_fresh I O hfo
  obtain ⟨nu, ap, de, uc⟩ := o
  simp only at ho1 ho2
  subst ho1 ho2
  wp_start as ⟨#Hro, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_Size l c) $$ [$Hat $Hro] as %n ⟨%Hn, Hfr⟩
  have hn : sint.Z n = I.data.size c := Hn (by omega)
  ihave Hfr := Hfr $$ %(by omega)
  haveI := hpers l c
  icases Hfr with #Hfr
  by_cases hg : sint.Z b.cap < sint.Z (b.len + n)
  · rw [decide_eq_true hg]
    wp_auto
    wp_apply (proto.growcap.wp_proofCore b.cap (b.len + n) (by omega) hg) as %nc %Hnc
    wp_apply (wp_slice_make3 (V := w8) b.len nc ⟨Hwf.1, by omega⟩) as %nb ⟨Hnb, Hnbcap, %Hnbc⟩
    wp_apply wp_slice_copy nb _ b xs (DFrac.own 1) $$ [$Hnb $Hb] as %k ⟨-, Hnb, Hb⟩
    have hx : List.take (List.replicate (sint.nat b.len) (zero_val w8)).length xs ++
        List.drop xs.length (List.replicate (sint.nat b.len) (zero_val w8)) = xs := by
      rw [List.length_replicate, ← Hlen.1]; simp
    rw [hx]
    wp_apply (wp_Append l c nb xs (by omega)) $$ [$Hat $Hro $Hfr $Hnb $Hnbcap] as %b' %err ⟨Hbuf, -, %Herr⟩
    by_cases he : err = GoInterface.nil
    · exact (hm (hok c (Herr he))).elim
    obtain ⟨i, rfl⟩ : ∃ i, err = GoInterface.ok i := by
      cases err with
      | nil => exact absurd rfl he
      | ok i => exact ⟨i, rfl⟩
    wp_auto
    iapply HΦ
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hb Hcap]
    · iright
      iexists xs
      iframe
    ipureintro; exact he
  · rw [decide_eq_false hg]
    wp_auto
    wp_apply (wp_Append l c b xs (by omega)) $$ [$Hat $Hro $Hfr $Hb $Hcap] as %b' %err ⟨Hbuf, Hkp, %Herr⟩
    by_cases he : err = GoInterface.nil
    · exact (hm (hok c (Herr he))).elim
    obtain ⟨i, rfl⟩ : ∃ i, err = GoInterface.ok i := by
      cases err with
      | nil => exact absurd rfl he
      | ok i => exact ⟨i, rfl⟩
    wp_auto
    iapply HΦ
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iapply sliceKeep_ptr
      iexact Hkp
    ipureintro; exact he

/-- **`o.modelMarshal(b, x)` with `UseCachedSize` set and `AllowPartial` unset, at a `PbMarshalFailOk`
type, of a content that does not marshal, the message holding `pbFailFresh`** (see the file header): a
non-`nil` error. -/
theorem wp_modelMarshalCachedFail_pb (I : PbTypeC GF)
    (o : google_golang_org.protobuf.proto.MarshalOptions)
    (ho1 : o.UseCachedSize' = true) (ho2 : o.AllowPartial' = false)
    (l : Loc) (c : I.data.C) (b : GoSlice) (xs : List w8)
    (hm : ¬ I.data.marshals (I.data.modelOf c)) (hs : xs.length + I.data.size c < 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ I.data.roC l c ∗
        pbFailFresh I l c ∗ b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (o @!! google_golang_org.protobuf.proto.MarshalOptions.ty
        @!! go!"modelMarshal")) (Val #b))
        (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
    {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
        (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗
        (⌜b'.ptr = b.ptr ∧ b'.cap = b.cap⌝ ∨ ∃ (ys : List w8), b ↦* ys ∗ ownSliceCap w8 b (DFrac.own 1)) ∗
        ⌜err ≠ GoInterface.nil⌝ }} := by
  obtain ⟨nu, ap, de, uc⟩ := o
  simp only at ho1 ho2
  subst ho1 ho2
  wp_start as ⟨#Hro, #Hpf, Hb, Hcap⟩
  iunfold pbFailFresh at Hpf
  icases Hpf with ⟨%fresh, %hf, Hfr⟩
  obtain ⟨appendOk, hok, hpers, wp_Size, wp_Append⟩ := hf
  haveI := hpers l c
  icases Hfr with #Hfr
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_Size l c (by omega)) $$ [$Hat $Hro $Hfr] as %n %hn
  by_cases hg : sint.Z b.cap < sint.Z (b.len + n)
  · rw [decide_eq_true hg]
    wp_auto
    wp_apply (proto.growcap.wp_proofCore b.cap (b.len + n) (by omega) hg) as %nc %Hnc
    wp_apply (wp_slice_make3 (V := w8) b.len nc ⟨Hwf.1, by omega⟩) as %nb ⟨Hnb, Hnbcap, %Hnbc⟩
    wp_apply wp_slice_copy nb _ b xs (DFrac.own 1) $$ [$Hnb $Hb] as %k ⟨-, Hnb, Hb⟩
    have hx : List.take (List.replicate (sint.nat b.len) (zero_val w8)).length xs ++
        List.drop xs.length (List.replicate (sint.nat b.len) (zero_val w8)) = xs := by
      rw [List.length_replicate, ← Hlen.1]; simp
    rw [hx]
    wp_apply (wp_Append l c nb xs (by omega)) $$ [$Hat $Hro $Hfr $Hnb $Hnbcap] as %b' %err ⟨Hbuf, -, %Herr⟩
    by_cases he : err = GoInterface.nil
    · exact (hm (hok c (Herr he))).elim
    obtain ⟨i, rfl⟩ : ∃ i, err = GoInterface.ok i := by
      cases err with
      | nil => exact absurd rfl he
      | ok i => exact ⟨i, rfl⟩
    wp_auto
    iapply HΦ
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hb Hcap]
    · iright
      iexists xs
      iframe
    ipureintro; exact he
  · rw [decide_eq_false hg]
    wp_auto
    wp_apply (wp_Append l c b xs (by omega)) $$ [$Hat $Hro $Hfr $Hb $Hcap] as %b' %err ⟨Hbuf, Hkp, %Herr⟩
    by_cases he : err = GoInterface.nil
    · exact (hm (hok c (Herr he))).elim
    obtain ⟨i, rfl⟩ : ∃ i, err = GoInterface.ok i := by
      cases err with
      | nil => exact absurd rfl he
      | ok i => exact ⟨i, rfl⟩
    wp_auto
    iapply HΦ
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iapply sliceKeep_ptr
      iexact Hkp
    ipureintro; exact he

/-- **`o.modelMarshal(b, x)` with `UseCachedSize` set and `AllowPartial` unset, of a fresh owned message
whose content does not marshal** (see the file header): a non-`nil` error, the message given back. -/
theorem wp_modelMarshalCachedFail_owned (I : PbTypeC GF) (O : PbOwned I) (hown : PbOwnedOk I O)
    (hfo : PbMarshalFailOk I O)
    (o : google_golang_org.protobuf.proto.MarshalOptions)
    (ho1 : o.UseCachedSize' = true) (ho2 : o.AllowPartial' = false)
    (l : Loc) (c : I.data.C) (b : GoSlice) (xs : List w8)
    (hm : ¬ I.data.marshals (I.data.modelOf c)) (hs : xs.length + I.data.size c < 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ O.ownCFresh l c ∗
        b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (o @!! google_golang_org.protobuf.proto.MarshalOptions.ty
        @!! go!"modelMarshal")) (Val #b))
        (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
    {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
        O.ownCFresh l c ∗ (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗
        (⌜b'.ptr = b.ptr ∧ b'.cap = b.cap⌝ ∨ ∃ (ys : List w8), b ↦* ys ∗ ownSliceCap w8 b (DFrac.own 1)) ∗
        ⌜err ≠ GoInterface.nil⌝ }} := by
  obtain ⟨-, -, -, -, -, -, wp_Size, -, -, -, -, -⟩ := hown
  obtain ⟨appendOk, _fresh, hok, -, -, -, -, wp_Append, -, -⟩ := hfo
  obtain ⟨nu, ap, de, uc⟩ := o
  simp only at ho1 ho2
  subst ho1 ho2
  wp_start as ⟨Hown, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_Size l c (by omega)) $$ [$Hat $Hown] as %n ⟨%hn, Hown⟩
  by_cases hg : sint.Z b.cap < sint.Z (b.len + n)
  · rw [decide_eq_true hg]
    wp_auto
    wp_apply (proto.growcap.wp_proofCore b.cap (b.len + n) (by omega) hg) as %nc %Hnc
    wp_apply (wp_slice_make3 (V := w8) b.len nc ⟨Hwf.1, by omega⟩) as %nb ⟨Hnb, Hnbcap, %Hnbc⟩
    wp_apply wp_slice_copy nb _ b xs (DFrac.own 1) $$ [$Hnb $Hb] as %k ⟨-, Hnb, Hb⟩
    have hx : List.take (List.replicate (sint.nat b.len) (zero_val w8)).length xs ++
        List.drop xs.length (List.replicate (sint.nat b.len) (zero_val w8)) = xs := by
      rw [List.length_replicate, ← Hlen.1]; simp
    rw [hx]
    wp_apply (wp_Append l c nb xs (by omega)) $$ [$Hat $Hown $Hnb $Hnbcap] as %b' %err ⟨Hown, Hbuf, -, %Herr⟩
    by_cases he : err = GoInterface.nil
    · exact (hm (hok c (Herr he))).elim
    obtain ⟨i, rfl⟩ : ∃ i, err = GoInterface.ok i := by
      cases err with
      | nil => exact absurd rfl he
      | ok i => exact ⟨i, rfl⟩
    wp_auto
    iapply HΦ
    iframe Hown
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hb Hcap]
    · iright
      iexists xs
      iframe
    ipureintro; exact he
  · rw [decide_eq_false hg]
    wp_auto
    wp_apply (wp_Append l c b xs (by omega)) $$ [$Hat $Hown $Hb $Hcap] as %b' %err ⟨Hown, Hbuf, Hkp, %Herr⟩
    by_cases he : err = GoInterface.nil
    · exact (hm (hok c (Herr he))).elim
    obtain ⟨i, rfl⟩ : ∃ i, err = GoInterface.ok i := by
      cases err with
      | nil => exact absurd rfl he
      | ok i => exact ⟨i, rfl⟩
    wp_auto
    iapply HΦ
    iframe Hown
    isplitl [Hbuf]
    · iexact Hbuf
    isplitl [Hkp]
    · iapply sliceKeep_ptr
      iexact Hkp
    ipureintro; exact he

end proof

end EtcdGrove
end Perennial
