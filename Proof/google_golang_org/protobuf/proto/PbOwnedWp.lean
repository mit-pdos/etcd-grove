/-
**The protobuf model's cached marshal of an owned message** (#37 S4.0, 2026-12-03): `o.modelMarshal(b, x)`
with `UseCachedSize` set and `AllowPartial` unset, at a type whose owned methods meet `PbOwnedOk`
(`PbOwned.lean`), of a fresh owned message (`ownCFresh`), taken and given back. As
`wp_modelMarshalCached_pb` (`PbCodecOkWp.lean`), with `roC ∗ pbCacheFresh` replaced by `ownCFresh`:
for the proofs of `proto.MarshalAppendCachedPbOwned` and `proto.MarshalCachedPbOwned`.

`wp_modelMarshal_owned` (2026-12-12, pbfrac): the default marshal (`UseCachedSize` unset) of an owned message
(`ownC`), as `MarshalOptions.modelMarshal.wp_proofPb` with `roC` replaced by `ownC`: its size pass `PbModelSize(false)` leaves
`ownCFresh`, on which the append pass and the required-field check run; the message comes back fresh. For
the proof of `proto.MarshalPbOwned`. Over `PbOwnedMarshalOk` (`MarshalOptions.modelMarshal.wp_proofOwnedM`, 2026-12-12, pinsnap: the
five conjuncts it uses), at a `PbOwnedOk` instance `wp_modelMarshal_owned`; `wp_marshalPbOwnedM` is
`proto.Marshal` over it, the proof of both `proto.MarshalPbOwned` and `proto.MarshalPbOwnedM`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbOwned
public import Proof.google_golang_org.protobuf.proto.PbCodecOkWp
public import Spec.google_golang_org.protobuf.proto.MarshalPbOwnedM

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

/-- **`o.modelMarshal(b, x)` with `UseCachedSize` set and `AllowPartial` unset, of a fresh owned
message** (see the file header): `b`'s array comes back untouched when the result does not fit it. -/
theorem wp_modelMarshalCached_owned (I : PbTypeC GF) (O : PbOwned I) (hown : PbOwnedOk I O)
    (o : google_golang_org.protobuf.proto.MarshalOptions)
    (ho1 : o.UseCachedSize' = true) (ho2 : o.AllowPartial' = false)
    (l : Loc) (c : I.data.C) (b : GoSlice) (xs : List w8)
    (hm : I.data.marshals (I.data.modelOf c)) (hs : xs.length + I.data.size c < 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ O.ownCFresh l c ∗
        b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (o @!! google_golang_org.protobuf.proto.MarshalOptions.ty
        @!! go!"modelMarshal")) (Val #b))
        (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
    {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
        O.ownCFresh l c ∗
        b' ↦* (xs ++ pbEncC I c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
        (⌜(xs ++ pbEncC I c).length ≤ uint.nat b.cap ∧ b'.ptr = b.ptr ∧ b'.cap = b.cap⌝ ∨
          ⌜uint.nat b.cap < (xs ++ pbEncC I c).length⌝ ∗ b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1)) }} := by
  obtain ⟨-, -, -, hfo, huf, -, wp_Size, wp_Append, wp_IsInit, -, -, -⟩ := hown
  obtain ⟨nu, ap, de, uc⟩ := o
  simp only at ho1 ho2
  subst ho1 ho2
  wp_start as ⟨Hown, Hb, Hcap⟩
  ihave ⟨Hown, %Hu⟩ := persistent_entails_left ((hfo l c).trans (huf l c)) $$ Hown
  have hel : (pbEncC I c).length = I.data.size c := (I.encd.enc_ok c hm Hu (by omega)).2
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
    wp_apply (wp_Append l c nb xs hm (by omega)) $$ [$Hat $Hown $Hnb $Hnbcap] as %b' ⟨Hown, Hb', Hcap', -⟩
    (try wp_auto)
    wp_apply (wp_IsInit l c) $$ [$Hown] as %r ⟨Hown, %Hr⟩
    rw [Hr hm]
    wp_auto
    iapply HΦ
    iframe Hown Hb' Hcap'
    iright
    iframe Hb Hcap
    ipureintro
    rw [List.length_append, hel]
    have := Hlen.1
    word
  · rw [decide_eq_false hg]
    wp_auto
    wp_apply (wp_Append l c b xs hm (by omega)) $$ [$Hat $Hown $Hb $Hcap] as %b' ⟨Hown, Hb', Hcap', Hk⟩
    ihave %Hlen' := ownSlice_len _ _ _ $$ Hb'
    ihave %Hk := sliceKeep_fit b b' ?_ $$ Hk
    · rw [List.length_append, hel] at Hlen'
      have := Hlen.1
      have := Hlen'.1
      word
    (try wp_auto)
    wp_apply (wp_IsInit l c) $$ [$Hown] as %r ⟨Hown, %Hr⟩
    rw [Hr hm]
    wp_auto
    iapply HΦ
    iframe Hown Hb' Hcap'
    ileft
    ipureintro
    refine ⟨?_, Hk⟩
    rw [List.length_append, hel]
    have := Hlen.1
    word

/-- **`o.modelMarshal(b, x)` with `UseCachedSize` and `AllowPartial` unset, of an owned message** (see the
file header): the encoding after `b`'s bytes, in `b`'s array when it fits; the message comes back fresh. -/
theorem MarshalOptions.modelMarshal.wp_proofOwnedM (I : PbTypeC GF) (O : PbOwned I) (hown : PbOwnedMarshalOk I O)
    (o : google_golang_org.protobuf.proto.MarshalOptions)
    (ho1 : o.UseCachedSize' = false) (ho2 : o.AllowPartial' = false)
    (l : Loc) (c : I.data.C) (b : GoSlice) (xs : List w8)
    (hm : I.data.marshals (I.data.modelOf c)) (hs : xs.length + I.data.size c < 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ O.ownC l c ∗
        b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (o @!! google_golang_org.protobuf.proto.MarshalOptions.ty
        @!! go!"modelMarshal")) (Val #b))
        (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
    {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
        O.ownCFresh l c ∗
        b' ↦* (xs ++ pbEncC I c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
        ⌜(xs ++ pbEncC I c).length ≤ uint.nat b.cap → b'.ptr = b.ptr ∧ b'.cap = b.cap⌝ }} := by
  obtain ⟨huf, wp_Size0, wp_Append, wp_IsInit, -⟩ := hown
  obtain ⟨nu, ap, de, uc⟩ := o
  simp only at ho1 ho2
  subst ho1 ho2
  wp_start as ⟨Hown, Hb, Hcap⟩
  ihave ⟨Hown, %Hu⟩ := persistent_entails_left (huf l c) $$ Hown
  have hel : (pbEncC I c).length = I.data.size c := (I.encd.enc_ok c hm Hu (by omega)).2
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_Size0 l c (by omega)) $$ [$Hat $Hown] as %n ⟨%hn, Hown⟩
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
    wp_apply (wp_Append l c nb xs hm (by omega)) $$ [$Hat $Hown $Hnb $Hnbcap] as %b' ⟨Hown, Hb', Hcap', -⟩
    (try wp_auto)
    wp_apply (wp_IsInit l c) $$ [$Hown] as %r ⟨Hown, %Hr⟩
    rw [Hr hm]
    wp_auto
    iapply HΦ
    iframe Hown Hb' Hcap'
    ipureintro
    intro hfit
    exfalso
    rw [List.length_append, hel] at hfit
    have := Hlen.1
    word
  · rw [decide_eq_false hg]
    wp_auto
    wp_apply (wp_Append l c b xs hm (by omega)) $$ [$Hat $Hown $Hb $Hcap] as %b' ⟨Hown, Hb', Hcap', Hk⟩
    ihave %Hlen' := ownSlice_len _ _ _ $$ Hb'
    ihave %Hk := sliceKeep_fit b b' ?_ $$ Hk
    · rw [List.length_append, hel] at Hlen'
      have := Hlen.1
      have := Hlen'.1
      word
    (try wp_auto)
    wp_apply (wp_IsInit l c) $$ [$Hown] as %r ⟨Hown, %Hr⟩
    rw [Hr hm]
    wp_auto
    iapply HΦ
    iframe Hown Hb' Hcap'
    ipureintro
    intro _
    exact Hk

/-- **`MarshalOptions.modelMarshal.wp_proofOwnedM` at a `PbOwnedOk` instance.** -/
theorem wp_modelMarshal_owned (I : PbTypeC GF) (O : PbOwned I) (hown : PbOwnedOk I O)
    (o : google_golang_org.protobuf.proto.MarshalOptions)
    (ho1 : o.UseCachedSize' = false) (ho2 : o.AllowPartial' = false)
    (l : Loc) (c : I.data.C) (b : GoSlice) (xs : List w8)
    (hm : I.data.marshals (I.data.modelOf c)) (hs : xs.length + I.data.size c < 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ O.ownC l c ∗
        b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (o @!! google_golang_org.protobuf.proto.MarshalOptions.ty
        @!! go!"modelMarshal")) (Val #b))
        (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
    {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
        O.ownCFresh l c ∗
        b' ↦* (xs ++ pbEncC I c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
        ⌜(xs ++ pbEncC I c).length ≤ uint.nat b.cap → b'.ptr = b.ptr ∧ b'.cap = b.cap⌝ }} :=
  MarshalOptions.modelMarshal.wp_proofOwnedM I O hown.marshalOk o ho1 ho2 l c b xs hm hs

/-- **`proto.Marshal` of an owned message over `PbOwnedMarshalOk`** (the file header). -/
theorem wp_marshalPbOwnedM : proto.MarshalPbOwnedM.spec (GF := GF) (hG := hG) := by
  intro I hI O hO l c hm hs
  obtain ⟨hty, -⟩ := hI
  have wp_IsNil := hO.isNil
  wp_start as Hown
  ihave %Hnn := google_golang_org.protobuf.proto_emptyBuf_of_pkgInit $$ Hpkg
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hnilc := ownSliceCap_nil (V := w8) (GF := GF)
  wp_auto
  wp_apply (modelOf.wp_proofPb I hty l)
  wp_apply (MarshalOptions.modelMarshal.wp_proofOwnedM I O hO _ rfl rfl l c slice.nil [] hm (by simpa using hs))
    $$ [$Hown $Hnil $Hnilc] as %out ⟨Hown, Hout, Hcap, -⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hout
  simp only [List.nil_append] at Hlen ⊢
  by_cases h0 : out.len = W64 0
  · have he : pbEncC I c = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [Hlen.1, h0]; rfl
    rw [he]
    simp only [h0, decide_true]
    wp_auto
    wp_func_call
    wp_call
    wp_auto
    wp_apply (wp_IsNil l c) $$ [$Hown] as %r ⟨Hown, %Hr⟩
    cases r
    · wp_auto
      have hp : arrayIndexRef w8 (sint.Z (W64 0))
          (globalAddr google_golang_org.protobuf.proto.emptyBuf) ≠ null :=
        fun h => Hnn (go.arrayIndexRef_null_inv _ _ _ h)
      iapply HΦ
      iframe Hown
      isplitl []
      · iapply ownSlice_empty (DFrac.own 1) _ (by rfl) (by simp only; word)
        iapply array_empty _ _ hp
      isplitl []
      · iapply ownSliceCap_empty _ rfl (by simp only; word)
      ipureintro
      intro _ h
      apply hp
      have := congrArg GoSlice.ptr h
      simpa [slice.nil] using this
    · wp_auto
      iapply HΦ
      iframe Hown
      isplitl []
      · iexact Hnil
      isplitl []
      · iexact Hnilc
      ipureintro
      intro hl
      exact absurd (Hr rfl) hl
  · simp only [h0, decide_false]
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    intro _ hn
    subst hn
    exact h0 rfl

end proof

end EtcdGrove
end Perennial
