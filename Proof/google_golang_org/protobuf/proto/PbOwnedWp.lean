/-
**The protobuf model's cached marshal of an owned message** (#37 S4.0, 2026-12-03): `o.modelMarshal(b, x)`
with `UseCachedSize` set and `AllowPartial` unset, at a type whose owned methods meet `PbOwnedOk`
(`PbOwned.lean`), of a fresh owned message (`ownCFresh`), taken and given back. As
`wp_modelMarshalCached_pb` (`PbCodecOkWp.lean`), with `roC ∗ pbCacheFresh` replaced by `ownCFresh`:
for the proofs of `proto.MarshalAppendCachedPbOwned` and `proto.MarshalCachedPbOwned`.

`wp_modelMarshal_owned` (2026-12-12, pbfrac): the default marshal (`UseCachedSize` unset) of an owned message
(`ownC`), as `wp_modelMarshal_pb` with `roC` replaced by `ownC`: its size pass `PbModelSize(false)` leaves
`ownCFresh`, on which the append pass and the required-field check run; the message comes back fresh. For
the proof of `proto.MarshalPbOwned`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbOwned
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
    wp_apply (proto.growcap_wp b.cap (b.len + n) (by omega) hg) as %nc %Hnc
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
        ⌜(xs ++ pbEncC I c).length ≤ uint.nat b.cap → b'.ptr = b.ptr ∧ b'.cap = b.cap⌝ }} := by
  obtain ⟨-, -, -, -, huf, wp_Size0, -, wp_Append, wp_IsInit, -, -, -⟩ := hown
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
    wp_apply (proto.growcap_wp b.cap (b.len + n) (by omega) hg) as %nc %Hnc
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

end proof

end EtcdGrove
end Perennial
