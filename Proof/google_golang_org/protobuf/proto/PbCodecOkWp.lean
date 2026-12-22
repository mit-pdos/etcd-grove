/-
**The protobuf model's dispatch at a type whose methods meet `PbCodecOk`** (#37 S3c-generic,
2026-12-03): the two steps the entry points share, proved once over `PbCodecOk I`
(`PbCodecOk.lean`), for the proofs of `proto.MarshalPb`, `MarshalAppendPb`, `SizePb`, `UnmarshalPb`
and `ClonePb`:

- `modelOf(m)` of a `*T` (`model.go`): the type assertion to `pbModelMessage` succeeds (`*T` has the
  generated methods), the same interface comes back;
- `o.modelMarshal(b, x)` with `UseCachedSize` and `AllowPartial` unset (`model.go`, protobuf-go's
  `MarshalOptions.marshal`): the size pass (`PbModelSize(false)`, `c`'s size and the cache witness),
  `b` grown as protobuf-go grows it when the encoding does not fit (`growcap`, `make`, `copy`; `growcap`'s
proof is here, `proto.growcap.wp_proofCore`, so that the entry points' proofs take no hypothesis), the
  append (`PbModelAppend(b, true)`), the required-field check (`PbModelIsInit`, true for a message
  that marshals): `b`'s bytes and the encoding, in `b`'s array when they fit its capacity
  (`sliceKeep_fit`).

The per-type template is `walpb.Record`'s (`modelOfRecord.lean`, `modelMarshalCachedRecord.lean`).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCacheFresh
public import Proof.google_golang_org.protobuf.PkgInit
public import Spec.google_golang_org.protobuf.proto.growcap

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

/-- **`modelOf(m)` of a `*T` whose type has the generated methods** (see the file header). -/
theorem modelOf.wp_proofPb (I : PbTypeC GF)
    (h : go.typeSetContains (go.GoType.PointerType I.data.ty)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true) (l : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto }}
      (App (Val (@! google_golang_org.protobuf.proto.modelOf))
        (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
    {{ RET #(interface.mkOk (go.GoType.PointerType I.data.ty) #l); True }} := by
  wp_start as #Hinit
  wp_auto
  simp only [h, ↓reduceIte]
  wp_auto
  iapply HΦ
  itrivial

/-- **`growcap`'s spec** (see the file header; the proof `proto.growcap.wp_proof` of
`Proof/google_golang_org/protobuf/proto/growcap.lean` is this theorem, which `MarshalOptions.modelMarshal.wp_proofPb` uses
too: so that `proto.MarshalPb`'s and `proto.MarshalAppendPb`'s proofs, which the linking modules and
`RaftModel`'s laws apply as they are, take no hypothesis). -/
theorem proto.growcap.wp_proofCore : proto.growcap.spec (GF := GF) (hG := hG) := by
  intro oc wc h0 h1
  wp_start as #Hinit
  wp_auto
  by_cases hA : sint.Z (oc * W64 2) < sint.Z wc
  · rw [decide_eq_true hA]
    wp_auto
    iapply HΦ
    ipureintro; exact Int.le_refl _
  rw [decide_eq_false hA]
  wp_auto
  by_cases hB : sint.Z oc < sint.Z (W64 1024)
  · rw [decide_eq_true hB]
    wp_auto
    iapply HΦ
    ipureintro; omega
  rw [decide_eq_false hB]
  wp_auto
  ihave HI : (∃ n : w64, "newcap" ∷ newcap_ptr ↦ n : IProp GF) $$ [newcap]
  · iexists _; iframe
  wp_for HI
  have hz : sint.Z (W64 0) = 0 := rfl
  by_cases hp : sint.Z (W64 0) < sint.Z n
  · rw [decide_eq_true hp]
    (try wp_auto)
    by_cases hq : sint.Z n < sint.Z wc
    · rw [decide_eq_true hq]
      (try wp_auto)
      try simp only [decide_true, ↓reduceIte]
      (try wp_auto)
      wp_for_post
      iframe
      iexists _
      iframe
    · rw [decide_eq_false hq]
      (try wp_auto)
      try simp only [intoVal_eq_iff, Bool.false_eq_true, decide_true, decide_false, ↓reduceIte]
      (try wp_auto)
      rw [decide_eq_false (show ¬ sint.Z n ≤ sint.Z (W64 0) by omega)]
      (try wp_auto)
      iapply HΦ
      ipureintro; omega
  · rw [decide_eq_false hp]
    (try wp_auto)
    try simp only [intoVal_eq_iff, Bool.false_eq_true, decide_true, decide_false, ↓reduceIte]
    (try wp_auto)
    rw [decide_eq_true (show sint.Z n ≤ sint.Z (W64 0) by omega)]
    (try wp_auto)
    iapply HΦ
    ipureintro; exact Int.le_refl _

/-- **`o.modelMarshal(b, x)` with `UseCachedSize` and `AllowPartial` unset, at a `PbCodecOk` type**
(see the file header). -/
theorem MarshalOptions.modelMarshal.wp_proofPb (I : PbTypeC GF) (hok : PbCodecOk I) (o : google_golang_org.protobuf.proto.MarshalOptions)
    (ho1 : o.UseCachedSize' = false) (ho2 : o.AllowPartial' = false)
    (l : Loc) (c : I.data.C) (b : GoSlice) (xs : List w8)
    (hm : I.data.marshals (I.data.modelOf c)) (hs : xs.length + I.data.size c < 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ I.data.roC l c ∗
        b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (o @!! google_golang_org.protobuf.proto.MarshalOptions.ty
        @!! go!"modelMarshal")) (Val #b))
        (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
    {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
        b' ↦* (xs ++ pbEncC I c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
        ⌜(xs ++ pbEncC I c).length ≤ uint.nat b.cap → b'.ptr = b.ptr ∧ b'.cap = b.cap⌝ }} := by
  obtain ⟨-, -, fresh, ⟨-, -, wp_Append⟩, wp_Size, wp_IsInit, -, -, -⟩ := hok
  obtain ⟨nu, ap, de, uc⟩ := o
  simp only at ho1 ho2
  subst ho1 ho2
  wp_start as ⟨#Hro, Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave %Henc := pbEncC_ok I l c $$ Hro
  obtain ⟨-, hel⟩ := Henc hm (by omega)
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_Size l c) $$ [$Hat $Hro] as %n ⟨%Hn, Hfr⟩
  have hn : sint.Z n = I.data.size c := Hn (by omega)
  ihave Hfr := Hfr $$ %(by omega)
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
    wp_apply (wp_Append l c nb xs hm (by omega)) $$ [$Hat $Hro $Hfr $Hnb $Hnbcap] as %b' ⟨Hb', Hcap', -⟩
    (try wp_auto)
    wp_apply (wp_IsInit l c) $$ [$Hro] as %r %Hr
    rw [Hr hm]
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    intro hfit
    exfalso
    rw [List.length_append, hel] at hfit
    have := Hlen.1
    word
  · rw [decide_eq_false hg]
    wp_auto
    wp_apply (wp_Append l c b xs hm (by omega)) $$ [$Hat $Hro $Hfr $Hb $Hcap] as %b' ⟨Hb', Hcap', Hk⟩
    ihave %Hlen' := ownSlice_len _ _ _ $$ Hb'
    ihave %Hk := sliceKeep_fit b b' ?_ $$ Hk
    · rw [List.length_append, hel] at Hlen'
      have := Hlen.1
      have := Hlen'.1
      word
    (try wp_auto)
    wp_apply (wp_IsInit l c) $$ [$Hro] as %r %Hr
    rw [Hr hm]
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    intro _
    exact Hk

/-- **`o.modelMarshal(b, x)` with `UseCachedSize` set and `AllowPartial` unset, at a `PbCodecOk` type,
of a fresh message** (`pbCacheFresh`): as `MarshalOptions.modelMarshal.wp_proofPb`, the size pass a cached
`PbModelSize(true)`, which the witness makes the size; `b`'s array comes back untouched when the result
does not fit it (`make` and `copy` only read it). -/
theorem wp_modelMarshalCached_pb (I : PbTypeC GF) (hok : PbCodecOk I) (o : google_golang_org.protobuf.proto.MarshalOptions)
    (ho1 : o.UseCachedSize' = true) (ho2 : o.AllowPartial' = false)
    (l : Loc) (c : I.data.C) (b : GoSlice) (xs : List w8)
    (hm : I.data.marshals (I.data.modelOf c)) (hs : xs.length + I.data.size c < 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ I.data.roC l c ∗
        pbCacheFresh I l c ∗ b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (o @!! google_golang_org.protobuf.proto.MarshalOptions.ty
        @!! go!"modelMarshal")) (Val #b))
        (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
    {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
        b' ↦* (xs ++ pbEncC I c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
        (⌜(xs ++ pbEncC I c).length ≤ uint.nat b.cap ∧ b'.ptr = b.ptr ∧ b'.cap = b.cap⌝ ∨
          ⌜uint.nat b.cap < (xs ++ pbEncC I c).length⌝ ∗ b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1)) }} := by
  obtain ⟨-, -, -, -, -, wp_IsInit, -, -, -⟩ := hok
  obtain ⟨nu, ap, de, uc⟩ := o
  simp only at ho1 ho2
  subst ho1 ho2
  wp_start as ⟨#Hro, #Hpf, Hb, Hcap⟩
  iunfold pbCacheFresh at Hpf
  icases Hpf with ⟨%fresh, %hf, Hfr⟩
  obtain ⟨hpers, wp_Size, wp_Append⟩ := hf
  haveI := hpers l c
  icases Hfr with #Hfr
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave %Henc := pbEncC_ok I l c $$ Hro
  obtain ⟨-, hel⟩ := Henc hm (by omega)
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
    wp_apply (wp_Append l c nb xs hm (by omega)) $$ [$Hat $Hro $Hfr $Hnb $Hnbcap] as %b' ⟨Hb', Hcap', -⟩
    (try wp_auto)
    wp_apply (wp_IsInit l c) $$ [$Hro] as %r %Hr
    rw [Hr hm]
    wp_auto
    iapply HΦ
    iframe Hb' Hcap'
    iright
    iframe Hb Hcap
    ipureintro
    rw [List.length_append, hel]
    have := Hlen.1
    word
  · rw [decide_eq_false hg]
    wp_auto
    wp_apply (wp_Append l c b xs hm (by omega)) $$ [$Hat $Hro $Hfr $Hb $Hcap] as %b' ⟨Hb', Hcap', Hk⟩
    ihave %Hlen' := ownSlice_len _ _ _ $$ Hb'
    ihave %Hk := sliceKeep_fit b b' ?_ $$ Hk
    · rw [List.length_append, hel] at Hlen'
      have := Hlen.1
      have := Hlen'.1
      word
    (try wp_auto)
    wp_apply (wp_IsInit l c) $$ [$Hro] as %r %Hr
    rw [Hr hm]
    wp_auto
    iapply HΦ
    iframe Hb' Hcap'
    ileft
    ipureintro
    refine ⟨?_, Hk⟩
    rw [List.length_append, hel]
    have := Hlen.1
    word

end proof

end EtcdGrove
end Perennial
