/-
Proof of `Spec/google_golang_org/grpc/encoding/proto/codecV2__Marshal.lean` (#81 K-a1, 2026-12-04): four
paths, by how the message is held (owned: `proto.SizePbOwned` and the `*PbOwned` cached marshals; frozen:
`proto.SizePbFresh` and the `*Pb` ones over its freshness witness) and by the pooling threshold (at most
1 KiB: `Marshal` into a fresh slice, a `SliceBuffer`; above: `MarshalAppend` into the default pool's
buffer `(*buf)[:0]`, which has room for the encoding, so the result is `*buf` itself, then `NewBuffer`).
-/
module

public import Spec.google_golang_org.grpc.encoding.proto.codecV2__Marshal
public import Spec.google_golang_org.grpc.encoding.proto.messageV2Of
public import Spec.google_golang_org.protobuf.proto.SizePbOwned
public import Spec.google_golang_org.protobuf.proto.SizePbFresh
public import Spec.google_golang_org.protobuf.proto.MarshalCachedPbOwned
public import Spec.google_golang_org.protobuf.proto.MarshalAppendCachedPbOwned
public import Spec.google_golang_org.protobuf.proto.MarshalCachedPb
public import Spec.google_golang_org.protobuf.proto.MarshalAppendCachedPb
public import Spec.google_golang_org.grpc.mem.IsBelowBufferPoolingThreshold
public import Spec.google_golang_org.grpc.mem.DefaultBufferPool
public import Spec.google_golang_org.grpc.mem.NewBuffer

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.encoding.proto.Assumptions]

theorem grpc.encoding.proto.codecV2__Marshal.wp_proof
    (wp_messageV2Of : grpc.encoding.proto.messageV2Of.spec (GF := GF) (hG := hG))
    (wp_SizePbOwned : proto.SizePbOwned.spec (GF := GF) (hG := hG))
    (wp_SizePbFresh : proto.SizePbFresh.spec (GF := GF) (hG := hG))
    (wp_IsBelowBufferPoolingThreshold : grpc.mem.IsBelowBufferPoolingThreshold.spec (GF := GF) (hG := hG))
    (wp_MarshalCachedPbOwned : proto.MarshalCachedPbOwned.spec (GF := GF) (hG := hG))
    (wp_MarshalCachedPb : proto.MarshalCachedPb.spec (GF := GF) (hG := hG))
    (wp_DefaultBufferPool : grpc.mem.DefaultBufferPool.spec (GF := GF) (hG := hG))
    (wp_MarshalAppendCachedPbOwned : proto.MarshalAppendCachedPbOwned.spec (GF := GF) (hG := hG))
    (wp_MarshalAppendCachedPb : proto.MarshalAppendCachedPb.spec (GF := GF) (hG := hG))
    (wp_NewBuffer : grpc.mem.NewBuffer.spec (GF := GF) (hG := hG)) :
    grpc.encoding.proto.codecV2__Marshal.spec (GF := GF) (hG := hG) := by
  intro I hok O hO cv h l c hm hs
  wp_start as Hheld
  ihave #Hdeps := isPkgInit_unfold_deps pkg_id.google_golang_org.grpc.encoding.proto $$ Hpkg
  isimp only [isPkgInitDeps] at Hdeps
  icases Hdeps with ⟨-, -, #Hmem, #Hproto, -, -⟩
  icases (pbHeld_ufValid_keep I O hO h l c) $$ Hheld with ⟨Hheld, %Huf⟩
  have hlen := pbEncC_length_of_ufValid I c hm Huf (by omega)
  wp_auto
  wp_apply wp_messageV2Of I hok l $$ Hpkg
  cases h
  · -- owned
    simp only [pbHeld]
    have wpS := wp_SizePbOwned I hok O hO l c (by omega)
    wp_apply wpS $$ [$Hproto $Hheld] as %n ⟨%Hn, Hfr⟩
    try wp_auto
    wp_apply wp_IsBelowBufferPoolingThreshold n $$ Hmem
    by_cases hb : sint.Z n ≤ 1024
    · simp only [hb, decide_true]
      wp_auto
      wp_apply wp_MarshalCachedPbOwned I hok O hO marshalOptions_ptr (DFrac.own 1) l c hm (by omega)
        $$ [$Hproto marshalOptions $Hfr] as %d ⟨Hmo, Hfr, Hd, Hdc, %Hdn⟩
      · unfold cachedSizeOpts
        iexact marshalOptions
      try wp_auto
      wp_bind (App (Val (GoInstruction (CompositeLiteral
        (go.GoType.SliceType google_golang_org.grpc.mem.Buffer.ty)))) (Val (LiteralValueV _)))
      iapply wp_slice_literal (V := GoInterface) (t := google_golang_org.grpc.mem.Buffer.ty)
        [interface.mkOk google_golang_org.grpc.mem.SliceBuffer.ty #d]
      wp_auto
      isplitl []
      · ipureintro; rfl
      iintro %lsl ⟨Hlsl, -⟩
      ihave Hnil0 := ownSlice_nil (V := GoInterface) (GF := GF) (DFrac.own 1)
      ihave Hcap0 := ownSliceCap_nil (V := GoInterface) (GF := GF)
      wp_apply (wp_slice_append (V := GoInterface) (t := google_golang_org.grpc.mem.Buffer.ty)
        slice.nil [] _ _ (DFrac.own 1)) $$ [Hnil0 Hcap0 Hlsl] as %s ⟨Hs, -, -⟩
      · iframe; iframe #
      try wp_auto
      iapply HΦ
      ihave Hown := (hO.2.2.2.1 l c) $$ Hfr
      iframe Hown
      isplitl [Hs Hd]
      · iapply (grpc.mem.memSlice_intro s (DFrac.own 1)
          [interface.mk google_golang_org.grpc.mem.SliceBuffer.ty #d] grpc.mem.memRefMax [pbEncC I c] rfl)
        isplitl [Hs]
        · simp only [List.nil_append, List.map_cons, List.map_nil]
          iexact Hs
        iapply BigSepL.bigSepL_singleton.2
        rw [show ([pbEncC I c] : List (List w8)).getD 0 [] = pbEncC I c from rfl]
        iapply grpc.mem.memBuf_sliceBuffer
        iexact Hd
      · ipureintro; exact hlen
    · simp only [hb, decide_false]
      try wp_auto
      wp_apply wp_DefaultBufferPool $$ Hmem as %p #Hp
      try wp_auto
      ihave #Hp2 := Hp
      iunfold grpc.mem.isBufferPool at Hp2
      iunfold grpc.internal.mem.isPoolUpTo at Hp2
      icases Hp2 with ⟨#HG, -⟩
      ihave #HGn := HG $$ %n []
      · ipureintro
        unfold grpc.internal.mem.fallbackMax; constructor <;> omega
      wp_apply HGn as %d Hd
      iunfold grpc.internal.mem.ownBuf at Hd
      icases Hd with ⟨%sl, %bs, Hdp, Hsl, Hcap, %Hbs⟩
      ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
      ihave %Hslw := ownSliceCap_wf _ _ $$ Hcap
      try wp_auto
      have h00 : sint.Z (W64 0) = 0 := rfl
      have hcond : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z sl.cap := by
        rw [h00]; omega
      simp only [hcond]
      icases (ownSlice_slice_with_cap (W64 0) (W64 0) sl bs ⟨by rw [h00]; omega, by rw [h00]; omega,
        by rw [h00]; omega⟩) $$ [Hsl Hcap] with ⟨-, H0, Hcap0⟩
      · iframe
      wp_auto
      wp_apply wp_MarshalAppendCachedPbOwned I hok O hO marshalOptions_ptr (DFrac.own 1) l c
        (slice.slice sl w8 (W64 0) (W64 0)) [] hm (by simp only [List.length_nil]; omega)
        $$ [$Hproto marshalOptions $Hfr H0 $Hcap0] as %b' ⟨Hmo, Hfr, Hb', Hcapb', Hfit⟩
      · isplitl [marshalOptions]
        · unfold cachedSizeOpts
          iexact marshalOptions
        rw [show ([] : List w8) = subslice (sint.nat (W64 0)) (sint.nat (W64 0)) bs from rfl]
        iexact H0
      have hencl : ([] ++ pbEncC I c).length = sint.nat sl.len := by
        rw [List.nil_append, hlen, ← Hsll.1, Hbs]
        show I.data.size c = n.toInt.toNat
        have hn' : n.toInt = (I.data.size c : Int) := Hn
        omega
      ihave %Hbl := ownSlice_len _ _ _ $$ Hb'
      icases Hfit with (%Hfit | ⟨%Hbig, -, -⟩)
      · obtain ⟨-, Hptr, Hcp⟩ := Hfit
        have hbeq : b' = sl := by
          have hp : b'.ptr = sl.ptr := by
            rw [Hptr]; simp only [sliceIndexRef]; rw [h00, go.arrayIndexRef_0]
          have hc : b'.cap = sl.cap := by rw [Hcp]; word
          have hl : b'.len = sl.len := by
            apply BitVec.eq_of_toInt_eq
            have h1 := Hbl.1
            rw [hencl] at h1
            have h2 := Hbl.2
            have h3 := Hsll.2
            simp only [sint.nat, sint.Z] at h1 h2 h3
            omega
          rcases b' with ⟨p1, l1, c1⟩
          rcases sl with ⟨p2, l2, c2⟩
          simp only at hp hc hl
          subst hp hc hl
          rfl
        subst hbeq
        simp only [List.nil_append]
        try wp_auto
        wp_apply wp_NewBuffer d b' (pbEncC I c) p $$ [Hdp Hb' Hcapb'] as %r Hr
        · iframe; iframe #
        try wp_auto
        wp_bind (App (Val (GoInstruction (CompositeLiteral
          (go.GoType.SliceType google_golang_org.grpc.mem.Buffer.ty)))) (Val (LiteralValueV _)))
        iapply wp_slice_literal (V := GoInterface) (t := google_golang_org.grpc.mem.Buffer.ty)
          [GoInterface.ok r]
        wp_auto
        isplitl []
        · ipureintro; rfl
        iintro %lsl ⟨Hlsl, -⟩
        ihave Hnil0 := ownSlice_nil (V := GoInterface) (GF := GF) (DFrac.own 1)
        ihave Hcap0 := ownSliceCap_nil (V := GoInterface) (GF := GF)
        wp_apply (wp_slice_append (V := GoInterface) (t := google_golang_org.grpc.mem.Buffer.ty)
          slice.nil [] _ _ (DFrac.own 1)) $$ [Hnil0 Hcap0 Hlsl] as %s ⟨Hs, -, -⟩
        · iframe; iframe #
        try wp_auto
        iapply HΦ
        ihave Hown := (hO.2.2.2.1 l c) $$ Hfr
        iframe Hown
        isplitl [Hs Hr]
        · iapply (grpc.mem.memSlice_intro s (DFrac.own 1) [r] grpc.mem.memRefMax [pbEncC I c] rfl)
          isplitl [Hs]
          · simp only [List.nil_append, List.map_cons, List.map_nil]
            iexact Hs
          iapply BigSepL.bigSepL_singleton.2
          rw [show ([pbEncC I c] : List (List w8)).getD 0 [] = pbEncC I c from rfl]
          iexact Hr
        · ipureintro; exact hlen
      · exfalso
        rw [hencl] at Hbig
        have h3 := Hslw
        simp only [sint.nat, sint.Z] at Hbig h3
        word
  · -- frozen
    simp only [pbHeld]
    ihave #Hro := Hheld
    have wpS := wp_SizePbFresh I hok l c (by omega)
    wp_apply wpS $$ [$Hproto $Hro] as %n ⟨%Hn, #Hfr⟩
    try wp_auto
    wp_apply wp_IsBelowBufferPoolingThreshold n $$ Hmem
    by_cases hb : sint.Z n ≤ 1024
    · simp only [hb, decide_true]
      wp_auto
      wp_apply wp_MarshalCachedPb I hok marshalOptions_ptr (DFrac.own 1) l c hm (by omega)
        $$ [$Hproto marshalOptions $Hro $Hfr] as %d ⟨Hmo, Hd, Hdc, %Hdn⟩
      · unfold cachedSizeOpts
        iexact marshalOptions
      try wp_auto
      wp_bind (App (Val (GoInstruction (CompositeLiteral
        (go.GoType.SliceType google_golang_org.grpc.mem.Buffer.ty)))) (Val (LiteralValueV _)))
      iapply wp_slice_literal (V := GoInterface) (t := google_golang_org.grpc.mem.Buffer.ty)
        [interface.mkOk google_golang_org.grpc.mem.SliceBuffer.ty #d]
      wp_auto
      isplitl []
      · ipureintro; rfl
      iintro %lsl ⟨Hlsl, -⟩
      ihave Hnil0 := ownSlice_nil (V := GoInterface) (GF := GF) (DFrac.own 1)
      ihave Hcap0 := ownSliceCap_nil (V := GoInterface) (GF := GF)
      wp_apply (wp_slice_append (V := GoInterface) (t := google_golang_org.grpc.mem.Buffer.ty)
        slice.nil [] _ _ (DFrac.own 1)) $$ [Hnil0 Hcap0 Hlsl] as %s ⟨Hs, -, -⟩
      · iframe; iframe #
      try wp_auto
      iapply HΦ
      iframe Hro
      isplitl [Hs Hd]
      · iapply (grpc.mem.memSlice_intro s (DFrac.own 1)
          [interface.mk google_golang_org.grpc.mem.SliceBuffer.ty #d] grpc.mem.memRefMax [pbEncC I c] rfl)
        isplitl [Hs]
        · simp only [List.nil_append, List.map_cons, List.map_nil]
          iexact Hs
        iapply BigSepL.bigSepL_singleton.2
        rw [show ([pbEncC I c] : List (List w8)).getD 0 [] = pbEncC I c from rfl]
        iapply grpc.mem.memBuf_sliceBuffer
        iexact Hd
      · ipureintro; exact hlen
    · simp only [hb, decide_false]
      try wp_auto
      wp_apply wp_DefaultBufferPool $$ Hmem as %p #Hp
      try wp_auto
      ihave #Hp2 := Hp
      iunfold grpc.mem.isBufferPool at Hp2
      iunfold grpc.internal.mem.isPoolUpTo at Hp2
      icases Hp2 with ⟨#HG, -⟩
      ihave #HGn := HG $$ %n []
      · ipureintro
        unfold grpc.internal.mem.fallbackMax; constructor <;> omega
      wp_apply HGn as %d Hd
      iunfold grpc.internal.mem.ownBuf at Hd
      icases Hd with ⟨%sl, %bs, Hdp, Hsl, Hcap, %Hbs⟩
      ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
      ihave %Hslw := ownSliceCap_wf _ _ $$ Hcap
      try wp_auto
      have h00 : sint.Z (W64 0) = 0 := rfl
      have hcond : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z sl.cap := by
        rw [h00]; omega
      simp only [hcond]
      icases (ownSlice_slice_with_cap (W64 0) (W64 0) sl bs ⟨by rw [h00]; omega, by rw [h00]; omega,
        by rw [h00]; omega⟩) $$ [Hsl Hcap] with ⟨-, H0, Hcap0⟩
      · iframe
      wp_auto
      wp_apply wp_MarshalAppendCachedPb I hok marshalOptions_ptr (DFrac.own 1) l c
        (slice.slice sl w8 (W64 0) (W64 0)) [] hm (by simp only [List.length_nil]; omega)
        $$ [$Hproto marshalOptions $Hro $Hfr H0 $Hcap0] as %b' ⟨Hmo, Hb', Hcapb', Hfit⟩
      · isplitl [marshalOptions]
        · unfold cachedSizeOpts
          iexact marshalOptions
        rw [show ([] : List w8) = subslice (sint.nat (W64 0)) (sint.nat (W64 0)) bs from rfl]
        iexact H0
      have hencl : ([] ++ pbEncC I c).length = sint.nat sl.len := by
        rw [List.nil_append, hlen, ← Hsll.1, Hbs]
        show I.data.size c = n.toInt.toNat
        have hn' : n.toInt = (I.data.size c : Int) := Hn
        omega
      ihave %Hbl := ownSlice_len _ _ _ $$ Hb'
      icases Hfit with (%Hfit | ⟨%Hbig, -, -⟩)
      · obtain ⟨-, Hptr, Hcp⟩ := Hfit
        have hbeq : b' = sl := by
          have hp : b'.ptr = sl.ptr := by
            rw [Hptr]; simp only [sliceIndexRef]; rw [h00, go.arrayIndexRef_0]
          have hc : b'.cap = sl.cap := by rw [Hcp]; word
          have hl : b'.len = sl.len := by
            apply BitVec.eq_of_toInt_eq
            have h1 := Hbl.1
            rw [hencl] at h1
            have h2 := Hbl.2
            have h3 := Hsll.2
            simp only [sint.nat, sint.Z] at h1 h2 h3
            omega
          rcases b' with ⟨p1, l1, c1⟩
          rcases sl with ⟨p2, l2, c2⟩
          simp only at hp hc hl
          subst hp hc hl
          rfl
        subst hbeq
        simp only [List.nil_append]
        try wp_auto
        wp_apply wp_NewBuffer d b' (pbEncC I c) p $$ [Hdp Hb' Hcapb'] as %r Hr
        · iframe; iframe #
        try wp_auto
        wp_bind (App (Val (GoInstruction (CompositeLiteral
          (go.GoType.SliceType google_golang_org.grpc.mem.Buffer.ty)))) (Val (LiteralValueV _)))
        iapply wp_slice_literal (V := GoInterface) (t := google_golang_org.grpc.mem.Buffer.ty)
          [GoInterface.ok r]
        wp_auto
        isplitl []
        · ipureintro; rfl
        iintro %lsl ⟨Hlsl, -⟩
        ihave Hnil0 := ownSlice_nil (V := GoInterface) (GF := GF) (DFrac.own 1)
        ihave Hcap0 := ownSliceCap_nil (V := GoInterface) (GF := GF)
        wp_apply (wp_slice_append (V := GoInterface) (t := google_golang_org.grpc.mem.Buffer.ty)
          slice.nil [] _ _ (DFrac.own 1)) $$ [Hnil0 Hcap0 Hlsl] as %s ⟨Hs, -, -⟩
        · iframe; iframe #
        try wp_auto
        iapply HΦ
        iframe Hro
        isplitl [Hs Hr]
        · iapply (grpc.mem.memSlice_intro s (DFrac.own 1) [r] grpc.mem.memRefMax [pbEncC I c] rfl)
          isplitl [Hs]
          · simp only [List.nil_append, List.map_cons, List.map_nil]
            iexact Hs
          iapply BigSepL.bigSepL_singleton.2
          rw [show ([pbEncC I c] : List (List w8)).getD 0 [] = pbEncC I c from rfl]
          iexact Hr
        · ipureintro; exact hlen
      · exfalso
        rw [hencl] at Hbig
        have h3 := Hslw
        simp only [sint.nat, sint.Z] at Hbig h3
        word

end proof

end EtcdGrove
end Perennial
