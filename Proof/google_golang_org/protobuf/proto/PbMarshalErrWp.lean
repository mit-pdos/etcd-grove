/-
**The protobuf model's marshal of a refused content returns the invalid-UTF-8 error** (#91, landing B, 2026-12-23):
`modelMarshal` (`models/protobuf-go/proto/model.go`), uncached, at a type meeting `PbMarshalErrOk`. The size pass gives
the contract's witness, the append at it returns the error, and `modelMarshal` returns that as is (its `PbModelIsInit`
check is not reached). As `wp_modelMarshalFail_pb` (`PbMarshalFailWp.lean`), which says only that the error is not `nil`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalErrOk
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

/-- See the file header. -/
theorem wp_modelMarshalErr_pb (I : PbTypeC GF) (refused : I.data.C → Prop) (he : PbMarshalErrOk I refused)
    (o : google_golang_org.protobuf.proto.MarshalOptions)
    (ho1 : o.UseCachedSize' = false) (ho2 : o.AllowPartial' = false)
    (l : Loc) (c : I.data.C) (b : GoSlice) (xs : List w8)
    (hr : refused c) (hs : xs.length + I.data.size c < 2 ^ 48) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ I.data.roC l c ∗
        b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (o @!! google_golang_org.protobuf.proto.MarshalOptions.ty
        @!! go!"modelMarshal")) (Val #b))
        (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
    {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err); pbUtf8Err err }} := by
  obtain ⟨-, fresh, hpers, wp_Size, wp_Append⟩ := he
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
  ihave Hfr' : (if true = true then fresh l c else True) $$ []
  · simp only [↓reduceIte]; iexact Hfr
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
    wp_apply (wp_Append l c nb xs true hr (by omega)) $$ [$Hat $Hro $Hfr' $Hnb $Hnbcap] as %b' %err ⟨-, -, #Herr⟩
    iunfold pbUtf8Err at Herr
    icases Herr with ⟨%e, %he, #He⟩
    subst he
    wp_auto
    iapply HΦ
    iunfold pbUtf8Err
    iexists e
    iframe He
    itrivial
  · rw [decide_eq_false hg]
    wp_auto
    wp_apply (wp_Append l c b xs true hr (by omega)) $$ [$Hat $Hro $Hfr' $Hb $Hcap] as %b' %err ⟨-, -, #Herr⟩
    iunfold pbUtf8Err at Herr
    icases Herr with ⟨%e, %he, #He⟩
    subst he
    wp_auto
    iapply HΦ
    iunfold pbUtf8Err
    iexists e
    iframe He
    itrivial

end proof

end EtcdGrove
end Perennial
