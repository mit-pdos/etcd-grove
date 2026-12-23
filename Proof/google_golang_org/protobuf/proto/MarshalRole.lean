/-
The proof of `Spec/google_golang_org/protobuf/proto/MarshalRole.lean`, over the protobuf model's code and
`authpb.Role`'s generated codec (#91 landing B2, 2026-12-23; until then the trust boundary, an axiom, false without
its size premise): `Marshal` dispatches through `modelOf` (`proto.modelOfTyped`) to `modelMarshal`, which sizes the
message (`PbModelSize`, uncached: the permissions' size caches fresh after it), preallocates (`growcap`, `make`,
`copy`) when the size is positive, appends its encoding (`PbModelAppend`, cached) and checks it initialized
(`PbModelIsInit`); an empty encoding is `emptyBuf[:]`. The message is the `ownRole` it was (`auth.ownRole_ownP`).
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalRole
public import Spec.google_golang_org.protobuf.proto.modelOfTyped
public import Spec.google_golang_org.protobuf.proto.growcap
public import Spec.go_etcd_io.etcd.api.v3.authpb.Role__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.authpb.Role__PbModelAppend
public import Spec.go_etcd_io.etcd.api.v3.authpb.Role__PbModelIsInit
public import Spec.go_etcd_io.etcd.api.v3.authpb.Role__PbModelIsNil
public import Proof.go_etcd_io.etcd.server.v3.auth.RoleCodec
public import Proof.google_golang_org.protobuf.proto.PbOwnedWp

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [package_sem : go_etcd_io.etcd.api.v3.authpb.Assumptions]

set_option goose.wp.extras true

theorem proto.MarshalRole.wp_proof
    (wp_modelOf : proto.modelOfTyped.spec (GF := GF) (hG := hG))
    (wp_growcap : proto.growcap.spec (GF := GF) (hG := hG))
    (wp_Size : Role.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : Role.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : Role.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : Role.PbModelIsNil.spec (GF := GF) (hG := hG)) :
    proto.MarshalRole.spec (GF := GF) (hG := hG) := by
  have hT : go.typeSetContains (go.GoType.PointerType authpb.Role.ty)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true := by go_type_set
  intro p x hsz
  rw [auth.roleEncode_length] at hsz
  have hel : (auth.roleEncode x).length = authRoleSize (auth.roleC x) := auth.roleEncode_length x
  have hee : authRoleEnc (auth.roleC x) = auth.roleEncode x := rfl
  wp_start as Hm
  ihave %Hnn := google_golang_org.protobuf.proto_emptyBuf_of_pkgInit $$ Hpkg
  ihave ⟨%sc, %nm, %kp, %ps, Hm, Hback⟩ := auth.ownRole_ownP p x $$ Hm
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_modelOf _ _ hT)
  wp_method_call; wp_call
  wp_auto
  wp_apply (wp_Size p (auth.roleC x) sc nm kp slice.nil ps false) $$ [$Hat $Hm]
    as %n ⟨%sc', Hm, %Hn, Hfr⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  ihave #Hfr := Hfr $$ []
  · ipureintro; omega
  have hn := (Hn (by omega)).1
  iunfold authRoleOwnP at Hm
  icases Hm with ⟨%st, Hl, #HN, #HS, #HUs, #Hks⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hpn⟩
  iStructNamed Hl
  ihave Hb : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave Hcap : ownSliceCap w8 slice.nil (DFrac.own 1) $$ []
  · iapply ownSliceCap_nil
  have h00 : (0 : w64) + n = n := by simp
  by_cases hg : sint.Z (0 : w64) < sint.Z ((0 : w64) + n)
  all_goals first
    | (rw [decide_eq_true hg]
       wp_auto
       wp_apply (wp_growcap 0 (0 + n) (by decide) hg) as %nc %Hnc
       wp_apply (wp_slice_make3 (V := w8) (0 : w64) nc ⟨by decide, by omega⟩) as %nb ⟨Hnb, Hnbcap, %Hnbc⟩
       wp_apply wp_slice_copy nb _ slice.nil ([] : List w8) (DFrac.own 1) $$ [$Hnb $Hb] as %k ⟨-, Hnb, -⟩
       try wp_auto
       simp only [List.replicate_zero, List.length_nil, List.take_zero, List.drop_zero, List.nil_append]
       wp_apply (wp_Append p (DFrac.own 1) DFrac.discard DFrac.discard DFrac.discard nm kp slice.nil ps
           (auth.roleC x) nb [] true Hpn (by simpa using hsz))
         $$ [$Hat $Name $HN $KeyPermission $HS $Hks $unknownFields $HUs $Hnb $Hnbcap]
         as %b' ⟨Name, -, KeyPermission, -, unknownFields, -, Hb', Hcap', -⟩
       · simp only [↓reduceIte]; iexact Hfr)
    | (rw [decide_eq_false hg]
       wp_auto
       wp_apply (wp_Append p (DFrac.own 1) DFrac.discard DFrac.discard DFrac.discard nm kp slice.nil ps
           (auth.roleC x) slice.nil [] true Hpn (by simpa using hsz))
         $$ [$Hat $Name $HN $KeyPermission $HS $Hks $unknownFields $HUs $Hb $Hcap]
         as %b' ⟨Name, -, KeyPermission, -, unknownFields, -, Hb', Hcap', -⟩
       · simp only [↓reduceIte]; iexact Hfr)
  all_goals
    ihave Hm := Hback $$ %sc' [state Name KeyPermission unknownFields sizeCache]
    · unfold authRoleOwnP
      iexists st
      iframe HN HS HUs Hks
      iapply typedPointsto_combine _ _ _ Hpn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    try wp_auto
    wp_apply (wp_IsInit p)
    simp only [List.nil_append]
    rw [hee]
    ihave %Hbl := ownSlice_len _ _ _ $$ Hb'
    by_cases he : auth.roleEncode x = []
    · have h0 : b'.len = W64 0 := by rw [he] at Hbl; simp at Hbl; word
      simp only [h0]
      wp_auto
      wp_func_call; wp_call
      wp_auto
      wp_apply (wp_IsNil p)
      simp only [decide_eq_false Hpn]
      wp_auto
      have hp : arrayIndexRef w8 (sint.Z (W64 0))
          (globalAddr google_golang_org.protobuf.proto.emptyBuf) ≠ null :=
        fun h => Hnn (go.arrayIndexRef_null_inv _ _ _ h)
      iapply HΦ
      iframe Hm
      rw [he]
      isplitl []
      · iapply ownSlice_empty (DFrac.own 1) _ (by rfl) (by simp only; word)
        iapply array_empty _ _ hp
      · iapply ownSliceCap_empty _ rfl (by simp only; word)
    · have h0 : b'.len ≠ W64 0 := by
        intro h; apply he; apply List.eq_nil_of_length_eq_zero; rw [Hbl.1, h]; rfl
      simp only [decide_eq_false h0]
      wp_auto
      iapply HΦ
      iframe

end proof

end EtcdGrove
end Perennial
