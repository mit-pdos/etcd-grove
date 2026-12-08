/-
Lean-first (no Rocq counterpart).

The proof of `Codec` (`Spec/.../dist/leasetiming/Codec.lean`): the seven function literals, each against its part of
`doCodecOk (ltSvc upd)`. The encoders append every field (`enc`'s `Enc` methods) and return the bytes in a slice,
which bounds them (`ownSlice_len`), so the cut encodings are the bytes (`inEnc_eq`, `outEnc_eq`); a decoder that
accepts read every field and the end of the bytes (`Dec.Done`), so its bytes are the encoding of the value it
returns, which is the value encoded (`inEnc_dec`, `outEnc_dec`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Codec
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__Int
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__Str
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__I64
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Enc__Bool
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.NewDec
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Int
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Str
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__I64
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Bool
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Done

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.lib.remote github_com.mit_pdos.etcd_grove.examples.lib
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [ρ : RemoteGS]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]

theorem Codec.wp_proof
    (wp_EncInt : Enc.Int.spec (GF := GF) (hG := hG))
    (wp_EncStr : Enc.Str.spec (GF := GF) (hG := hG))
    (wp_EncI64 : Enc.I64.spec (GF := GF) (hG := hG))
    (wp_EncBool : Enc.Bool.spec (GF := GF) (hG := hG))
    (wp_NewDec : NewDec.spec (GF := GF) (hG := hG))
    (wp_DecInt : Dec.Int.spec (GF := GF) (hG := hG))
    (wp_DecStr : Dec.Str.spec (GF := GF) (hG := hG))
    (wp_DecI64 : Dec.I64.spec (GF := GF) (hG := hG))
    (wp_DecBool : Dec.Bool.spec (GF := GF) (hG := hG))
    (wp_Done : Dec.Done.spec (GF := GF) (hG := hG)) :
    Codec.spec (GF := GF) (hG := hG) := by
  intro upd
  wp_start
  ihave #Penc : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc $$ []
  · iPkgInit
  wp_auto
  wp_func_lits
  wp_auto
  iapply HΦ
  unfold doCodecOk wireOk
  simp only [ltSvc]
  isplitr
  · isplitr
    · -- EncIn
      iintro %x %i !> %Φ' %Hx HΦ'
      subst Hx
      wp_auto
      ihave He : ownEnc «$r0_ptr» [] $$ [«$r0»]
      · unfold ownEnc
        iexists slice.nil
        iframe
        isplitl []
        · iapply ownSlice_nil
        · iapply ownSliceCap_nil
      wp_apply wp_EncInt _ _ i.Kind' $$ [He] as He
      · iframe
      (try wp_auto)
      wp_apply wp_EncStr _ _ i.Key' $$ [He] as He
      · iframe
      (try wp_auto)
      wp_apply wp_EncStr _ _ i.Val' $$ [He] as He
      · iframe
      (try wp_auto)
      wp_apply wp_EncI64 _ _ i.TTL' $$ [He] as He
      · iframe
      (try wp_auto)
      wp_apply wp_EncI64 _ _ i.Wait' $$ [He] as He
      · iframe
      (try wp_auto)
      iunfold ownEnc at He
      icases He with ⟨%s, He, Hs, -⟩
      ihave %Hlen := ownSlice_len _ _ _ $$ Hs
      (try wp_auto)
      iapply HΦ'
      have e : inEnc i = [] ++ encU64 i.Kind' ++ encStr i.Key' ++ encStr i.Val' ++ encU64 i.TTL' ++
          encU64 i.Wait' := by
        rw [inEnc_eq _ (by simp only [inputBytes, List.length_append, List.nil_append] at Hlen ⊢; word)]
        simp only [inputBytes, List.nil_append]
      rw [e]
      iexact Hs
    isplitr
    · -- DecIn
      iintro %i %b %dq !> %Φ' Hb HΦ'
      wp_auto
      wp_apply wp_NewDec b _ dq $$ [Hb] as %d Hd
      · iframe
      (try wp_auto)
      wp_apply wp_DecInt d _ true $$ [Hd] as %k Hd
      · iframe
      icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r1, %ok1, Hd, %H1⟩
      (try wp_auto)
      wp_apply wp_DecStr d r1 ok1 $$ [Hd] as %key Hd
      · iframe
      icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r2, %ok2, Hd, %H2⟩
      (try wp_auto)
      wp_apply wp_DecStr d r2 ok2 $$ [Hd] as %val Hd
      · iframe
      icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r3, %ok3, Hd, %H3⟩
      (try wp_auto)
      wp_apply wp_DecI64 d r3 ok3 $$ [Hd] as %ttl Hd
      · iframe
      icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r4, %ok4, Hd, %H4⟩
      (try wp_auto)
      wp_apply wp_DecI64 d r4 ok4 $$ [Hd] as %w Hd
      · iframe
      icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r5, %ok5, Hd, %H5⟩
      (try wp_auto)
      wp_apply wp_Done d r5 ok5 $$ [Hd] as %dn %Hdn
      · iframe
      (try wp_auto)
      iapply HΦ'
      iintro %hdn
      ipureintro
      obtain ⟨h5, hnil⟩ := Hdn hdn
      obtain ⟨h4, e5⟩ := H5 h5
      obtain ⟨h3, e4⟩ := H4 h4
      obtain ⟨h2, e3⟩ := H3 h3
      obtain ⟨h1, e2⟩ := H2 h2
      obtain ⟨-, e1⟩ := H1 h1
      have e : inEnc i = inputBytes ⟨k, key, val, ttl, w⟩ := by
        rw [e1, e2, e3, e4, e5, hnil]
        simp only [inputBytes, List.append_assoc, List.append_nil]
      rw [inEnc_dec e]
    isplitr
    · -- EncOut
      iintro %v %o !> %Φ' %Hv HΦ'
      subst Hv
      wp_auto
      ihave He : ownEnc «$r0_ptr» [] $$ [«$r0»]
      · unfold ownEnc
        iexists slice.nil
        iframe
        isplitl []
        · iapply ownSlice_nil
        · iapply ownSliceCap_nil
      wp_apply wp_EncBool _ _ o.Unknown' $$ [He] as He
      · iframe
      (try wp_auto)
      wp_apply wp_EncInt _ _ o.Ev' $$ [He] as He
      · iframe
      (try wp_auto)
      wp_apply wp_EncStr _ _ o.Val' $$ [He] as He
      · iframe
      (try wp_auto)
      iunfold ownEnc at He
      icases He with ⟨%s, He, Hs, -⟩
      ihave %Hlen := ownSlice_len _ _ _ $$ Hs
      (try wp_auto)
      iapply HΦ'
      have e : outEnc o = [] ++ encBool o.Unknown' ++ encU64 o.Ev' ++ encStr o.Val' := by
        rw [outEnc_eq _ (by simp only [outputBytes, List.length_append, List.nil_append] at Hlen ⊢; word)]
        simp only [outputBytes, List.nil_append]
      rw [e]
      iexact Hs
    isplitr
    · -- DecOut
      iintro %o %b %dq !> %Φ' Hb HΦ'
      wp_auto
      wp_apply wp_NewDec b _ dq $$ [Hb] as %d Hd
      · iframe
      (try wp_auto)
      wp_apply wp_DecBool d _ true $$ [Hd] as %u Hd
      · iframe
      icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r1, %ok1, Hd, %H1⟩
      (try wp_auto)
      wp_apply wp_DecInt d r1 ok1 $$ [Hd] as %ev Hd
      · iframe
      icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r2, %ok2, Hd, %H2⟩
      (try wp_auto)
      wp_apply wp_DecStr d r2 ok2 $$ [Hd] as %val Hd
      · iframe
      icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r3, %ok3, Hd, %H3⟩
      (try wp_auto)
      wp_apply wp_Done d r3 ok3 $$ [Hd] as %dn %Hdn
      · iframe
      (try wp_auto)
      iapply HΦ'
      iintro %hdn
      ipureintro
      obtain ⟨h3, hnil⟩ := Hdn hdn
      obtain ⟨h2, e3⟩ := H3 h3
      obtain ⟨h1, e2⟩ := H2 h2
      obtain ⟨-, e1⟩ := H1 h1
      have e : outEnc o = outputBytes ⟨u, ev, val⟩ := by
        rw [e1, e2, e3, hnil]
        simp only [outputBytes, List.append_assoc, List.append_nil]
      rw [outEnc_dec e]
    isplitr
    · -- EncOut, the unknown output
      iintro %i %v %Hv !> %Φ' - HΦ'
      subst Hv
      wp_auto
      ihave He : ownEnc «$r0_ptr» [] $$ [«$r0»]
      · unfold ownEnc
        iexists slice.nil
        iframe
        isplitl []
        · iapply ownSlice_nil
        · iapply ownSliceCap_nil
      wp_apply wp_EncBool _ _ true $$ [He] as He
      · iframe
      (try wp_auto)
      wp_apply wp_EncInt _ _ (W64 0) $$ [He] as He
      · iframe
      (try wp_auto)
      wp_apply wp_EncStr _ _ [] $$ [He] as He
      · iframe
      (try wp_auto)
      iunfold ownEnc at He
      icases He with ⟨%s, He, Hs, -⟩
      ihave %Hlen := ownSlice_len _ _ _ $$ Hs
      (try wp_auto)
      iapply HΦ'
      have e : outEnc unkOutput = [] ++ encBool true ++ encU64 (W64 0) ++ encStr [] := by
        rw [outEnc_eq _ (by simp only [outputBytes, unkOutput, List.length_append, List.nil_append] at Hlen ⊢; word)]
        simp only [outputBytes, unkOutput, List.nil_append]
      rw [e]
      iexact Hs
    · -- DecOut, the unknown output
      iintro %i %v %b %dq %Hv !> %Φ' Hb HΦ'
      subst Hv
      wp_auto
      wp_apply wp_NewDec b _ dq $$ [Hb] as %d Hd
      · iframe
      (try wp_auto)
      wp_apply wp_DecBool d _ true $$ [Hd] as %u Hd
      · iframe
      icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r1, %ok1, Hd, %H1⟩
      (try wp_auto)
      wp_apply wp_DecInt d r1 ok1 $$ [Hd] as %ev Hd
      · iframe
      icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r2, %ok2, Hd, %H2⟩
      (try wp_auto)
      wp_apply wp_DecStr d r2 ok2 $$ [Hd] as %val Hd
      · iframe
      icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r3, %ok3, Hd, %H3⟩
      (try wp_auto)
      wp_apply wp_Done d r3 ok3 $$ [Hd] as %dn %Hdn
      · iframe
      (try wp_auto)
      iapply HΦ'
      ipureintro
      intro hdn
      obtain ⟨h3, hnil⟩ := Hdn hdn
      obtain ⟨h2, e3⟩ := H3 h3
      obtain ⟨h1, e2⟩ := H2 h2
      obtain ⟨-, e1⟩ := H1 h1
      have e : outEnc unkOutput = outputBytes ⟨u, ev, val⟩ := by
        rw [e1, e2, e3, hnil]
        simp only [outputBytes, List.append_assoc, List.append_nil]
      rw [outEnc_dec e]
  isplitr
  · -- IsRead
    iintro %x %i !> %Φ' %Hx HΦ'
    subst Hx
    wp_auto
    rw [show (!ltIsWrite i) = decide (i.Kind' = W64 0) by simp [ltIsWrite]]
    iapply HΦ'
    itrivial
  isplitr
  · -- Unknown
    iintro %x %i !> %Φ' %Hx HΦ'
    subst Hx
    wp_auto
    iapply HΦ'
    itrivial
  isplitr
  · -- IsUnknown, an output
    iintro %v %o !> %Φ' %Hv HΦ'
    subst Hv
    wp_auto
    iapply HΦ'
    itrivial
  · -- IsUnknown, an unknown output
    iintro %i %v !> %Φ' %Hv HΦ'
    obtain rfl : v = boxOut unkOutput := Hv.elim id id
    wp_auto
    iapply HΦ'
    itrivial

end proof

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
end Perennial
