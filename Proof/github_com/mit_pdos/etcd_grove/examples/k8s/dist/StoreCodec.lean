/- Lean-first (no Rocq counterpart).
The proof of `StoreCodec` (`Spec/.../k8s/dist/StoreCodec.lean`): each closure by its callee's spec; the
decoders' answers by `inBytes_cap_dec`/`SOut.bytes_cap_dec`, the encoders' bytes total by `ownSlice_len`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreCodec
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.EncInput
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.DecInput
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.EncStoreOut
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.DecOutput
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.IsWrite

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc
open k8s k8s_etcd3 Net
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [enc_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Assumptions]


theorem StoreCodec.wp_proof
    (wp_EncInput : EncInput.spec (GF := GF) (hG := hG))
    (wp_DecInput : DecInput.spec (GF := GF) (hG := hG))
    (wp_EncStoreOut : EncStoreOut.spec (GF := GF) (hG := hG))
    (wp_DecOutput : DecOutput.spec (GF := GF) (hG := hG))
    (wp_IsWrite : IsWrite.spec (GF := GF) (hG := hG)) :
    StoreCodec.spec (GF := GF) (hG := hG) := by
  intro _ _ upd
  wp_start
  ihave #Pk : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 $$ []
  · iPkgInit
  wp_auto
  wp_func_lits
  wp_auto
  iapply HΦ
  unfold doCodecOk wireOk
  simp only [storeSvc]
  isplitr
  · isplitr
    · -- EncIn
      iintro %x %i !> %Φ' %Hx HΦ'
      subst Hx
      wp_auto
      wp_apply wp_EncInput i as %b Hb
      ihave %Hlen := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      iapply HΦ'
      rw [cap63_of _ (by obtain ⟨h1, h2⟩ := Hlen; word)]
      iexact Hb
    isplitr
    · -- DecIn
      iintro %i %b %dq !> %Φ' Hb HΦ'
      wp_auto
      wp_apply wp_DecInput b (cap63 (inBytes i)) dq $$ [Hb] as %x' %ok %Hok
      · iexact Hb
      try wp_auto
      iapply HΦ'
      iintro %hok
      ipureintro
      rw [inBytes_cap_dec (Hok hok)]
    isplitr
    · -- EncOut
      iintro %v %o !> %Φ' #Hv HΦ'
      icases Hv with ⟨%y, %Hy, #Hc⟩
      obtain ⟨rfl, hy⟩ := Hy
      wp_auto
      wp_apply wp_EncStoreOut y o.Compacted $$ [Hc] as %b Hb
      · iexact Hc
      ihave %Hlen := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      iapply HΦ'
      rw [hy] at Hlen ⊢
      rw [cap63_of _ (by obtain ⟨h1, h2⟩ := Hlen; word)]
      iexact Hb
    isplitr
    · -- DecOut
      iintro %o %b %dq !> %Φ' Hb HΦ'
      wp_auto
      wp_apply wp_DecOutput b (cap63 o.bytes) dq $$ [Hb] as %so %ok %Hok
      · iexact Hb
      try wp_auto
      iapply HΦ'
      iintro %hok
      iexists so
      ipureintro
      exact ⟨rfl, SOut.bytes_cap_dec (Hok hok)⟩
    isplitr
    · iintro %i %v %h
      exact False.elim h
    · iintro %i %v %b %dq %h
      exact False.elim h
  isplitr
  · -- IsRead
    iintro %x %i !> %Φ' %Hx HΦ'
    subst Hx
    wp_auto
    wp_apply wp_IsWrite i
    try wp_auto
    iapply HΦ'
    itrivial
  isplitr
  · -- Unknown
    iintro %x %i !> %Φ' %Hx HΦ'
    subst Hx
    wp_auto
    wp_if_destruct
    · try wp_auto
      iapply HΦ'
      ipureintro
      unfold unkSO
      split <;> (try simp_all)
      rfl
    · try wp_auto
      iapply HΦ'
      ipureintro
      unfold unkSO
      split <;> (try simp_all)
      rfl
  isplitr
  · -- IsUnknown, an output
    iintro %v %o !> %Φ' #Hv HΦ'
    icases Hv with ⟨%so, %Hso⟩
    obtain ⟨rfl, rfl⟩ := Hso
    wp_auto
    wp_if_destruct
    · try wp_auto
      have e : (SOut.ofOut so.Out' so.Compacted').isUnk = true := by simp_all [SOut.isUnk, SOut.ofOut]
      ieval (simp only [e]) at HΦ'
      iapply HΦ'
      itrivial
    · try wp_auto
      have e : (SOut.ofOut so.Out' so.Compacted').isUnk = so.Out'.WFailed' := by
        simp_all [SOut.isUnk, SOut.ofOut]
      ieval (simp only [e]) at HΦ'
      iapply HΦ'
      itrivial
  · -- IsUnknown, an unknown output
    iintro %i %v !> %Φ' Hv HΦ'
    icases Hv with (%Hv | %Hv)
    rotate_left
    · exact False.elim Hv
    subst Hv
    wp_auto
    wp_if_destruct
    · try wp_auto
      iapply HΦ'
      itrivial
    · try wp_auto
      have e : (unkSO i).Out'.WFailed' = true := by
        unfold unkSO at *; split <;> simp_all
      rw [e]
      iapply HΦ'
      itrivial

end proof

end k8s_dist
end EtcdGrove
end Perennial
