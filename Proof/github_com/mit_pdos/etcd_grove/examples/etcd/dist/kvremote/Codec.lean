/-
The proof of `Codec` (`Spec/.../dist/kvremote/Codec.lean`): the seven function literals, each
against its part of `codecOk (kvR G sys Eop)`. The input encoder returns its bytes in a slice,
which bounds them (`ownSlice_len`), so the store's cut encoding is the bytes (`inEnc_eq`); a
decoder's accepted bytes are the encoding of the model value its result holds, which is the value
encoded (`inEnc_inj`, `outputBytes_inj`: the encodings' injectivity), the unknown output's
included (its decoding holds `errM`: `unkRcv`). `IsRead` is `!IsWrite`, the model input's
`!isWriteL`, which is the store's `isWriteK` on `Gen`'s inputs (`isWriteK_gen`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Codec
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.EncInput
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.DecInput
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.EncOutput
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.DecOutput
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.IsWrite

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open EtcdGrove EtcdGrove.etcd_txnlin
open EtcdGrove EtcdGrove.etcd_txnlin
open go_etcd_io.etcd.server.v3.etcdserver mvcc
open github_com.mit_pdos.etcd_grove.examples.lib
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]

/-- An input's cut encoding is the bytes of the input it was cut from. -/
theorem inEnc_inj {x m : InM} (h : inEnc x = inputBytes m) : x = m := by
  unfold inEnc at h
  split at h
  · exact inputBytes_inj h (by assumption)
  · have := congrArg List.length h
    simp [inputBytes, encU64_length] at this
    omega

theorem Codec.wp_proof (wp_EncInput : EncInput.spec (GF := GF) (hG := hG))
    (wp_DecInput : DecInput.spec (GF := GF) (hG := hG))
    (wp_EncOutput : EncOutput.spec (GF := GF) (hG := hG))
    (wp_DecOutput : DecOutput.spec (GF := GF) (hG := hG))
    (wp_IsWrite : IsWrite.spec (GF := GF) (hG := hG)) :
    Codec.spec (GF := GF) (hG := hG) := by
  intro G sys Eop
  wp_start
  ihave #Ptx : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork $$ []
  · iPkgInit
  wp_auto
  wp_func_lits
  wp_auto
  iapply HΦ
  unfold codecOk wireOk
  simp only [kvR]
  isplitr
  · isplitr
    · -- EncIn
      iintro %x %i !> %Φ' Hx HΦ'
      icases Hx with ⟨%y, %hx, #Hy⟩
      subst hx
      wp_auto
      wp_apply wp_EncInput y i.1 $$ [Hy] as %b Hb
      · iexact Hy
      ihave %Hlen := ownSlice_len _ _ _ $$ Hb
      try wp_auto
      iapply HΦ'
      rw [inEnc_eq _ (by obtain ⟨h1, h2⟩ := Hlen; word)]
      iexact Hb
    isplitr
    · -- DecIn
      iintro %i %b %dq !> %Φ' Hb HΦ'
      wp_auto
      wp_apply wp_DecInput b (inEnc i.1) dq $$ [Hb] as %y %ok Hok
      · iexact Hb
      try wp_auto
      iapply HΦ'
      iintro %hok
      icases Hok with (%hf | ⟨%m, ⟨%hok', %hm⟩, #Hm⟩)
      · subst hok; cases hf
      iexists y
      isplitr
      · ipureintro; rfl
      rw [inEnc_inj hm]
      iexact Hm
    isplitr
    · -- EncOut
      iintro %v %o !> %Φ' Hv HΦ'
      icases Hv with ⟨%y, %hv, #Hy⟩
      subst hv
      wp_auto
      wp_apply wp_EncOutput y o.1 $$ [Hy] as %b Hb
      · iexact Hy
      try wp_auto
      iapply HΦ'
      iexact Hb
    isplitr
    · -- DecOut
      iintro %o %b %dq !> %Φ' Hb HΦ'
      wp_auto
      wp_apply wp_DecOutput b (outputBytes o.1) dq $$ [Hb] as %y %ok Hok
      · iexact Hb
      try wp_auto
      iapply HΦ'
      iintro %hok
      icases Hok with (%hf | ⟨%m, ⟨%hok', %hm⟩, #Hm⟩)
      · subst hok; cases hf
      iexists y
      isplitr
      · ipureintro; rfl
      rw [outputBytes_inj hm o.2.2]
      iexact Hm
    isplitr
    · -- EncOut, the unknown output
      iintro %i %v %hv !> %Φ' - HΦ'
      subst hv
      wp_auto
      wp_apply wp_EncOutput errOut errM $$ [] as %b Hb
      · iapply outOwn_errOut
      try wp_auto
      iapply HΦ'
      iexact Hb
    · -- DecOut, the unknown output
      iintro %i %v %b %dq %hv !> %Φ' Hb HΦ'
      wp_auto
      wp_apply wp_DecOutput b (outputBytes errM) dq $$ [Hb] as %y %ok Hok
      · iexact Hb
      try wp_auto
      iapply HΦ'
      iintro %hok
      icases Hok with (%hf | ⟨%m, ⟨%hok', %hm⟩, #Hm⟩)
      · subst hok; cases hf
      iexists y
      isplitr
      · ipureintro; rfl
      rw [outputBytes_inj hm errM_len]
      iexact Hm
  isplitr
  · -- IsRead
    iintro %x %i !> %Φ' Hx HΦ'
    icases Hx with ⟨%y, %hx, #Hy⟩
    subst hx
    wp_auto
    wp_apply wp_IsWrite y i.1 $$ [Hy]
    · iexact Hy
    try wp_auto
    have e : isWriteL i.1 = kvB.isWrite i.1 := (isWriteK_gen i.1 i.2.1).symm
    rw [e]
    iapply HΦ'
    itrivial
  isplitr
  · -- Unknown
    iintro %x %i !> %Φ' - HΦ'
    wp_auto
    change Iris.ProofMode.Entails' _ (Φ' #(boxOut errOut))
    iapply HΦ'
    itrivial
  isplitr
  · -- IsUnknown, an output
    iintro %v %o !> %Φ' Hv HΦ'
    icases Hv with ⟨%y, %hv, #Hy⟩
    subst hv
    iunfold outOwn at Hy
    icases Hy with ⟨%hy, -⟩
    wp_auto
    rw [hy.1, o.2.1]
    iapply HΦ'
    itrivial
  · -- IsUnknown, an unknown output
    iintro %i %v !> %Φ' Hv HΦ'
    icases Hv with ⟨%y, %hv, #Hy⟩
    subst hv
    iunfold outOwn at Hy
    icases Hy with ⟨%hy, -⟩
    wp_auto
    have he : errM.err = true := rfl
    rw [hy.1, he]
    iapply HΦ'
    itrivial

end proof

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
