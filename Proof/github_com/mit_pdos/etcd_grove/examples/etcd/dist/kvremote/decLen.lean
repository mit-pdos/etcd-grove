/-
The proof of `decLen` (`Spec/.../dist/kvremote/decLen.lean`): the length read, then checked against the
bytes left.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.decLen
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Dec__Int

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable [enc_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Assumptions]

theorem decLen.wp_proof (wp_Int : Dec.Int.spec (GF := GF) (hG := hG)) :
    decLen.spec (GF := GF) (hG := hG) := by
  intro d bs ok
  wp_start as Hd
  ihave #Penc : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc $$ []
  · iPkgInit
  try wp_auto
  wp_apply wp_Int d bs ok $$ [Hd] as %n Hd
  · iframe
  icases decPost_elim _ _ _ _ _ $$ Hd with ⟨%r, %ok1, Hd, %H1⟩
  unfold ownDec
  icases Hd with ⟨%s, %dq, Hd, Hs⟩
  ihave %Hl := ownSlice_len _ _ _ $$ Hs
  try wp_auto
  wp_if_destruct
  · iapply HΦ
    iright
    iexists r
    isplitr
    · ipureintro; word
    iexists s, dq
    iframe
  wp_if_destruct
  · iapply HΦ
    iright
    iexists r
    isplitr
    · ipureintro; word
    iexists s, dq
    iframe
  cases ok1
  · iapply HΦ
    iright
    iexists r
    isplitr
    · ipureintro; word
    iexists s, dq
    iframe
  obtain ⟨h1, h2⟩ := H1 rfl
  iapply HΦ
  ileft
  iexists r
  isplitr
  · ipureintro; refine ⟨h1, h2, by word, by word⟩
  iexists s, dq
  iframe

end proof

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
