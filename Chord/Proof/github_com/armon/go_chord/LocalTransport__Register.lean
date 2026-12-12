/- Lean-first (no Rocq counterpart).

The proof of `LocalTransport.Register.spec`, over `Vnode.String`'s and `TCPTransport.Register`'s specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.LocalTransport__Register
public import Chord.Spec.github_com.armon.go_chord.TCPTransport__Register
public import Chord.Spec.github_com.armon.go_chord.Vnode__String
public import Perennial.Proof.sync.Results
import all Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem LocalTransport.Register.wp_proof (wp_String : Vnode.String.spec (GF := GF) (hG := hG))
    (wp_TRegister : TCPTransport.Register.spec (GF := GF) (hG := hG)) :
    LocalTransport.Register.spec (GF := GF) (hG := hG) := by
  intro ok r lt t lv
  wp_start as ⟨#Hrs, #Hin, #Hvl⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hcore : isVnodeCore ok lv $$ []
  · unfold isVnodeCore isRingShared
    iexists r; iframe Hvl; iexists lt, t; iexact Hrs
  ihave #Hrs2 := Hrs
  iunfold isRingSharedAt at Hrs2
  icases Hrs2 with ⟨%cfg, %cv, -, -, -, -, -, #Hltr⟩
  iunfold isLocalTr at Hltr
  icases Hltr with ⟨%lm, #Hrem, #Hloc, #Hout, #Hpool⟩
  ihave %Hsmall : ⌜okSmall ok⌝ $$ []
  · unfold isTCPOut; icases Hout with ⟨%a, %b, %c, -, -, -, -, -, -, %h⟩; ipureintro; exact h
  iunfold rwPool at Hpool
  icases Hpool with ⟨#Hguard, -⟩
  ihave #Hvl2 := Hvl
  iunfold vnLocal at Hvl2
  icases Hvl2 with ⟨%γ, #Hvl2⟩
  iunfold vnLocalG at Hvl2
  icases Hvl2 with ⟨#Hp, -, -⟩
  iunfold vnodePtr at Hp
  icases Hp with ⟨%vv, %id, %Hnn, #Hvv, #Hid, %Hok⟩
  have hlen : id.length < 2 ^ 62 := by
    have := (Hsmall _ Hok).1; simp at this; omega
  wp_auto
  wp_apply wp_String _ vv id hlen $$ [] as %key -
  · iframe Hvv Hid
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Lock_guard $$ [] as ⟨Hlk, HP⟩
  · iframe Hguard
  iunfold ltLockP at HP
  icases HP with ⟨%host, %mv, Hh, Hm, HE⟩
  iStructNamed Hvv
  wp_auto
  wp_apply (wp_mapInsert go.string lm mv key _) $$ Hm as Hm
  (try wp_auto)
  ipersist «$r0»
  wp_apply sync.RWMutex.wp_Unlock_guard $$ [Hlk Hm Hh HE]
  · iframe Hlk
    inext
    iunfold ltLockP
    iexists _, _
    iframe Hm Hh
    iapply (BigSepM.bigSepM_insert_delete).2
    isplitr [HE]
    · iunfold rpcEntry
      iexists lv
      iframe «$r0»
      iexact Hvl
    iapply (BigSepM.bigSepM_subseteq (m₁ := mv) (m₂ := GMap.delete key mv)
      (Iris.Std.LawfulPartialMap.delete_subset_self (m := mv) (i := key))) $$ HE
  unfold tcpTransportVal
  wp_apply wp_TRegister ok t lv $$ []
  · iframe Hin Hcore
  iapply HΦ
  itrivial

end proof

end github_com.armon.go_chord

end Perennial
