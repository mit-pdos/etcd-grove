/- Lean-first (no Rocq counterpart).

The proof of `TCPTransport.Register.spec`, over `Vnode.String`'s spec.
-/
module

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

theorem TCPTransport.Register.wp_proof (wp_String : Vnode.String.spec (GF := GF) (hG := hG)) :
    TCPTransport.Register.spec (GF := GF) (hG := hG) := by
  intro ok t lv
  wp_start as ⟨#Hin, #Hcore⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hc2 : (∃ r : Loc, vnLocal ok r lv ∗ ∃ lt t' : Loc, isRingSharedAt ok r lt t') $$ []
  · unfold isVnodeCore isRingShared; iexact Hcore
  icases Hc2 with ⟨%r, #Hvl, %lt, %t', #Hrs⟩
  iunfold isRingSharedAt at Hrs
  icases Hrs with ⟨%cfg, %cv, -, -, -, -, -, #Hltr⟩
  iunfold isLocalTr at Hltr
  icases Hltr with ⟨%lm0, -, -, #Hout, -⟩
  ihave %Hsmall : ⌜okSmall ok⌝ $$ []
  · unfold isTCPOut; icases Hout with ⟨%a, %b, %c, -, -, -, -, -, -, %h⟩; ipureintro; exact h
  iunfold vnLocal at Hvl
  icases Hvl with ⟨%γ, #Hvl⟩
  iunfold vnLocalG at Hvl
  icases Hvl with ⟨#Hp, -, -⟩
  iunfold vnodePtr at Hp
  icases Hp with ⟨%vv, %id, %Hnn, #Hvv, #Hid, %Hok⟩
  have hlen : id.length < 2 ^ 62 := by
    have := (Hsmall _ Hok).1; simp at this; omega
  iunfold isTCPIn at Hin
  icases Hin with ⟨%lm, %im, #Hlm, #Him, #Hpool⟩
  iunfold rwPool at Hpool
  icases Hpool with ⟨#Hguard, -⟩
  wp_auto
  wp_apply wp_String _ vv id hlen $$ [] as %key %Hkey
  · iframe Hvv Hid
  (try wp_auto)
  wp_apply sync.RWMutex.wp_Lock_guard $$ [] as ⟨Hlk, HP⟩
  · iframe Hguard
  iunfold tcpLockP at HP
  icases HP with ⟨%mv, %iv, >Hm, >Hi, HE, >%Hkeys⟩
  wp_auto
  wp_apply (wp_mapInsert go.string lm mv key _) $$ Hm as Hm
  (try wp_auto)
  ipersist «$r0»
  wp_apply sync.RWMutex.wp_Unlock_guard $$ [Hlk Hm Hi HE]
  · iframe Hlk
    inext
    iunfold tcpLockP
    iexists _, iv
    iframe Hm Hi
    isplitl [HE]
    · iapply (BigSepM.bigSepM_insert_delete).2
      isplitr [HE]
      · iunfold rpcEntry
        iexists lv
        iframe «$r0»
        iexact Hcore
      iapply (BigSepM.bigSepM_subseteq (m₁ := mv) (m₂ := GMap.delete key mv)
        (Iris.Std.LawfulPartialMap.delete_subset_self (m := mv) (i := key))) $$ HE
    ipureintro
    intro k hk
    by_cases hkk : k = key
    · subst hkk; exact ⟨⟨id, vv.Host'⟩, Hok, Hkey⟩
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm hkk)] at hk
      exact Hkeys k hk
  (try wp_auto)
  iapply HΦ
  itrivial

end proof

end github_com.armon.go_chord

end Perennial
