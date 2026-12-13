/- Lean-first (no Rocq counterpart).

The proof of `Create.spec` (`Chord/Spec/github_com/armon/go_chord/Create.lean`), over its callees'
specs: `sha1.New` and `Size` (`hashBits` = 160), `Ring.init`, `setLocalSuccessors` (which takes the
creator's halves of the vnodes' flags) and `schedule`; the ring's parts `init` gives are `isRing`'s.
-/
module

public import Chord.Spec.github_com.armon.go_chord.Create
import all Chord.Proof.github_com.armon.go_chord.Api
public import Chord.Spec.github_com.armon.go_chord.Ring__init
public import Chord.Spec.github_com.armon.go_chord.Ring__setLocalSuccessors
public import Chord.Spec.github_com.armon.go_chord.Ring__schedule
public import Chord.Spec.crypto.sha1.New
public import Chord.Spec.crypto.sha1.digest__Size

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : Net.NetProtoGS]

theorem Create.wp_proof
    (wp_New : crypto.sha1.New.spec (GF := GF) (hG := hG))
    (wp_Size : crypto.sha1.digest.Size.spec (GF := GF) (hG := hG))
    (wp_init : Ring.init.spec (GF := GF) (hG := hG))
    (wp_setLocalSuccessors : Ring.setLocalSuccessors.spec (GF := GF) (hG := hG))
    (wp_schedule : Ring.schedule.spec (GF := GF) (hG := hG)) :
    Create.spec (GF := GF) (hG := hG) := by
  intro ok c cv t Hoff Hcfg Hown Hb
  wp_start as ⟨Hc, #Htcp, Htok⟩
  obtain ⟨Hnv, Hns, Hhf, Hdel⟩ := Hcfg
  wp_auto
  rw [Hhf]
  wp_apply wp_New as %d ⟨%v, Hd, %Hv⟩
  wp_apply wp_Size
  wp_apply (wp_init ok _ c { cv with hashBits' := W64 20 * W64 8 } t Hoff
      ⟨Hnv, Hns, Hhf, Hdel⟩ (by word) Hown Hb) $$ [Hc «$r0»] as
    ⟨%lt, %vsl, %lvs, %γs, #Hsh, #Hc', Hvn, Hvs, %Hlen, #Hlvs, Hγs⟩
  · iframe; iexact Htcp
  ipersist Hvn
  ipersist Hvs
  wp_apply (wp_setLocalSuccessors ok _ lt t vsl lvs γs) $$ [Hγs]
  · iframe Hγs Hsh Hvn Hvs
    ipureintro; exact Hlen
  wp_apply (wp_schedule ok _ lt t vsl lvs)
  · iframe Hsh Hvn Hvs Hlvs
  iapply HΦ
  iframe Htok
  isplitr
  · ipureintro; rfl
  unfold isRing isTCP
  icases Htcp with ⟨-, #Hin⟩
  iexists lt, t, vsl, lvs
  iframe Hsh Hin Hvn Hvs Hlvs
  ipureintro; exact Hlen

end proof

end github_com.armon.go_chord

end Perennial
