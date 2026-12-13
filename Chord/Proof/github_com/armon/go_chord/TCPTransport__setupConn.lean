/- Lean-first (no Rocq counterpart).

The proof of `TCPTransport.setupConn.spec`: the two socket options' updates (`sockopt_true`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.TCPTransport__setupConn
public import Chord.Proof.github_com.armon.go_chord.NetErr
public import Net.Spec.net.TCPConn__SetNoDelay
public import Net.Spec.net.TCPConn__SetKeepAlive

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

theorem TCPTransport.setupConn.wp_proof
    (wp_SetNoDelay : net.TCPConn.SetNoDelay.spec (GF := GF) (hG := hG))
    (wp_SetKeepAlive : net.TCPConn.SetKeepAlive.spec (GF := GF) (hG := hG)) :
    TCPTransport.setupConn.spec (GF := GF) (hG := hG) := by
  intro t c cn s a la ra
  wp_start as ⟨#Hc, #Hci⟩
  (try wp_auto)
  wp_apply wp_SetNoDelay c cn s a la ra true (fun _ => iprop(True)) $$ [] as %e1 -
  · iframe Hc
    iapply sockopt_true cn s (some true) $$ Hci
  (try wp_auto)
  wp_apply wp_SetKeepAlive c cn s a la ra true (fun _ => iprop(True)) $$ [] as %e2 -
  · iframe Hc
    iapply sockopt_true cn s (some true) $$ Hci
  (try wp_auto)
  iapply HΦ
  itrivial

end proof

end github_com.armon.go_chord

end Perennial
