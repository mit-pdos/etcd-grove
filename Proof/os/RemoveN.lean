/-
The proof of `Spec/os/RemoveN.lean`: `Proof/os/RemoveParts.lean`'s `os.Remove.wp_proofFileSncNFmtCore` (Go's
`os.Remove`; the proof of `specFileSnc` with the claim generalized), its post's `fmt` fact dropped.
-/
module

public import Spec.os.RemoveN
public import Proof.os.PkgInit
public import Proof.os.RemoveParts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

theorem os.Remove.wp_proofFileSncN : os.Remove.specFileSncN (GF := GF) (hG := hG) := by
  intro d b j i N R dq h q r qc Q hb hbN hi hq
  iintro %Φ Hpre HΦ
  iapply (os.Remove.wp_proofFileSncNFmtCore d b j i N R dq h q r qc Q hb hbN hi hq) $$ Hpre
  iintro %err
  inext
  iintro ⟨-, -, Hrest⟩
  iapply HΦ $$ Hrest

/-- `specFileSncNFmt`: the `fmt` fact from `syscall`'s package fact, as `Remove.lean`'s `wp_proofFileSnc`. -/
theorem os.Remove.wp_proofFileSncNFmt : os.Remove.specFileSncNFmt (GF := GF) (hG := hG) := by
  intro d b j i N R dq h q r qc Q hb hbN hi hq
  wp_start_folded as ⟨#Hos, #Hsi, Hp, Hperm, Hn, Hau⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  wp_apply (os.Remove.wp_proofFileSncNFmtCore d b j i N R dq h q r qc Q hb hbN hi hq) $$ [Hp Hperm Hn Hau]
    as %err ⟨#Hfe, Herr, Hp, Hperm, Hrest⟩
  · iframe; iframe #
  iapply HΦ
  isplitr
  · iapply Hfe $$ Hsys
  iframe

end proof

end EtcdGrove
end Perennial
