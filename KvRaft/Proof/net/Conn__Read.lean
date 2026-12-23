-- The copy for the part `KvRaft/` of `Net/Proof/net/Conn__Read.lean` (etc/copy-part.py; rerun it, do not edit).
/-
The proof of `Net/Spec/net/Conn__Read.lean`: `*TCPConn`'s promoted `Read` calls its `conn`'s
(`conn.Read.wp_proofLc`, `EmbeddedConn__Read.lean`).
-/
module

public import KvRaft.Spec.net.Conn__Read
public import KvRaft.Proof.net.EmbeddedConn__Read

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]
variable [go.BasicIntoValInj]

theorem Conn.Read.wp_proofLc : Conn.Read.specLc (GF := GF) (hG := hG) := by
  intro t cn s a la ra b bs0 eof ed Q
  iintro %Φ H HΦ
  wp_method_call
  wp_pures
  iapply conn.Read.wp_proofLc t cn s a la ra b bs0 eof ed Q $$ H
  inext
  iexact HΦ

/-- `Conn.Read.spec`, from `Conn.Read.specLc`: the count as `ReadOut`'s, the credits dropped. -/
theorem Conn.Read.wp_proof : Conn.Read.spec (GF := GF) (hG := hG) := by
  intro t cn s a la ra b bs0 eof ed Q
  iintro %Φ H HΦ
  iapply Conn.Read.wp_proofLc t cn s a la ra b bs0 eof ed Q $$ H
  inext
  iintro %k %err ⟨%r, %bs', HQ, Hsl, %Hout, He, -, -⟩
  iapply HΦ
  iexists r, bs'
  iframe HQ Hsl He
  ipureintro
  cases r with
  | bytes bs =>
    obtain ⟨h1, h2⟩ := Hout
    refine ⟨?_, h2⟩
    simp only [sint.nat, h1]; omega
  | eof => exact Hout
  | err k => exact Hout

end proof

end net
end Perennial
