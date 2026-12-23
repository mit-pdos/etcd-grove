-- The copy for the part `KvRaft/` of `Net/Proof/net/Conn__Close.lean` (etc/copy-part.py; rerun it, do not edit).
/-
The proof of `Net/Spec/net/Conn__Close.lean`: `*TCPConn`'s promoted `Close` calls its `conn`'s
(`conn.Close.wp_proof`, `EmbeddedConn__Close.lean`).
-/
module

public import KvRaft.Spec.net.Conn__Close
public import KvRaft.Proof.net.EmbeddedConn__Close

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

theorem Conn.Close.wp_proof : Conn.Close.spec (GF := GF) (hG := hG) := by
  intro t cn s a la ra Q
  iintro %Φ H HΦ
  wp_method_call
  wp_pures
  iapply conn.Close.wp_proof t cn s a la ra Q $$ H
  inext
  iexact HΦ

end proof

end net
end Perennial
