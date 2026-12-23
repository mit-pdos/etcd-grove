/- Lean-first (no Rocq counterpart).

`swiftnet.RPCAddr`'s proof: `host(addr)` and `port(addr)` (valid: `hostOf`, `portNat`), then
`fmt.Sprintf("%s:%d", ...)` of the host and the port plus 1000 (`uint64`: no wrap below `2 ^ 17`).
-/
module

public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.RPCAddr
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.host
public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.port
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.AddrFacts
public import Perennial.Proof.fmt
public import Proof.fmt.SprintfPure
public import Perennial.Proof.fmt.Link

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.imdea_software.swiftpaxos.examples.swiftnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

open swiftpaxos_dist

set_option goose.wp.extras true

/-- `Sprintf("%s:%d", x, n)` for a string `x` and a `uint64` `n` is exactly `x:n`. -/
private theorem sprintf_str_colon_d (x : GoString) (n : w64) (out : GoString)
    (h : out = _root_.Perennial.fmt.render [.dir none _root_.Perennial.fmt.verb_s, .lit go!":",
      .dir none _root_.Perennial.fmt.verb_d] [.str x, .int (uint.Z n)]) :
    out = x ++ go!":" ++ fmt.decimal (uint.Z n) := by
  rw [h]; simp (config := { decide := true }) [_root_.Perennial.fmt.dirOutFn, _root_.Perennial.fmt.render,
    _root_.Perennial.fmt.decimalPad_zero]

theorem RPCAddr.wp_proof [HasExt reflectExt] (wp_host : host.spec (GF := GF) (hG := hG))
    (wp_port : port.spec (GF := GF) (hG := hG)) : RPCAddr.spec (GF := GF) (hG := hG) := by
  intro a ha
  have hle := portNat_le ha
  wp_start
  wp_auto
  wp_apply (wp_host a)
  wp_apply (wp_port a ha)
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType go.any))))
    (Val (LiteralValueV _)))
  iapply wp_slice_literal (V := GoInterface) (t := go.any)
    [interface.mkOk go.string #(hostOf a),
     interface.mkOk go.uint64 #(W64 (portNat a : Int) + W64 1000)]
  wp_auto
  isplitl []
  · ipureintro; rfl
  iintro %lit_ptr ⟨Hlit, -⟩
  wp_auto
  wp_apply _root_.Perennial.EtcdGrove.fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"%s:%d"
      [.dir none _root_.Perennial.fmt.verb_s, .lit go!":", .dir none _root_.Perennial.fmt.verb_d]
      _ _ _ _ (by fmt_encode) (by fmt_fits)
      (.str _ _ _ (.int _ _ _ _ (.uint64 _) .nil))
      $$ [$Hlit] as %str ⟨-, %Hout⟩
  have hz : uint.Z (W64 (portNat a : Int) + W64 1000) = ((portNat a + rpcOff : Nat) : Int) := by
    simp only [rpcOff]; word
  rw [sprintf_str_colon_d _ _ _ Hout, hz, fmt.decimal_natCast,
    show hostOf a ++ go!":" ++ fmt.decimalNat (portNat a + rpcOff) = rpcAddrOf a from rfl]
  iapply HΦ $$ %trivial

end proof

end github_com.imdea_software.swiftpaxos.examples.swiftnet

end Perennial
