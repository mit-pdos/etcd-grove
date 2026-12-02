/- Lean-first (no Rocq counterpart).

`epaxosnet.RPCAddr`'s proof: `host(addr)` and `port(addr)` (valid: `hostOf`, `portNat`), then
`itoa` of the port plus 1000 (`uint64`: no wrap below `2 ^ 17`; `itoaB_eq`: `%d`'s digits), joined.
-/
module

public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.RPCAddr
public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.host
public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.port
public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.itoa
public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.AddrFacts

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

open epaxos_dist

set_option goose.wp.extras true

/-- `Sprintf("%s:%d", x, n)` for a string `x` and a `uint64` `n` is exactly `x:n`. -/
private theorem sprintf_str_colon_d (x : GoString) (n : w64) (out : GoString)
    (h : out = _root_.Perennial.fmt.render [.dir none _root_.Perennial.fmt.verb_s, .lit go!":",
      .dir none _root_.Perennial.fmt.verb_d] [.str x, .int (uint.Z n)]) :
    out = x ++ go!":" ++ fmt.decimal (uint.Z n) := by
  rw [h]; simp (config := { decide := true }) [_root_.Perennial.fmt.dirOutFn, _root_.Perennial.fmt.render,
    _root_.Perennial.fmt.decimalPad_zero]

theorem RPCAddr.wp_proof (wp_host : host.spec (GF := GF) (hG := hG))
    (wp_port : port.spec (GF := GF) (hG := hG)) (wp_itoa : itoa.spec (GF := GF) (hG := hG)) :
    RPCAddr.spec (GF := GF) (hG := hG) := by
  intro a ha
  have hle := portNat_le ha
  wp_start
  try wp_auto
  wp_apply (wp_host a)
  try wp_auto
  wp_apply (wp_port a ha)
  try wp_auto
  wp_apply (wp_itoa (W64 (portNat a : Int) + W64 1000)) as %sl Hsl
  try wp_auto
  wp_apply wp_bytes_to_string $$ [$Hsl] as -
  try wp_auto
  have hz : uint.nat (W64 (portNat a : Int) + W64 1000) = portNat a + rpcOff := by
    simp only [rpcOff]; word
  rw [hz, itoaB_eq, hostB_addrOk ha]
  simp only [rpcAddrOf]
  iapply HΦ $$ %trivial

end proof

end github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

end Perennial
