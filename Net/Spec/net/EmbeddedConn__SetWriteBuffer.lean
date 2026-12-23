/-
`t.SetWriteBuffer(n)` on a variable `t` of type `*TCPConn`, a call of the method of the `conn` it embeds
(`t.conn`, the receiver here), where `t` is the end `s` of a TCP connection `cn` (`connAt`), D24
(`GooseLang/Ext/Net/Impl.lean`; the model `conn.SetWriteBuffer.impl`,
`Net/TrustedCode/net.lean`): `SO_SNDBUF` (`sockopt_posix.go`'s `setWriteBuffer`), the extension's `SetSockopt`, which changes no state. Its
outcome the caller takes by a logically atomic update over the end's state (`SockOptOutcome`:
`closed` on a closed end, else success), its result `Q res` handed back with the error:
`nil` for success, else the `*OpError{Op: "set"}` with `Source` nil, `Addr` `la` (`conn`'s methods) of the failure's kind
(`resErr`; a `sys` error's call `"setsockopt"`). Proved in `Net/Proof/net/EmbeddedConn__SetWriteBuffer.lean`.

File name: `EmbeddedConn__SetWriteBuffer`, not `conn__SetWriteBuffer`, which would differ from the exported `Conn__*`
files beside it only by case (such a pair cannot be checked out on a case-insensitive file system).
-/
module

public import Net.Proof.net.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]

/-- See the file header. -/
abbrev conn.SetWriteBuffer.spec : Prop :=
  ∀ (t : Loc) (cn : Nat) (s : Bool) (a : GoString) (la ra : GoInterface) (n : w64)
    (Q : Option NetErr → IProp GF),
  {{ connAt (GF := GF) t cn s a la ra ∗
      (|={⊤,∅}=> ∃ st, netEnd (extGlobalGS netExt (G := hG.goose_globalGS)) cn s st ∗
        ∀ res, ⌜SockOptOutcome st (some true) res⌝ -∗
          netEnd (extGlobalGS netExt (G := hG.goose_globalGS)) cn s st ={∅,⊤}=∗ Q res) }}
    (App (Val #(methods (go.GoType.PointerType conn.ty) go!"SetWriteBuffer" #(structFieldRef TCPConn go!"conn" t))) (Val #n))
  {{ (err : GoInterface), RET #err;
      ∃ res, Q res ∗ resErr res go!"set" interface.nil la none (· = go!"setsockopt") err }}

end spec

end net
end Perennial
