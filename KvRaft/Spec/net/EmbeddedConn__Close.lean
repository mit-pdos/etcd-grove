-- The copy for the part `KvRaft/` of `Net/Spec/net/EmbeddedConn__Close.lean` (etc/copy-part.py; rerun it, do not edit).
/-
`c.Close` on the `*conn` that the `*TCPConn` `t` embeds: what Go calls for `t.Close(..)` on a variable
of type `*net.TCPConn` (the method is `conn`'s, promoted). The triple is `Conn.Close.spec`'s
(`Net/Spec/net/Conn__Close.lean`, which describes it), whose receiver is the `*TCPConn` itself: a
`net.Conn` interface value holds that. Proved in `Net/Proof/net/EmbeddedConn__Close.lean`.

File name: `EmbeddedConn__Close`, not `conn__Close`, which would differ from the exported `Conn__*`
files beside it only by case (such a pair cannot be checked out on a case-insensitive file system).
-/
module

public import KvRaft.Proof.net.Base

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
abbrev conn.Close.spec : Prop :=
  ∀ (t : Loc) (cn : Nat) (s : Bool) (a : GoString) (la ra : GoInterface)
    (Q : Option NetErr → IProp GF),
  {{ connAt (GF := GF) t cn s a la ra ∗
      (|={⊤,∅}=> ∃ st d, netEnd (extGlobalGS netExt (G := hG.goose_globalGS)) cn s st ∗ netDir (extGlobalGS netExt (G := hG.goose_globalGS)) cn s d ∗
        ∀ res st' d', ⌜CloseOutcome st d res st' d'⌝ -∗ netEnd (extGlobalGS netExt (G := hG.goose_globalGS)) cn s st' -∗
          netDir (extGlobalGS netExt (G := hG.goose_globalGS)) cn s d' ={∅,⊤}=∗ Q res) }}
    (App (Val #(methods (go.GoType.PointerType conn.ty) go!"Close" #(structFieldRef TCPConn go!"conn" t))) (Val #()))
  {{ (err : GoInterface), RET #err;
      ∃ res, Q res ∗ resErr res go!"close" la ra none (· = go!"close") err }}

end spec

end net
end Perennial
