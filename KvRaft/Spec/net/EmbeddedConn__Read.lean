-- The copy for the part `KvRaft/` of `Net/Spec/net/EmbeddedConn__Read.lean` (etc/copy-part.py; rerun it, do not edit).
/-
`c.Read` on the `*conn` that the `*TCPConn` `t` embeds: what Go calls for `t.Read(..)` on a variable
of type `*net.TCPConn` (the method is `conn`'s, promoted). The triple is `Conn.Read.specLc`'s
(two later credits, the exact count)
(`Net/Spec/net/Conn__Read.lean`, which describes it), whose receiver is the `*TCPConn` itself: a
`net.Conn` interface value holds that. Proved in `Net/Proof/net/Conn__Read.lean`.

File name: `EmbeddedConn__Read`, not `conn__Read`, which would differ from the exported `Conn__*`
files beside it only by case (such a pair cannot be checked out on a case-insensitive file system).
-/
module

public import KvRaft.Spec.net.Conn__Read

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
abbrev conn.Read.specLc : Prop :=
  ∀ (t : Loc) (cn : Nat) (s : Bool) (a : GoString) (la ra : GoInterface) (b : GoSlice)
    (bs0 : List w8) (eof ed : GoInterface) (Q : ReadRes → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ isPkgInit (PROP := IProp GF) pkg_id.internal.poll ∗
      connAt (GF := GF) t cn s a la ra ∗ b ↦* bs0 ∗ globalAddr io.EOF ↦□ eof ∗
      globalAddr internal.poll.ErrDeadlineExceeded ↦□ ed ∗
      (|={⊤,∅}=> ∃ st d, netEnd (extGlobalGS netExt (G := hG.goose_globalGS)) cn s st ∗ netDir (extGlobalGS netExt (G := hG.goose_globalGS)) cn (!s) d ∗
        ∀ r d', ⌜ReadOutcome st d b.len.toNat r d'⌝ -∗
          netEnd (extGlobalGS netExt (G := hG.goose_globalGS)) cn s st -∗ netDir (extGlobalGS netExt (G := hG.goose_globalGS)) cn (!s) d' ={∅,⊤}=∗ Q r) }}
    (App (Val #(methods (go.GoType.PointerType conn.ty) go!"Read" #(structFieldRef TCPConn go!"conn" t))) (Val #b))
  {{ (k : w64) (err : GoInterface), RET (PairV #k #err);
      ∃ (r : ReadRes) (bs' : List w8), Q r ∗ b ↦* bs' ∗ ⌜ReadOutZ bs0 r k bs'⌝ ∗
        ReadErr r eof la ra ed err ∗ £ 1 ∗ £ 1 }}

/-- `Conn.Read.specLcExp`'s triple. -/
abbrev conn.Read.specLcExp : Prop :=
  ∀ (t : Loc) (cn : Nat) (s : Bool) (a : GoString) (la ra : GoInterface) (b : GoSlice)
    (bs0 : List w8) (eof ed : GoInterface) (x : Option Nat) (Q : ReadRes → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ isPkgInit (PROP := IProp GF) pkg_id.internal.poll ∗
      connAt (GF := GF) t cn s a la ra ∗ b ↦* bs0 ∗ globalAddr io.EOF ↦□ eof ∗
      globalAddr internal.poll.ErrDeadlineExceeded ↦□ ed ∗
      (∀ k, ⌜x = some k⌝ -∗ netExpired (extGlobalGS netExt (G := hG.goose_globalGS)) cn s k) ∗
      (|={⊤,∅}=> ∃ st d, netEnd (extGlobalGS netExt (G := hG.goose_globalGS)) cn s st ∗ netDir (extGlobalGS netExt (G := hG.goose_globalGS)) cn (!s) d ∗
        ∀ r d', ⌜ReadOutcome st d b.len.toNat r d' ∧ (∀ k, x = some k → r.got ≠ [] → k < st.rseq)⌝ -∗
          netEnd (extGlobalGS netExt (G := hG.goose_globalGS)) cn s st -∗ netDir (extGlobalGS netExt (G := hG.goose_globalGS)) cn (!s) d' -∗
          (⌜r = .err .timeout⌝ → netExpired (extGlobalGS netExt (G := hG.goose_globalGS)) cn s st.rseq) ={∅,⊤}=∗ Q r) }}
    (App (Val #(methods (go.GoType.PointerType conn.ty) go!"Read" #(structFieldRef TCPConn go!"conn" t))) (Val #b))
  {{ (k : w64) (err : GoInterface), RET (PairV #k #err);
      ∃ (r : ReadRes) (bs' : List w8), Q r ∗ b ↦* bs' ∗ ⌜ReadOutZ bs0 r k bs'⌝ ∗
        ReadErr r eof la ra ed err ∗ £ 1 ∗ £ 1 }}

end spec

end net
end Perennial
