/-
`(*net.ListenConfig).Listen(ctx, nw, a)` over the net extension: with no `Control` function, as `net.Listen(nw, a)`
(`Net/Spec/net/Listen.lean`, whose header explains the premises), whatever the context and the other fields (`listenOk a`: a
literal or empty host, so Go does not read the context).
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
abbrev ListenConfig.Listen.spec : Prop :=
  ∀ (lc : Loc) (v : net.ListenConfig) (dq : DFrac) (ctx : GoInterface) (nw : GoString), v.Control' = func.nil → tcpNet nw →
    ∀ (a : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.net ∗ lc ↦{dq} v ∗ ⌜listenOk a = true⌝ ∗
      (|={⊤,∅}=> lisToks (extGlobalGS netExt (G := hG.goose_globalGS)) a ∗
        (lisToks (extGlobalGS netExt (G := hG.goose_globalGS)) a ={∅,⊤}=∗ True)) }}
    (App (App (App (Val (lc @!! go.GoType.PointerType ListenConfig.ty @!! go!"Listen")) (Val #ctx)) (Val #nw)) (Val #a))
  {{ (li : GoInterface) (err : GoInterface), RET (PairV #li #err);
      lc ↦{dq} v ∗
      ((⌜err = interface.nil⌝ ∗ ∃ l, isListener li l ∗ netLis (extLocalGS netExt (L := hG.goose_localGS)) l a true ∗
        netLisOn (extLocalGS netExt (L := hG.goose_localGS)) l a) ∨
      (∃ x, netAddr x ∗ resErr (some .sys) go!"listen" interface.nil x none (fun _ => True) err)) }}

end spec

end net
end Perennial
