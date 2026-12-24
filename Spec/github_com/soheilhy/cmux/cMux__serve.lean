/-
`(*cMux).serve(c, donec, wg)` (`cmux.go`), a goroutine per connection: gives `c` to the first listener with a matcher that
takes it, or closes it. Its count (`ownToks γs 1`) keeps the listeners' channels open, and goes back with `wg.Done()`.
-/
module

public import Proof.github_com.soheilhy.cmux.Defs
public import Perennial.Proof.sync.WaitGroupTokJoin

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]
variable [π : NetProtoGS]

/-- See the file header. -/
abbrev cmux.cMux.serve.spec : Prop :=
  ∀ (m : Loc) (l : GoInterface) (la : GoString) (P Q : GoString → Proto GF) (γs : GName) (donec : Loc)
    (es : List cmux.matchersListener) (c : GoInterface) (wg : Loc) (N : Namespace) (L : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux ∗ cmux.isMux m l la P Q γs donec es ∗ netAccepted la P Q c ∗
      ownToks γs 1 ∗ sync.tokJoin.ownDone N L wg (ownToks γs 1) }}
    (App (App (App (Val (m @!! go.GoType.PointerType cmux.cMux.ty @!! go!"serve")) (Val #c)) (Val #donec)) (Val #wg))
  {{ RET #(); threadTok }}

end spec

end EtcdGrove
end Perennial
