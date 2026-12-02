-- Frozen copy (2026-12-01, notes/rabia-plain-plan.md step A) of the rabia kit's `cmd/server2` translation as landed
-- before rabia left the kits (Dsverify/Code/rabia/examples/rabianet/cmd/server2.lean, goose's): kitlibs-check's fixtures' environment. Not generated; never
-- regenerate it, and nothing outside etc/kitlibs-check-test imports it.
module

public import Rabia.Code.rabia.examples.rabianet
public import Perennial.Golang.Defn

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.all false
set_option linter.deprecated true

namespace Perennial
noncomputable section

namespace pkg_id
noncomputable def rabia.examples.rabianet.cmd.server2 : GoString := go!"rabia/examples/rabianet/cmd/server2"
end pkg_id

namespace rabia.examples.rabianet.cmd.server2

noncomputable def main [GooseExts] [GoGlobalContext] : GoString :=
  go!"rabia/examples/rabianet/cmd/server2.main"

/-- go: main.go:6:6 -/
noncomputable def main.impl [GooseExts] [GoGlobalContext] : val :=
  (LamV BAnon
  (Seq (App (Val exceptionDo)
  (App (Val doExecute)
  (Let "$a0" (Val #(W64 2))
  (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.rabia.examples.rabianet.Server []))) (Val #())) (Var "$a0")))))
  (Val #())))

noncomputable instance info' : PkgInfo pkg_id.rabia.examples.rabianet.cmd.server2 where
  pkgImportedPkgs := [pkg_id.rabia.examples.rabianet]

noncomputable def initialize' [GooseExts] [GoGlobalContext] : val :=
  (LamV BAnon
  (App (Val (package.init pkg_id.rabia.examples.rabianet.cmd.server2)) (Lam BAnon
  (App (Val exceptionDo)
  (App (Val doExecute)
  (App (Val _root_.Perennial.rabia.examples.rabianet.initialize') (Val #())))))))

class Assumptions [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions] : Prop where
  main_unfold : FuncUnfold main [] main.impl
  import_rabianet_Assumption : _root_.Perennial.rabia.examples.rabianet.Assumptions

attribute [instance] Assumptions.main_unfold
  Assumptions.import_rabianet_Assumption

end rabia.examples.rabianet.cmd.server2

end
end Perennial
