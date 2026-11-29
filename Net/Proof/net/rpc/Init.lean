/-
The initializer of `net/rpc` (the part `Net/`'s model, `models/net/rpc`; its closure reaches net/http): its
facts module, with its package fact `rpcInit` (`PkgInit.lean`). Its `wp_initialize'` is proved
(issue #61, 2026-11-28; until then an interim trust-boundary axiom here) in `InitLinked.lean`, a
linking module (CLAUDE.md "Import tiers": it applies `NewServer`'s proof, through
`InitFirst.lean`'s `wp_initialize'_of`). Taken by the generated initializers of the part's
packages that import it (as an external initializer: `etc/gen-init.py`'s `NET_LINKED_INITS`,
registered in `Proof/runtime/PkgInitNet.lean`), so that a top-level statement over a program
importing it (`examples/net/rpcdriver`) has no premise for it. Its first initialization, which also
returns the exclusive state the initializer makes, is `InitFirst.lean`. `Dsverify/` keeps its
hypothesis (`Dsverify/Proof/net/rpc/Init.lean`'s `InitHyp`, a premise of the kits' statements) over
its own `True` fact.
-/
module

public import Net.Proof.net.rpc.PkgInit
public import Proof.runtime.PkgInitExt

@[expose] public section
