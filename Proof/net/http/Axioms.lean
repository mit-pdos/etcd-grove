/-
**net/http's trust-boundary axioms, with their witnesses** (etcd-grove#94 pinH H1v, 2026-12-16). The axioms are in
`AxiomsCore.lean` (until 2026-12-16 this file); this module re-exports them together with the witnesses of the pin
gate (`Wit*.lean`, consistency-only: `Interp.lean`), so that every Lean run walking an axiom also sees its witness,
which the gate's unit rule needs (`etc/PinCheck.lean`, "G-6"). Importers keep importing this module.
-/
module

public import Proof.net.http.AxiomsCore
public import Proof.net.http.WitLead
public import Proof.net.http.WitSrv
public import Proof.net.http.WitClientGet
public import Proof.net.http.WitURL
public import Proof.net.http.WitCli
