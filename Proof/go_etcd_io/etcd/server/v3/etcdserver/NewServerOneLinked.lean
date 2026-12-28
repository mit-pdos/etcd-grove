/- Lean-first (no Rocq counterpart).

**The one `NewServer` triple, linked** (the one-spec plan's M2, step 3, `notes/etcd-one-spec-plan.md` §1.4):
`NewServer.wp_proof` (`NewServerOneProof.lean`) applied to the cores' linked results, `wp_NewServerGAtA`
(`Results.lean`: `NewServer.wp_proofGAtA` at both auth modes) and `wp_NewServerRAt` (the generated `Link.lean`:
`NewServer.wp_proofRAt`, through `NewServer.wp_proofRG`).

- `wp_NewServerOne`: the general form, for every custody and data directory state, over the gated law `hU`
  (`NewServer.arm.law` where `dsProved` fails): the crash line's (M3) entry point.
- `wp_NewServerSoloFresh`, `wp_NewServerSoloStopped`: the cases a solo caller uses, `hU` discharged vacuously
  (`dsProved_solo_fresh`/`_stopped`): no hypothesis.

Hand-written (gen-link emits no `hU`); a linking module by its name (`*Linked`, `etc/tier-check.py`). Not a root of
`etc/proof_roots.py` (not `Link`/`Results`): its results rest on exactly the cores' linked results, which are roots;
they become exported results when M4 moves the users onto them.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerOneProof
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Results

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The one triple, linked, over the gated law**, at any start condition `Fr` (§1.4): `NewServer.wp_proof` at the cores' linked results; the
cases `dsProved` does not cover (`(solo, crashed)`, `(gen, _)`) from `hU`. -/
theorem wp_NewServerOneFr {Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop} [BootStart Fr]
    [HasExt (sha256Ext sha256NoFilter)] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (κ : SrvCustody GF) (ds : DirState)
    (hU : ¬ dsProved κ ds → NewServer.arm.law (GF := GF) (hG := hG) κ ds Fr) :
    NewServer.specCase (GF := GF) (hG := hG) κ ds Fr :=
  NewServer.wp_proof wp_NewServerGAtAFr wp_NewServerRAt κ ds hU

/-- `wp_NewServerOneFr` with no discovery. -/
theorem wp_NewServerOne [HasExt (sha256Ext sha256NoFilter)] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (κ : SrvCustody GF) (ds : DirState)
    (hU : ¬ dsProved κ ds → NewServer.arm.law (GF := GF) (hG := hG) κ ds) :
    NewServer.specCase (GF := GF) (hG := hG) κ ds :=
  wp_NewServerOneFr κ ds hU

/-- **A solo caller's first start** (`(solo, fresh ctxs)`): `wp_NewServerOne` with `hU` vacuous. -/
theorem wp_NewServerSoloFresh [HasExt (sha256Ext sha256NoFilter)] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (ctxs : List (List w8)) :
    NewServer.specCase (GF := GF) (hG := hG) .solo (.fresh ctxs) :=
  wp_NewServerOne .solo (.fresh ctxs) (fun h => (h (dsProved_solo_fresh ctxs)).elim)

/-- **A solo caller's graceful restart** (`(solo, stopped w)`): `wp_NewServerOne` with `hU` vacuous. -/
theorem wp_NewServerSoloStopped [HasExt (sha256Ext sha256NoFilter)] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (w : DirImage) :
    NewServer.specCase (GF := GF) (hG := hG) .solo (.stopped w) :=
  wp_NewServerOne .solo (.stopped w) (fun h => (h (dsProved_solo_stopped w)).elim)

end linked

end EtcdGrove
end Perennial

end
