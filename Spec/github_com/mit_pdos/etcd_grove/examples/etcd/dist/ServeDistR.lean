/- Lean-first (no Rocq counterpart).

**DRAFT for review (etcd_safe D3 restart line; `notes/etcd-restart-axioms-packet.md`).** `etcdstart.Serve(s, a)` of a
member incarnation after the first (restarted on its files after a crash or a graceful stop), against the interim
address fact. **A definition only: no axiom asserts it**; a proof that needs it takes it as a hypothesis until
Upamanyu decides.

Compiled from S0's draft (`9e66b4dbac`; held on `etcd-safe-crashrestart-held/2026-11-28`, never reviewed). Changes
from that text, both to follow today's `Serve_dist.spec` (`ServeDist.lean`), of which it is a copy:
* the binder `[go_etcd_io.etcd.cache.v3.Assumptions]` is gone (`Serve_dist.spec` dropped it);
* the section has `[HasExt reflectExt]` (`Serve_dist.spec`'s section gained it).

**What changes from `Serve_dist.spec`** (nothing else; `etc/dist-axiom-diff.py` would check the list once it is an
axiom):
* the premises `Γ.auth = false` and `Γ.kv.lm = .none` in place of the guarded distinct-auth-names premise: the
  auth-off, lease-none class (design D4), where `Serve_dist`'s "Restarts are outside it" applies;
* the binder `γl` (the incarnation's own lessor name) and the member `memberUpL … .none γl` in place of the view's
  `if Γ.auth then memberUpOnL … else memberUpL … Γ.kv.lm (Γ.ls mid)`.
Everything else (the KV names' agreement with the view, `kvCongr`, the address fact `etcdAddrAt a Γ mid`, the post
`True`) is `Serve_dist.spec`'s.

**Condition L** (AR-2's C1, `/shared/tmp/ar2/verdict.md` §1; SOUND WITH CAVEATS; to be the axiom's docstring, as
`Serve_dist` states Condition C): the free lessor name `γl` is sound only while no axiom that reads `Γ.ls` (or
`Γ.au`) applies to an auth-off view at `lm = .none`. Today every lease axiom is gated on `.mono`/`.revocable`, every
auth-on axiom on `Γ.auth = true`, and `kvCongr` pins `lm` for every member. If a future axiom reads them at this
class (a lease axiom at `.none`, the mode-divergence cleanup making lease axioms mode-agnostic, a `kvCongr` that
drops `lm`), this spec takes the tie `γl = Γ.ls mid` back or that axiom stays gated; each such change re-reviews
it. The statement also covers a first incarnation at `.none` (harmless: no stronger than pre-F7 `Serve_dist`), on
which the lessor-name option (3) relies (each later first start serves at a freshly allocated `γl`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`Serve(s, a)` of a restarted incarnation of member `mid` of an auth-off, lease-none view `Γ`** (DRAFT; see
the file header): `Serve_dist.spec` with the member's lessor its own (`γl`). -/
abbrev Serve_distR.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    [π : NetProtoGS] (s : Loc) (a : GoString) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (mid : w64) (Γ : DistView) (wl : Option KVWl) (γl : GName),
  -- the auth-off, lease-none class: no client axiom reads `Γ.ls` or `Γ.au` there
  Γ.auth = false → Γ.kv.lm = .none →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      zapLoggerOk lg ∗
      ⌜v3rpc.ServerMethodSets ∧ apply.backendUnderQuota ∧ grpcRepliesFit ∧ srvLevels (GF := GF) ∧
        kvCongr ρ.rd.kv Γ.kv ∧
          (Γ.auth = false ∨ (ρ.rd.kv.hist = Γ.kv.hist ∧ Γ.cl = some ρ.rd.raft.raft.cl))⌝ ∗
      -- the incarnation's lessor `γl` (its own: `NewLessor` recovered it), at the lease mode `.none`
      etcdstart.memberUpL s ρ E₀ lg γn mid .none γl ∗
      -- (FIT (A) step 2, #81) the cluster's KV workload: auth off, its pin; on, none
      kvWlIsM Γ.auth Γ.kv wl ∗
      etcdAddrAtW (Gg := hG.goose_globalGS) a Γ wl mid }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve)) (Val #s))
      (Val #a))
  {{ (err : GoInterface), RET #err; True }}

end spec

end etcd_dist
end EtcdGrove
end Perennial
