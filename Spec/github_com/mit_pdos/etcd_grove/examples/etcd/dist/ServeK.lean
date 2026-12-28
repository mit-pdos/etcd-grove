/- Lean-first (no Rocq counterpart).

**DRAFT for review (etcd_safe D3 restart line; `notes/etcd-restart-axioms-packet.md`).** `serve(s, a)` of a started
member: the function the restart design adds to the member's program (`examples/etcd/dist/server`, **not written**:
the Go change is the packet's §2, pending Upamanyu's approval), `etcdstart.Serve`'s body returning the gRPC server
`gs` so that the program can stop it later. **A definition only: no axiom asserts it.**

Because `server.serve` does not exist in the translation, the spec is stated over the function value `f` it would
be called at (`serve_dist.spec f G`); after the Go change (and a retranslation) its instance is
`serve_dist.spec (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.serve) G`. Nothing else differs from
S0's draft (`notes/etcd-dist-restart-axioms.md` §2) except:
* the right to stop the gRPC server, S0's opaque `grpcServing`, is the parameter `G` (as in `GracefulStop_dist.spec`,
  `GracefulStopDist.lean`, at the same `G`);
* the binder `[go_etcd_io.etcd.cache.v3.Assumptions]` is gone and the section has `[HasExt reflectExt]`, as today's
  `Serve_dist.spec`;
* the package initialized is the member program's (`…etcd.dist.server`, whose `serve` it would be), not `etcdstart`'s.

**What changes from `Serve_dist.spec`** (`ServeDist.lean`): the function (`server.serve`, not `etcdstart.Serve`) and the
post. On success (`err = nil`) at auth off it gives back the right to stop the gRPC server it returns (`G gs E`) and
the member's right to stop its etcd server (`srvStopRight s γg E ρ.rd.raft.raft ρ mid dd`), which `memberUpL` held until
#102 item 6 (2026-12-27; since then a served member has given it up, `srvServes`, so that this draft needs a member of
another kind); at auth on it gives nothing (`memberUpOnL` holds no `srvStopRight`; review F3 of
`notes/axiom-review/gracefulstop-dist.md`). The stop's scope (`ρ.rd.kv.au = false`) is
`memberUp_stop`'s. `G gs E` is made from the gRPC run pool `memberUpL` holds (since #85 S3, 2026-12-05, built at
`Start`; until then the raw stocks), which the peer server's routes borrow from too: the constraint on the stop this
puts (it must drain the peer server) is `GracefulStopDist.lean`'s header.

**Scope** (AR-2's C4, C5, `/shared/tmp/ar2/verdict.md` §2; SOUND WITH CAVEATS): stated over `f` only while
`server.serve` is untranslated. As an axiom it is stated only at the concrete translated `f := @! …dist.server.serve`,
never `∀ f` (false: an `f` returning `(nil, nil)` would mint `G` for no server). Under the Go-change route the
workload calls `serve` at every start, restarts included, which needs a **`serve_distR`** (this spec with
`Serve_distR`'s changes: auth off, `.none`, free `γl`, under Condition L), unless only first incarnations stop.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.GracefulStopDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Base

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

/-- **`serve(s, a)` of a started member of the view `Γ`** (DRAFT, pending the Go change; see the file header), at
the function value `f` (after the change: `@! …etcd.dist.server.serve`) and the right to stop a gRPC server `G`:
`Serve_dist.spec`'s premises; on success at auth off, the right to stop the gRPC server it returns and the member's
right to stop its etcd server. -/
abbrev serve_dist.spec (f : val) (G : Loc → apply.AEnv GF → IProp GF) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    [π : NetProtoGS] (s : Loc) (a : GoString) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (mid : w64) (Γ : DistView) (wl : Option KVWl),
  (Γ.auth = true → ∀ a b : w64, Γ.au a = Γ.au b → a = b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
      zapLoggerOk lg ∗
      ⌜v3rpc.ServerMethodSets ∧ grpcRepliesFit ∧ srvLevels (GF := GF) ∧
        kvCongr ρ.rd.kv Γ.kv ∧
          (Γ.auth = false ∨ (ρ.rd.kv.hist = Γ.kv.hist ∧ Γ.cl = some ρ.rd.raft.raft.cl))⌝ ∗
      (if Γ.auth then etcdstart.memberUpOnL s ρ E₀ lg γn mid (Γ.au mid) Γ.kv.lm (Γ.ls mid)
        else etcdstart.memberUpL s ρ E₀ lg γn mid Γ.kv.lm (Γ.ls mid)) ∗
      -- (FIT (A) step 2, #81) the cluster's KV workload: auth off, its pin; on, none
      kvWlIsM Γ.auth Γ.kv wl ∗
      etcdAddrAtW (Gg := hG.goose_globalGS) a Γ wl mid }}
    (App (App (Val f) (Val #s)) (Val #a))
  {{ (gs : Loc) (err : GoInterface), RET (PairV #gs #err);
      ⌜err ≠ GoInterface.nil⌝ ∨
      ⌜err = GoInterface.nil⌝ ∗ (if Γ.auth then True else ∃ (E : apply.AEnv GF) (γg : GoNames) (dd : GoString),
        ⌜ρ.rd.kv.au = false⌝ ∗ G gs E ∗ srvStopRight s γg E ρ.rd.raft.raft ρ mid dd) }}

end spec

end etcd_dist
end EtcdGrove
end Perennial
