/- Lean-first (no Rocq counterpart).

`Server(d)`: the server machine's program, one generation of it (W3a; `notes/bbolt-etcdapi-proof.md`, §E,
"W3a as built"). A Hoare triple per generation `g`; the crash between generations is `srvCrash.law`
(`SrvInv.lean`), which the top-level proof uses in the crash update of `Net.CrashBootWpGT`, and the first
generation's pre comes from the machine's start.

Pre: the workload's global invariants (`logCtx`, `clkCtx`), generation `g`'s server invariant `srvCtx g sn`
in its boot phase (pinned by the thread's half of the cell, `srvBoot`), the thread's start in `d.Dir`
(`srvBoot sn d.Dir'`: the directory's path, the other half of the claim on `db`, the claims on `snap` and
`db.tmp`), and, if the address is valid, its protocol (`etcdapiAddr`, `Proto.lean`); the file system does
not fail (`FsNoErr`: `Open.spec`'s premise at the holder `.inv`, which the top-level discharges from
`etcdapiFsSem`); the bounds `Open.spec` needs (`ThreadBoundLe GF (2 ^ 30 - 1)`, `ReceiptBoundLe GF (2 ^ 63)`).

Post: `True`. `Server` returns only if the address is not valid (`WellFormed`), if `Open` fails (then
`¬ PathFits (d.Dir/db)`: `FsNoErr` refutes its other error), if the directory's sync after it fails (`syncDir`,
which makes `Open`'s create durable, 2026-12-09: then `¬ PathFits d.Dir`) or if `Listen` fails (whose error is not
constrained by `net.Listen.specProto`); its serving loop never returns. What the spec claims is safety: no
panic, no stuck step, in every generation, and the server's invariant kept for the crash.

The proof's steps (W3d): `Open` at the holder `.inv (some ½) ½ _` over `srvOpenAU.law` (the boot phase
becomes `opening`, then `live` once `Open` returns its half of the committed data and `syncDir(d.Dir)` has made
the name durable), `Listen`, and each accepted connection forked to `server.serve` (its own thread
token; `s.mu`'s reader slots at level 0, the database at level 1, a snapshot's at 2, B10; `3 ≤ threadBound GF`: level 2 exists (#88 7454063464), which the top level discharges).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvInv
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Proto

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- See the file header. -/
abbrev Server.spec : Prop :=
  ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [ThreadBoundLe GF (2 ^ 30 - 1)]
    [ReceiptBoundLe GF (2 ^ 63)] (d : EDeployment) (g : Nat) (sn : SrvNames),
  3 ≤ threadBound GF → Fs.FsNoErr →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗
      logCtx ∗ clkCtx ∗ srvCtx g sn ∗ srvBoot sn d.Dir' ∗
      (⌜addrOk d.Server' = false⌝ ∨ etcdapiAddr d.Server') }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Server)) (Val #d))
  {{ RET #(); True }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
