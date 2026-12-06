/- Lean-first (no Rocq counterpart).

`s.serve(c)`: serves the accepted connection `c` to the server's address `a` (W3d; the note's §E), on a
goroutine of its own (`Server` forks it with its thread token, given back). It reads the first frame
(`recv`), claims the conversation's slot (`depSlot_claim`: the deposit of the operation's tokens and
the answers' and base's authorities), then: a `reqDefrag` is passed to `server.defrag` (no spec yet:
**the proof waits for `server.defrag`'s**); any other request is served with `s.mu` read-held (its reader
token borrowed from `srvMu`'s pool with the thread's level 0, B10; `3 ≤ threadBound GF`: level 2 exists (#88 7454063464)): `oneShot`, `view` or `shared` and
`answer`; or a session's `Begin(w)` (the read LP and raise, or the writer's reset), its answer and
`serveSession`. Every answer meets `ansOk`. Generation `g`'s server: `s.mu`'s guard and pool
(`srvMu`), the snapshot side (`srvSnap`). **The proof needs more than the laws and the protocol give**:
the read events need the operation's `tokCall`, which neither `reqP` nor `convDeposit` carries (open
question 2); the reader's cell fraction on `Commit`'s error arm (open question 1);
`valsNE` (open question 3).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Net
open bbolt (Data BktData BoltEnt bktEnts)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- See the file header. -/
abbrev server.serve.spec : Prop :=
  ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [ThreadBoundLe GF (2 ^ 30 - 1)]
    [ReceiptBoundLe GF (2 ^ 63)] (s : Loc) (g : Nat) (sn : SrvNames) (c : GoInterface) (a : GoString),
  3 ≤ threadBound GF → Fs.FsNoErr →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗
      srvMu s g sn ∗ srvSnap s ∗ etcdapiAddr a ∗ acceptedS c a ∗ threadTok }}
    (App (Val (s @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server.ty @!!
      go!"serve")) (Val #c))
  {{ RET #(); threadTok }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
